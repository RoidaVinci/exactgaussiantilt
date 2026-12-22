module

public import GaussianTilts.ProgramUntil

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts

namespace Program
open Allocation

variable {A X Y : Type*} [MeasurableSpace A] [MeasurableSpace X] [MeasurableSpace Y]
  [Nonempty A] {f : A → ℝ} {x : X} {y : Y} {n : ℕ} {c : ℕ → ℕ}

def retryInit (A X Y : Type*) [MeasurableSpace A] [MeasurableSpace X] [MeasurableSpace Y] :
    Program A X (Unit ⊕ Y) := pure A (fun _ => .inl ()) measurable_const

def retryStep (p : ℕ → Program A X (Unit ⊕ Y)) : ℕ → Program A (X × Unit) (Unit ⊕ Y) :=
  fun i => (p i).pre Prod.fst measurable_fst

def retry (p : ℕ → Program A X (Unit ⊕ Y)) :=
  iterateUntil (retryInit A X Y) (retryStep p)

variable {p : ℕ → Program A X (Unit ⊕ Y)}

theorem runs_failures
    (hf : ∀ i < n, (p i).Runs f x (.inl ()) (c i)) :
    (unroll (retryInit A X Y) (retryStep p) n).Runs f x (.inl ())
      (∑ i ∈ Finset.range n, c i) := by
  induction n with
  | zero =>
    rw [Finset.range_zero,Finset.sum_empty]
    exact runs_pure A f measurable_const x
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hs : (advance (retryStep p) n).Runs f (x,.inl ()) (.inl ()) (c n) := hf n (by omega)
    exact (ih (fun i hi => hf i (by omega))).bind hs

/-- Every failed attempt through n-1 and the successful attempt n are charged.
This is pathwise, including paths with zero-query failures. -/
theorem runs_retry (hf : ∀ i < n, (p i).Runs f x (.inl ()) (c i))
    (hs : (p n).Runs f x (.inr y) (c n)) :
    (retry p).Runs f x y (∑ i ∈ Finset.range (n+1), c i) := by
  rw [Finset.sum_range_succ]
  have he : (advance (retryStep p) n).Runs f (x,.inl ()) (.inr y) (c n) := hs
  exact runs_until (n := n+1) (init := retryInit A X Y) (step := retryStep p)
    ((runs_failures hf).bind he)

theorem runsLE_retry (hf : ∀ i < n, (p i).RunsLE f x (.inl ()) (c i))
    (hs : (p n).RunsLE f x (.inr y) (c n)) :
    (retry p).RunsLE f x y (∑ i ∈ Finset.range (n+1), c i) := by
  have hex (i : ℕ) : ∃ m ≤ c i, (i < n → (p i).Runs f x (.inl ()) m) ∧
      (i = n → (p i).Runs f x (.inr y) m) := by
    rcases lt_trichotomy i n with hi|hi|hi
    · obtain ⟨m,hm,h⟩ := hf i hi
      exact ⟨m,hm,fun _ => h,fun he => (hi.ne he).elim⟩
    · subst i
      obtain ⟨m,hm,h⟩ := hs
      exact ⟨m,hm,fun hlt => (lt_irrefl _ hlt).elim,fun _ => h⟩
    · exact ⟨0,Nat.zero_le _,fun hlt => (hi.not_ge hlt.le).elim,fun he => (hi.ne he.symm).elim⟩
  choose d hd hr using hex
  exact ⟨_,Finset.sum_le_sum (s := Finset.range (n+1)) (fun i _ => hd i),
    runs_retry (c := d) (n := n) (fun i h => (hr i).1 h) ((hr n).2 rfl)⟩

open Classical in
def answer (E : Set X) (out : X → Y) (x : X) : Unit ⊕ Y :=
  if x ∈ E then .inr (out x) else .inl ()

theorem answer_measurable {E : Set X} {out : X → Y} (hE : MeasurableSet E)
    (ho : Measurable out) : Measurable (answer E out) :=
  Measurable.ite hE (measurable_inr.comp ho) measurable_const

def repeatTrials (p : Program A X (Unit ⊕ Y)) : Program A (ℕ → X) Y :=
  retry (fun i => p.pre (fun t => t i) (measurable_pi_apply _))

variable {p : Program A X (Unit ⊕ Y)} {E : Set X} {out : X → Y} {w : X → ℕ} {t : ℕ → X}

theorem runs_repeat (ht : t ∈ Restart.stops E)
    (hp : ∀ i, p.Runs f (t i) (answer E out (t i)) (w (t i))) :
    p.repeatTrials.Runs f t (Restart.report E out t) (Restart.count E w t) := by
  have hi := Restart.hit_index ht
  refine runs_retry (c := fun i => w (t i)) (n := Restart.index E t) ?_ ?_
  · intro i h
    have he := hp i
    rw [answer,ite_eq_right (hi.1 i h)] at he
    exact he
  · have he := hp (Restart.index E t)
    rw [answer,ite_eq_left hi.2] at he
    exact he

theorem runsLE_repeat (ht : t ∈ Restart.stops E)
    (hp : ∀ i, p.RunsLE f (t i) (answer E out (t i)) (w (t i))) :
    p.repeatTrials.RunsLE f t (Restart.report E out t) (Restart.count E w t) := by
  have hi := Restart.hit_index ht
  refine runsLE_retry (c := fun i => w (t i)) (n := Restart.index E t) ?_ ?_
  · intro i h
    have he := hp i
    rw [answer,ite_eq_right (hi.1 i h)] at he
    exact he
  · have he := hp (Restart.index E t)
    rw [answer,ite_eq_left hi.2] at he
    exact he

variable {μ : Measure X} [IsProbabilityMeasure μ]

omit [Nonempty A] in
theorem ae_stream {P : X → Prop} (h : ∀ᵐ x ∂μ, P x) :
    ∀ᵐ t ∂Restart.stream μ, ∀ i, P (t i) := by
  refine ae_all_iff.mpr fun i => ?_
  have he : MeasurePreserving (fun t => t i) (Restart.stream μ) μ :=
    measurePreserving_eval_infinitePi _ i
  exact he.quasiMeasurePreserving.ae h

theorem runs_repeat_ae (hE : MeasurableSet E) (hs : μ E ≠ 0)
    (hp : ∀ᵐ x ∂μ, p.Runs f x (answer E out x) (w x)) :
    ∀ᵐ t ∂Restart.stream μ, p.repeatTrials.Runs f t
      (Restart.report E out t) (Restart.count E w t) := by
  filter_upwards [Restart.stops_ae μ hE hs,ae_stream hp] with t ht hp'
  exact runs_repeat ht hp'

theorem runsLE_repeat_ae (hE : MeasurableSet E) (hs : μ E ≠ 0)
    (hp : ∀ᵐ x ∂μ, p.RunsLE f x (answer E out x) (w x)) :
    ∀ᵐ t ∂Restart.stream μ, p.repeatTrials.RunsLE f t
      (Restart.report E out t) (Restart.count E w t) := by
  filter_upwards [Restart.stops_ae μ hE hs,ae_stream hp] with t ht hp'
  exact runsLE_repeat ht hp'

end Program

end GaussianTilts
