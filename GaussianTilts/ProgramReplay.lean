module

public import GaussianTilts.ProgramRepeat

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts

/-! A measurable normal form for subroutine calls.

Runs quantifies over all extensions of a valid reply prefix. To pass from
conditional almost-sure guarantees to product-tape guarantees, the interface
first replays each prefix with zeros in unused positions. A measurable
check of the canonical run suffices for the replayed program, and is
implied by every Runs certificate for the original program. -/

namespace Program
variable {A X Y : Type*} [MeasurableSpace A] [MeasurableSpace X] [MeasurableSpace Y]
  (p : Program A X Y)

def padded (i : ℕ) (u : X × Replies) :=
  p.call u.1 i (Policy.truncate i u.2)

theorem padded_measurable (i : ℕ) : Measurable (p.padded i) :=
  p.measurable_call measurable_fst measurable_const
    ((Policy.measurable_truncate i).comp measurable_snd)

def replay : ℕ → X × Replies → Action A Y
  | 0, u => p.padded 0 u
  | i+1, u => Sum.elim (fun _ => p.padded (i+1) u) Sum.inr (replay i u)

theorem replay_measurable (i : ℕ) : Measurable (p.replay i) := by
  induction i with
  | zero => exact p.padded_measurable 0
  | succ n ih =>
    exact measurable_cases (l := fun t => p.padded (n+1) t.1) (r := fun t => Sum.inr t.2)
      ih ((p.padded_measurable _).comp measurable_fst) (measurable_inr.comp measurable_snd)

def clean : Program A X Y where
  step u := p.replay u.2.1 (u.1,u.2.2)
  measurable_step := by
    have hm : Measurable (fun u : ℕ × (X × Replies) => p.replay u.1 u.2) :=
      measurable_from_prod_countable_right fun i => p.replay_measurable i
    exact hm.comp (measurable_snd.fst.prodMk (measurable_fst.prodMk measurable_snd.snd))

theorem replay_eq (u : X × Replies) {n : ℕ}
    (hp : ∀ i < n, p.padded i u ∈ Set.range Sum.inl) :
    p.replay n u = p.padded n u := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨a,ha⟩ := hp n (Nat.lt_succ_self n)
    rw [replay,ih (fun i hi => hp i (by omega)),← ha]
    rfl

theorem replay_holds (u : X × Replies) {n i m : ℕ} {y : Y}
    (hr : p.replay n u = .inr (m,y)) (hi : n ≤ i) :
    p.replay i u = .inr (m,y) := by
  induction i,hi using Nat.le_induction with
  | base => exact hr
  | succ i _ ih =>
    rw [replay,ih]
    rfl

variable [Nonempty A]

def next : Action A Y → A := Sum.elim id (fun _ => Classical.choice ‹Nonempty A›)

theorem next_measurable : Measurable (next (A := A) (Y := Y)) :=
  measurable_id.sumElim measurable_const

def history (f : A → ℝ) : ℕ → X → Replies
  | 0, _ => fun _ => 0
  | i+1, x =>
    let h := history f i x
    Function.update h i (f (next (p.call x i h)))

def view (f : A → ℝ) (i : ℕ) (x : X) := p.call x i (p.history f i x)

theorem history_measurable {f : A → ℝ} (hf : Measurable f) (n : ℕ) :
    Measurable (p.history f n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have hm := hf.comp (next_measurable.comp (p.measurable_call measurable_id (measurable_const (a := n)) ih))
    refine Measurable.of_eval fun j => ?_
    by_cases hj : j = n
    · subst j
      simp only [history,Function.update_self]
      exact hm
    · simp only [history,Function.update_of_ne hj]
      exact ih.eval

theorem view_measurable {f : A → ℝ} (hf : Measurable f) (n : ℕ) :
    Measurable (p.view f n) :=
  p.measurable_call measurable_id measurable_const (p.history_measurable hf n)

theorem history_eq (f : A → ℝ) (i : ℕ) (x : X) (j : ℕ) :
    p.history f i x j = if j < i then f (next (p.view f j x)) else 0 := by
  induction i with
  | zero => simp [history]
  | succ i ih =>
    rw [history, Function.update_apply]
    by_cases hj : j = i
    · subst j
      rw [ite_eq_left rfl, ite_eq_left (Nat.lt_succ_self i)]
      rfl
    · rw [ite_eq_right hj, ih]
      by_cases h : j < i
      · rw [ite_eq_left h, ite_eq_left (by omega)]
      · rw [ite_eq_right h, ite_eq_right (by omega)]

def Checked (f : A → ℝ) (x : X) (y : Y) (n : ℕ) : Prop :=
  (∀ i < n, p.view f i x ∈ Set.range Sum.inl) ∧ p.view f n x = .inr (n,y)

def CheckedLE (f : A → ℝ) (x : X) (y : Y) (n : ℕ) : Prop :=
  ∃ m ≤ n, p.Checked f x y m

variable {p} {f : A → ℝ} {x : X} {y : Y} {n : ℕ}

theorem Runs.checked (hp : p.Runs f x y n) : p.Checked f x y n := by
  obtain ⟨q,hq,hd⟩ := hp
  have ha (i : ℕ) (hi : i ≤ n) : Agrees f q i (p.history f i x) := by
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      intro j hj
      have he : p.view f j x = .inl (q j) := hq j (by omega) _ (ih j hj (by omega))
      rw [history_eq,ite_eq_left hj,he]
      rfl
  exact ⟨fun i hi => ⟨q i,(hq i hi _ (ha i hi.le)).symm⟩,hd n le_rfl _ (ha n le_rfl)⟩

theorem Checked.clean (hp : p.Checked f x y n) : p.clean.Runs f x y n := by
  let q := fun j => next (p.view f j x)
  have he {h : Replies} {i j : ℕ} (hh : Agrees f q i h) (hj : j ≤ i) :
      p.padded j (x,h) = p.view f j x := by
    have hh' : Policy.truncate j h = p.history f j x := by
      funext k
      rw [Policy.truncate,history_eq]
      by_cases hk : k < j
      · rw [ite_eq_left hk,ite_eq_left hk,hh k (by omega)]
      · rw [ite_eq_right hk,ite_eq_right hk]
    exact congrArg (p.call x j) hh'
  have hr {h : Replies} {i : ℕ} (hh : Agrees f q i h) (hi : i ≤ n) :
      p.replay i (x,h) = p.view f i x := by
    refine (replay_eq _ _ ?_).trans (he hh le_rfl)
    intro j hj
    rw [he hh hj.le]
    exact hp.1 _ (hj.trans_le hi)
  refine ⟨q,?_,?_⟩
  · intro i hi h hh
    refine (hr hh hi.le).trans ?_
    obtain ⟨a,ha⟩ := hp.1 i hi
    rw [← ha]
    unfold q
    rw [← ha]
    rfl
  · intro i hi h hh
    exact replay_holds _ _ ((hr hh le_rfl).trans hp.2) hi

theorem RunsLE.checkedLE (hp : p.RunsLE f x y n) : p.CheckedLE f x y n := by
  obtain ⟨m,hm,hp⟩ := hp
  exact ⟨m,hm,hp.checked⟩

theorem CheckedLE.clean (hp : p.CheckedLE f x y n) : p.clean.RunsLE f x y n := by
  obtain ⟨m,hm,hp⟩ := hp
  exact ⟨m,hm,hp.clean⟩

end Program

namespace Program
variable {A X Y W : Type*} [MeasurableSpace A] [MeasurableSpace X]
  [MeasurableSpace Y] [MeasurableSpace W]

theorem matches_report [MeasurableEq Y] {v : X → Action A Y}
    {g : X → Y} (hv : Measurable v) (hg : Measurable g) (n : ℕ) :
    MeasurableSet {x | v x = .inr (n,g x)} := by
  let e := MeasurableEquiv.sumProdDistrib A (ℕ × Y) Y
  have hs : MeasurableSet {t : (ℕ × Y) × Y | t.1 = (n,t.2)} := by
    have he : {t : (ℕ × Y) × Y | t.1 = (n,t.2)} =
        {t | t.1.1 = n} ∩ {t | t.1.2 = t.2} := by
      ext t
      simp [Prod.ext_iff]
    rw [he]
    exact (measurableSet_eq_fun measurable_fst.fst measurable_const).inter
      (measurableSet_eq_fun measurable_fst.snd measurable_snd)
  have hh := hs.inr_image (α := A × Y) |>.preimage (e.measurable.comp (hv.prodMk hg))
  convert hh using 1
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_preimage, Function.comp_apply]
  cases v x <;> simp [e, MeasurableEquiv.sumProdDistrib]

variable [Nonempty A] (p : Program A X Y)

theorem checked_measurable [MeasurableEq Y] {f : A → ℝ} {g : X → Y}
    (hf : Measurable f) (hg : Measurable g) (n : ℕ) :
    MeasurableSet {x | p.Checked f x (g x) n} := by
  have h : MeasurableSet {x | ∀ i < n, p.view f i x ∈ Set.range Sum.inl} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
      measurableSet_range_inl.preimage (p.view_measurable hf i)
  exact h.inter (matches_report (p.view_measurable hf n) hg n)

theorem checkedLE_measurable [MeasurableEq Y] {f : A → ℝ} {g : X → Y} {c : X → ℕ}
    (hf : Measurable f) (hg : Measurable g) (hc : Measurable c) :
    MeasurableSet {x | p.CheckedLE f x (g x) (c x)} := by
  simp only [CheckedLE,Set.ofPred_exists]
  exact MeasurableSet.iUnion fun n =>
    (measurableSet_le measurable_const hc).inter (p.checked_measurable hf hg n)

/-- Conditional a.s. subroutine validity implies joint a.s. validity after
replay. This avoids any assumption that the higher-order Runs predicate
itself is jointly measurable. -/
theorem clean_runsLE_prod [MeasurableEq Y] {μ : Measure X} {ν : Measure W} [SFinite ν]
    {q : Program A (X × W) Y} {f : A → ℝ} {g : X × W → Y} {c : X × W → ℕ}
    (hf : Measurable f) (hg : Measurable g) (hc : Measurable c)
    (hp : ∀ᵐ x ∂μ, ∀ᵐ w ∂ν, q.RunsLE f (x,w) (g (x,w)) (c (x,w))) :
    ∀ᵐ t ∂μ.prod ν, q.clean.RunsLE f t (g t) (c t) := by
  have he : ∀ᵐ t ∂μ.prod ν, q.CheckedLE f t (g t) (c t) :=
    (Measure.ae_prod_iff_ae_ae (q.checkedLE_measurable hf hg hc)).mpr
      (hp.mono fun _ hx => hx.mono fun _ hw => hw.checkedLE)
  exact he.mono fun _ h => h.clean

end Program

end GaussianTilts
