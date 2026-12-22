module

public import GaussianTilts.Inputs

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts

/-- A pre-sampled random seed and a zero-padded list of replies. -/
abbrev State := ℝ × (ℕ → ℝ)

/-- An adaptive policy. At stage n only the seed and n previous replies are available.
The report is used on stopping, the query is used on continuing. -/
structure Policy (d : ℕ) (Y : Type) [MeasurableSpace Y] where
  point : ℕ → State → Space d
  report : ℕ → State → Y
  stop : ℕ → State → Prop
  measurable_point : ∀ n, Measurable (point n)
  measurable_report : ∀ n, Measurable (report n)
  measurable_stop : ∀ n, MeasurableSet {z | stop n z}

abbrev Sampler (d : ℕ) := Policy d (Space d)
abbrev Estimator (d : ℕ) := Policy d ℝ

namespace Policy
variable {d : ℕ} {Y : Type} [MeasurableSpace Y] (P : Policy d Y)
  (f : Space d → ℝ) (t : ℝ)
open Classical in
def hist : ℕ → ℕ → ℝ
  | 0 => fun _ => 0
  | n+1 => Function.update (hist n) n (f (P.point n (t, hist n)))

def state (n : ℕ) : State := (t, P.hist f t n)
def probe (n : ℕ) : Space d := P.point n (P.state f t n)
def done (n : ℕ) : Prop := P.stop n (P.state f t n)
def Terminates : Prop := ∃ n, P.done f t n

theorem has_end : ∃ n, P.done f t n ∨ ¬P.Terminates f t := by
  by_cases h : P.Terminates f t
  · obtain ⟨n, hn⟩ := h
    exact ⟨n, Or.inl hn⟩
  · exact ⟨0, Or.inr h⟩

/- The first stop. A divergent tape is assigned zero and is separately required to be null. -/
open Classical in
def count : ℕ := Nat.find (P.has_end f t)
def out : Y := P.report (P.count f t) (P.state f t (P.count f t))

theorem done_count (ht : P.Terminates f t) : P.done f t (P.count f t) := by
  classical
  exact (Nat.find_spec (P.has_end f t)).resolve_right (not_not_intro ht)

theorem count_le {n : ℕ} (hn : P.done f t n) : P.count f t ≤ n := by
  classical
  exact Nat.find_min' (P.has_end f t) (Or.inl hn)

variable {f t}
theorem hist_measurable (hf : Measurable f) (n : ℕ) :
    Measurable fun t => P.hist f t n := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    refine Measurable.of_eval fun i => ?_
    simp only [hist, Function.update_apply]
    by_cases hi : i = n
    · simp only [ite_eq_left hi]
      exact hf.comp ((P.measurable_point n).comp (measurable_id.prodMk ih))
    · simp only [ite_eq_right hi]
      exact ih.eval

theorem state_measurable (hf : Measurable f) (n : ℕ) :
    Measurable fun t => P.state f t n :=
  measurable_id.prodMk (P.hist_measurable hf n)

theorem probe_measurable (hf : Measurable f) (n : ℕ) :
    Measurable fun t => P.probe f t n :=
  (P.measurable_point n).comp (P.state_measurable hf n)

theorem done_measurable (hf : Measurable f) (n : ℕ) :
    MeasurableSet {t | P.done f t n} :=
  P.state_measurable hf n (P.measurable_stop n)

theorem terminates_measurable (hf : Measurable f) :
    MeasurableSet {t | P.Terminates f t} := by
  simp only [Terminates, Set.ofPred_exists]
  exact MeasurableSet.iUnion (P.done_measurable hf)

theorem count_measurable (hf : Measurable f) : Measurable (P.count f) := by
  classical
  exact measurable_find (P.has_end f) fun n =>
    (P.done_measurable hf n).union (P.terminates_measurable hf).compl

theorem out_measurable (hf : Measurable f) : Measurable (P.out f) := by
  have h : Measurable (fun z : ℝ × ℕ => P.report z.2 (P.state f z.1 z.2)) :=
    measurable_from_prod_countable_left (fun n =>
      (P.measurable_report n).comp (P.state_measurable hf n))
  exact h.comp (measurable_id.prodMk (P.count_measurable hf))

theorem history_agrees {g : Space d → ℝ} {n : ℕ}
    (heq : ∀ i < n, f (P.probe f t i) = g (P.probe f t i)) :
    P.hist f t n = P.hist g t n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h := ih fun i hi => heq i (by omega)
    have hlast := heq n (by omega)
    simp only [probe, state] at hlast
    rw [hist, hist, hlast, h]

/-- Pathwise indistinguishability includes the random query count and final output. -/
theorem indistinguishable {g : Space d → ℝ} (ht : P.Terminates f t)
    (heq : ∀ i < P.count f t, f (P.probe f t i) = g (P.probe f t i)) :
    P.Terminates g t ∧ P.count g t = P.count f t ∧ P.out g t = P.out f t := by
  have hs : ∀ n ≤ P.count f t, P.state f t n = P.state g t n := by
    intro n hn
    unfold state
    rw [P.history_agrees (g := g) (fun i hi => heq i (hi.trans_le hn))]
  have hd : P.done g t (P.count f t) := by
    unfold done
    rw [← hs _ le_rfl]
    exact P.done_count f t ht
  have ht' : P.Terminates g t := ⟨_, hd⟩
  have hgf := P.count_le g t hd
  have he : P.count g t = P.count f t := by
    refine le_antisymm hgf (P.count_le f t ?_)
    unfold done
    rw [hs _ hgf]
    exact P.done_count g t ht'
  exact ⟨ht', he, by unfold out; rw [he, hs _ le_rfl]⟩

/-- Extended-real norm, so an infinite moment has infinite cost. -/
def cost (r : ℝ) (f : Space d → ℝ) : ℝ≥0∞ :=
  eLpNorm (fun t => (P.count f t : ℝ)) (ENNReal.ofReal r) seedLaw

theorem cost_mono (_hf : Measurable f) {r s : ℝ} (h : r ≤ s) :
    P.cost r f ≤ P.cost s f :=
  eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_mono h)

theorem cost_one (f : Space d → ℝ) (hf : Measurable f) :
    P.cost 1 f = ∫⁻ t, (P.count f t : ℝ≥0∞) ∂seedLaw := by
  have h : Measurable (fun t => (P.count f t : ℝ)) :=
    (measurable_of_countable (fun n : ℕ => (n : ℝ))).comp (P.count_measurable hf)
  simp [cost, eLpNorm_one_eq_lintegral_eNorm h.aestronglyMeasurable]

end Policy
end GaussianTilts
