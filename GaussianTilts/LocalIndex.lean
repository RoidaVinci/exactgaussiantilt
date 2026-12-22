module

public import GaussianTilts.LocalTree

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Local

/-! A uniform interval at level n can be preselected. Its ancestor is
uniform at every earlier level, and the two children of a parent are fair. -/

variable {d i n : ℕ}

def count (d i : ℕ) := max 1 (coarseCount d) * 2^i
def intervalLaw (d i : ℕ) : Measure ℕ :=
  ENNReal.ofReal (count d i : ℝ)⁻¹ • ∑ j ∈ Finset.range (count d i), Measure.dirac j

theorem count_pos (d i : ℕ) : 0 < count d i := by unfold count; positivity
theorem count_zero (hd : 0 < d) : count d 0 = coarseCount d := by
  simp [count, max_eq_right (show 1 ≤ coarseCount d from coarseCount_pos hd)]
theorem count_succ (d i : ℕ) : count d (i+1) = 2*count d i := by
  unfold count
  ring

instance interval_probability (d i : ℕ) : IsProbabilityMeasure (intervalLaw d i) := by
  constructor
  have h : 0 < (count d i:ℝ) := by exact_mod_cast count_pos _ _
  rw [intervalLaw, smul_apply, smul_eq_mul, sum_apply]
  simp only [measure_univ, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
    inv_mul_cancel₀ h.ne', ENNReal.ofReal_one]

theorem interval_integrable (d i : ℕ) (f : ℕ → ℝ) : Integrable f (intervalLaw d i) := by
  apply Integrable.smul_measure _ ENNReal.ofReal_ne_top
  exact integrable_finsetSum_measure.mpr fun _ _ => integrable_dirac (by finiteness)

theorem interval_integral (d i : ℕ) (f : ℕ → ℝ) :
    (∫ j, f j ∂intervalLaw d i) = (∑ j ∈ Finset.range (count d i), f j) / (count d i:ℝ) := by
  rw [intervalLaw, integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul,
    integral_finsetSum_measure (fun _ _ => integrable_dirac (by finiteness)), div_eq_inv_mul]
  simp_rw [integral_dirac]

theorem sum_pairs {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    (∑ j ∈ Finset.range (2*n), f j) = ∑ j ∈ Finset.range n, (f (2*j) + f (2*j+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ _ (2*n+1), Finset.sum_range_succ _ (2*n),
      ih, Finset.sum_range_succ, add_assoc]

theorem interval_children (d i : ℕ) (f : ℕ → ℝ) :
    (∫ j, f j ∂intervalLaw d (i+1)) =
    ∫ j, (f (2*j)+f (2*j+1))/2 ∂intervalLaw d i := by
  rw [interval_integral, interval_integral, count_succ, sum_pairs,
    ← Finset.sum_div, div_div, Nat.cast_mul, Nat.cast_ofNat]

theorem interval_parent (d i : ℕ) :
    MeasurePreserving (fun j : ℕ => j/2) (intervalLaw d (i+1)) (intervalLaw d i) := by
  refine ⟨Measurable.of_discrete, ?_⟩
  ext1 s hs
  rw [Measure.map_apply Measurable.of_discrete hs, ← ofReal_measureReal, ← ofReal_measureReal
    (measure_ne_top (intervalLaw d i) s)]
  congr 1
  rw [← integral_indicator_one (Measurable.of_discrete hs), ← integral_indicator_one hs,
    interval_children]
  refine integral_congr_ae (Eventually.of_forall (fun j => ?_))
  by_cases hj : j ∈ s <;> simp [Set.indicator, interval_odd, hj]

theorem path_law (d : ℕ) (hi : i ≤ n) :
    MeasurePreserving (fun j => pathIndex n j i) (intervalLaw d n) (intervalLaw d i) := by
  induction n, hi using Nat.le_induction with
  | base =>
    simp only [path_self]
    exact MeasurePreserving.id _
  | succ n hi ih =>
    have he : (fun j => pathIndex (n+1) j i) = (fun j => pathIndex n j i) ∘
        (fun j : ℕ => j/2) := by
      ext1 j
      exact by simpa only [Function.comp_apply, path_parent] using
        (path_path (Nat.le_succ n) hi j).symm
    rw [he]
    exact ih.comp (interval_parent d n)

theorem path_integral (d : ℕ) (hi : i ≤ n) (f : ℕ → ℝ) :
    (∫ j, f (pathIndex n j i) ∂intervalLaw d n) = ∫ j, f j ∂intervalLaw d i := by
  have hp := path_law d hi
  rw [← hp.map_eq, integral_map hp.measurable.aemeasurable
    (Measurable.of_discrete.aestronglyMeasurable)]

theorem path_lintegral (d : ℕ) (hi : i ≤ n) (f : ℕ → ℝ≥0∞) :
    (∫⁻ j, f (pathIndex n j i) ∂intervalLaw d n) = ∫⁻ j, f j ∂intervalLaw d i :=
  (path_law d hi).lintegral_comp Measurable.of_discrete

end GaussianTilts.Local
