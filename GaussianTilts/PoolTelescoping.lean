module

public import GaussianTilts.PoolBlockLimit

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Paper.Balanced.Wrapper

namespace Plan
variable {p : Plan} {j : ℕ} {T : ℝ}
    {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ}

theorem prior_int (hp : p.Valid) (T : ℝ) (j : ℕ) (hX : Measurable X) :
    Integrable (fun t => p.prior T j (p.sample j X t)) (p.law j μ) :=
  Allocation.integrable_unit (prior_m measurable_const (p.sample_m j hX))
    fun _ => prior_mem hp T _

theorem gain_int (hp : p.Valid) (T : ℝ) (j : ℕ) (hX : Measurable X) :
    Integrable (fun t => p.gain T j (p.sample j X t)) (p.law j μ) :=
  Allocation.integrable_unit (gain_m measurable_const (p.sample_m j hX))
    fun _ => gain_mem hp T _

theorem prior_mean (hp : p.Valid) (T : ℝ) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hX : Measurable X) (j : ℕ) :
    (∫ t, p.prior T (j+1) (p.sample (j+1) X t) ∂p.law (j+1) μ) = p.accumulated μ X T j := by
  let g := fun t => p.G T j (p.sample j X t)
  have hm : Measurable g := G_m measurable_const (p.sample_m j hX)
  have hi : Integrable g (p.law j μ) := accumulated_int hp T j hX
  change (∫ t, (g (p.left j t)+g (p.right j t))/2 ∂p.law (j+1) μ) = ∫ t, g t ∂p.law j μ
  have hl : Integrable (fun t => g (p.left j t)) (p.law (j+1) μ) :=
    ((p.left_law j μ).integrable_comp hm.aestronglyMeasurable).mpr hi
  have hr : Integrable (fun t => g (p.right j t)) (p.law (j+1) μ) :=
    ((p.right_law j μ).integrable_comp hm.aestronglyMeasurable).mpr hi
  rw [integral_div,integral_add hl hr,Allocation.reindex_integral (p.left_law j μ) hm,
    Allocation.reindex_integral (p.right_law j μ) hm]
  ring

def amount (p : Plan) (μ : Measure Ω) (X : Ω → ℝ) (T : ℝ) (j : ℕ) :=
  ∫ t, p.gain T j (p.sample j X t) ∂p.law j μ

omit [IsProbabilityMeasure μ] in
theorem amount_nonneg (hp : p.Valid) (μ : Measure Ω) (X : Ω → ℝ) (T : ℝ) (j : ℕ) :
    0 ≤ p.amount μ X T j := integral_nonneg fun _ => (gain_mem hp T _).1

theorem telescoping (hp : p.Valid) (T : ℝ) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hX : Measurable X) (j : ℕ) :
    ∑ i ∈ Finset.range (j+1), p.amount μ X T i = p.accumulated μ X T j := by
  induction j with
  | zero => simp [amount,accumulated,G]
  | succ j ih =>
    rw [Finset.sum_range_succ,ih,amount]
    simp only [gain]
    rw [integral_sub (accumulated_int hp _ _ hX) (prior_int hp _ _ hX),prior_mean hp T μ hX]
    exact add_sub_cancel _ _

theorem amount_sum (hp : p.Valid) (g : Good μ X T) :
    HasSum (p.amount μ X T) 1 := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (amount_nonneg hp _ _ _),← tendsto_add_atTop_iff_nat 1]
  simp only [telescoping hp T μ g.ms]
  exact accumulated_limit hp g

theorem amount_integral (hp : p.Valid) (T : ℝ) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hX : Measurable X) (j : ℕ) :
    (∫⁻ t, ENNReal.ofReal (p.gain T j (p.sample j X t)) ∂p.law j μ) =
      ENNReal.ofReal (p.amount μ X T j) :=
  (ofReal_integral_eq_lintegral_ofReal (gain_int hp T j hX)
    (Eventually.of_forall fun _ => (gain_mem hp _ _).1)).symm

theorem amount_total (hp : p.Valid) (g : Good μ X T) :
    ∑' j, ENNReal.ofReal (p.amount μ X T j) = 1 := by
  have h := amount_sum hp g
  rw [← ENNReal.ofReal_tsum_of_nonneg (amount_nonneg hp _ _ _) h.summable,
    h.tsum_eq,ENNReal.ofReal_one]

end Plan

end GaussianTilts.Paper.Balanced.Wrapper
