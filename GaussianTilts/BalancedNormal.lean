module
public import GaussianTilts.BalancedExcess
public import GaussianTilts.MissNormal
public import GaussianTilts.BalancedNarrow

@[expose] public section

/-! The normal excess and a first tail enclosure. -/

open MeasureTheory hiding pdf
open ProbabilityTheory Real Set Filter Topology
open scoped NNReal
noncomputable section
namespace GaussianTilts.Paper.Balanced

open Miss

theorem pdf_limit : Tendsto pdf atTop (𝓝 0) := by
  have h := tendsto_exp_atBot.comp
    ((tendsto_pow_atTop (by decide : 2 ≠ 0)).const_mul_atTop_of_neg
      (by norm_num : -(1/2:ℝ) < 0))
  have he (x : ℝ) : -x^2 / 2 = -(1/2:ℝ) * x^2 := by ring
  unfold pdf
  simpa only [he, Function.comp_def, mul_zero] using h.const_mul ((√(2*π))⁻¹)

theorem moment_on_tail (z : ℝ) :
    (∫ u in Ioi z, u ∂seedLaw) = pdf z := by
  have hi : Integrable (fun x => pdf x * x) := by
    have he (x : ℝ) : pdf x * x = (√(2*π))⁻¹ * (x * exp (-(1/2:ℝ) * x^2)) := by
      rw [pdf,show -x^2/2 = -(1/2:ℝ) * x^2 by ring]
      ring
    simp only [he]
    exact (integrable_mul_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1/2)).const_mul _
  have hd (x : ℝ) : HasDerivAt (fun u => -pdf u) (pdf x * x) x := by
    convert (pdf_deriv x).neg using 1
    ring
  have he := integral_Ioi_of_hasDerivAt_of_tendsto' (a := z) (fun x _ => hd x)
    hi.integrableOn pdf_limit.neg
  rw [← integral_indicator measurableSet_Ioi,seedLaw,
    integral_gaussianReal_eq_integral_smul one_ne_zero,← pdf_eq]
  simp only [smul_eq_mul, ← Set.indicator_mul_right (Ioi z) pdf (fun u => u)]
  rw [integral_indicator measurableSet_Ioi,he]
  ring

theorem excess_formula (z : ℝ) : excess z = z * (1 - survival z) + pdf z := by
  have hi : Integrable (fun u : ℝ => u) seedLaw := IsGaussian.integrable_id
  have hj := (integrable_const (μ := seedLaw) z).sub' hi
  have hk := hi.sub' (integrable_const z)
  have he (u : ℝ) :
      max (z-u) 0 = z-u + (Ioi z).indicator (fun x => x-z) u := by
    rcases le_or_gt u z with h|h
    · rw [max_eq_left (sub_nonneg.mpr h),indicator_of_notMem (notMem_Ioi.mpr h),add_zero]
    · rw [max_eq_right (sub_nonpos.mpr h.le),indicator_of_mem (mem_Ioi.mpr h)]
      ring
  change (∫ u, max (z-u) 0 ∂seedLaw) = _
  simp only [he]
  rw [integral_add hj (hk.indicator measurableSet_Ioi),integral_sub (integrable_const _) hi,
    integral_indicator measurableSet_Ioi,integral_sub hi.integrableOn (integrable_const _),
    moment_on_tail,integral_const,setIntegral_const,probReal_univ,smul_eq_mul,one_mul,
    seedLaw,integral_id_gaussianReal,survival]
  ring

theorem survival_mills (z : ℝ) : z * survival z ≤ pdf z := by
  have hi : Integrable (fun u : ℝ => u) seedLaw := IsGaussian.integrable_id
  have he : (∫ _u in Ioi z, z ∂seedLaw) ≤ ∫ u in Ioi z, u ∂seedLaw :=
    setIntegral_mono_on (integrable_const _) hi.integrableOn measurableSet_Ioi
      (fun _ h => le_of_lt h)
  rw [setIntegral_const,smul_eq_mul,mul_comm,moment_on_tail] at he
  exact he

theorem psi_le_survival {z t : ℝ} (h : excess z ≤ t) : psi t ≤ survival z := by
  have hb : BddBelow (insert 1 (survival '' {z | excess z ≤ t})) := by
    refine ⟨0, fun x hx => ?_⟩
    rcases hx with rfl|⟨x,_,rfl⟩
    · exact zero_le_one
    · exact measureReal_nonneg
  exact csInf_le hb (Or.inr ⟨z,h,rfl⟩)

theorem pdf_zero_upper : (√(2*π))⁻¹ ≤ 0.399 := by
  rw [← one_div,div_le_iff₀ (by positivity),← div_le_iff₀' (by norm_num)]
  rw [le_sqrt (by norm_num) (by positivity)]
  linarith [pi_gt_d4]

theorem psi_fast : psi 2.44 ≤ 0.012 := by
  have h : pdf 2.4 ≤ 0.024 := by
    have he : exp (-2.4^2/2) ≤ 0.06 := by
      apply Arc.exp_reduce (y := 0.836) <;> norm_num [Arc.polynomial,Finset.sum_range_succ,Nat.factorial]
    have hh := mul_le_mul pdf_zero_upper he (exp_pos _).le (by norm_num)
    unfold pdf
    linarith
  apply le_trans (psi_le_survival (z := 2.4) ?_)
  · linarith [survival_mills 2.4]
  · rw [excess_formula]
    have hp : 0 ≤ survival 2.4 := measureReal_nonneg
    linarith

end GaussianTilts.Paper.Balanced
