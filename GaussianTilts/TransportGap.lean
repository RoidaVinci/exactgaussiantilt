module

public import GaussianTilts.TransportMixture
public import GaussianTilts.Poincare

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section

namespace GaussianTilts.Transport

/-! The mixture Poincaré bound. Centering at the Gaussian mean also gives the
bound for every negative offset, with the same upper constant as at zero. -/

variable {d : ℕ} {A b L ξ : ℝ} {f g : Space d → ℝ}

def gapScale (L : ℝ) := Real.exp (L^2/8)/L
def gapConstant (A : ℝ) := Real.exp A * (24 + 4*traceConstant)

theorem gapConstant_positive (A : ℝ) : 0 < gapConstant A := by
  have := traceConstant_positive
  unfold gapConstant
  positivity

theorem gapScale_positive (hL : 1 ≤ L) : 0 < gapScale L :=
  div_pos (Real.exp_pos _) (by linarith)

theorem gapScale_lower (hL : 1 ≤ L) : 1 ≤ 8 * gapScale L := by
  rw [gapScale, ← mul_div_assoc, le_div_iff₀ (by linarith : 0 < L)]
  nlinarith [Real.add_one_le_exp (L^2/8)]

theorem trace_at_zero (hL : 1 ≤ L) :
    traceBound L 0 ≤ 2*traceConstant * gapScale L := by
  have h := mul_pos traceConstant_positive (gapScale_positive hL)
  have he : Real.exp (-L^2/128) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  change (traceConstant * gapScale L) * _ ≤ _
  rw [neg_zero, zero_div, Real.exp_zero]
  linarith [mul_le_mul_of_nonneg_left he h.le]

theorem testBound.memLp (hg : ContDiff ℝ 1 g) (h : testBound g)
    (μ : Measure (Space d)) [IsFiniteMeasure μ] : MemLp g 2 μ := by
  obtain ⟨K,hK⟩ := h
  exact MemLp.of_bound hg.continuous.aestronglyMeasurable K
    (Eventually.of_forall fun x => (Real.norm_eq_abs _).trans_le (hK x).1)

theorem testBound.centered_integrable (hg : ContDiff ℝ 1 g) (h : testBound g)
    (μ : Measure (Space d)) [IsFiniteMeasure μ] (c : ℝ) :
    Integrable (fun x => (g x - c)^2) μ :=
  ((h.memLp hg μ).sub (memLp_const c)).integrable_sq

theorem testBound.centered_transfer (hg : ContDiff ℝ 1 g) (h : testBound g)
    {μ η : Measure (Space d)} [IsFiniteMeasure μ] [IsFiniteMeasure η] (c : ℝ)
    {T : Space d → Space d} (hm : MeasurePreserving T μ η) :
    (∫ y, (g y-c)^2 ∂η) ≤ 2 * (∫ x, (g (T x)-g x)^2 ∂μ) + 2 * ∫ x, (g x-c)^2 ∂μ := by
  have h₁ : Integrable (fun x => (g (T x)-g x)^2) μ :=
    (((h.memLp hg η).comp_measurePreserving hm).sub (h.memLp hg μ)).integrable_sq
  have h₂ := h.centered_integrable hg μ c
  have h₃ := h.centered_integrable hg η c
  have h₄ : Integrable (fun x => (g (T x)-c)^2) μ := hm.integrable_comp_of_integrable h₃
  have he : (∫ y, (g y-c)^2 ∂η) = ∫ x, (g (T x)-c)^2 ∂μ := by
    rw [← hm.map_eq]
    exact integral_map hm.measurable.aemeasurable (Measurable.aestronglyMeasurable
      (by have := hg.continuous; fun_prop))
  rw [he, ← integral_const_mul, ← integral_const_mul, ← integral_add (h₁.const_mul 2)
    (h₂.const_mul 2)]
  refine integral_mono h₄ ((h₁.const_mul 2).add (h₂.const_mul 2)) ?_
  intro x
  simp only
  nlinarith [sq_nonneg (g (T x) - 2*g x + c)]

theorem weighted_gap_arithmetic {G P V W : ℝ} (hL : 1 ≤ L) (hA : 0 ≤ A) (hb : b ≤ A)
    (hG : 0 ≤ G) (hP : 0 ≤ P) (hV : V ≤ G)
    (hW : W ≤ 2*(traceBound L 0 * (G+P)) + 2*V) :
    (V + Real.exp b * W) / (1+Real.exp b) ≤
    gapConstant A * gapScale L * ((G + Real.exp b*P) / (1+Real.exp b)) := by
  have hE := Real.one_le_exp hA
  have he := Real.exp_le_exp.mpr hb
  have e := (Real.exp_pos b).le
  have htrace := (traceBound_positive (b := 0) hL).le
  let S := G + Real.exp b*P
  have hGS : G ≤ S := le_add_of_nonneg_right (mul_nonneg e hP)
  have hS := hG.trans hGS
  have hVS : V ≤ Real.exp A*S := (hV.trans hGS).trans (le_mul_of_one_le_left hS hE)
  have hVS' : Real.exp b * V ≤ Real.exp A*S :=
    (mul_le_mul_of_nonneg_left (hV.trans hGS) e).trans (mul_le_mul_of_nonneg_right he hS)
  have hPP : Real.exp b*(G+P) ≤ Real.exp A*S := by
    unfold S
    rw [mul_add, mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right he hG)
      (le_mul_of_one_le_left (mul_nonneg e hP) hE)
  have hTS := mul_le_mul_of_nonneg_left hPP htrace
  rw [← mul_div_assoc, div_le_div_iff_of_pos_right (by positivity)]
  calc
    _ ≤ (3+2*traceBound L 0)*(Real.exp A*S) := by
      linarith [mul_le_mul_of_nonneg_left hW e]
    _ ≤ (24+4*traceConstant)*gapScale L*(Real.exp A*S) := by
      apply mul_le_mul_of_nonneg_right _ (mul_nonneg (Real.exp_pos _).le hS)
      linarith [gapScale_lower hL, trace_at_zero hL]
    _ = _ := by unfold gapConstant S; ring

/-- The Poincaré part of Theorem 12 for all offsets b ≤ A, in particular |b| ≤ A. -/
theorem mixture_poincare (hL : 1 ≤ L) (hξ : ξ ≤ 1) (hf : IsObserved (L^2) ξ f)
    (hA : 0 ≤ A) (hb : b ≤ A) (hg : ContDiff ℝ 1 g) (h : testBound g) :
    Var[g; mixture f b] ≤ gapConstant A * gapScale L *
      ∫ x, ‖fderiv ℝ g x‖^2 ∂mixture f b := by
  have := hf.probability
  have := mixture_probability hf.probability b
  obtain ⟨T,hT,hmap,htrace⟩ := trace_theorem hL hξ hf
  let c := ∫ x, g x ∂gaussian d
  have ht := htrace 0 le_rfl g hg h
  have h₁ := energy_integrable hg h (gaussian d)
  have h₂ := energy_integrable hg h (target f)
  change _ ≤ traceBound L 0 * ∫ x, energy g x ∂nu f 0 at ht
  rw [nu_integral h₁ h₂, Real.exp_zero, one_mul] at ht
  have hc := h.centered_transfer hg c ⟨hT,hmap⟩
  have hV := gaussian_poincare hg h
  rw [variance_eq_integral hg.continuous.aemeasurable] at hV
  have hm := (h.memLp hg (mixture f b)).aestronglyMeasurable
  have hs := variance_le_expectation_sq (μ := mixture f b)
    (show AEStronglyMeasurable (fun x => g x-c) (mixture f b)
      from hm.sub aestronglyMeasurable_const)
  rw [variance_sub_const hm] at hs
  change _ ≤ (∫ x, (g x-c)^2 ∂mixture f b) at hs
  refine hs.trans ?_
  change _ ≤ gapConstant A * gapScale L * ∫ x, energy g x ∂mixture f b
  rw [mixture_integral (h.centered_integrable hg _ c) (h.centered_integrable hg _ c),
    mixture_integral h₁ h₂]
  exact weighted_gap_arithmetic hL hA hb (integral_nonneg (energy_nonneg _))
    (integral_nonneg (energy_nonneg _)) hV
    (hc.trans (add_le_add (mul_le_mul_of_nonneg_left ht (by norm_num)) le_rfl))

end GaussianTilts.Transport
