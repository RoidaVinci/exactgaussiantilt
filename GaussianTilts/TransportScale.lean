module

public import GaussianTilts.TransportIntegrals

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section

namespace GaussianTilts.Transport

/-! Dimension-free bounds at the critical exponential scale. -/

def widthConstant : ℝ := 1200 + 18*Real.sqrt π
def traceConstant : ℝ := 2 * widthConstant^2 * Real.exp 2
def width (L b : ℝ) := widthConstant * Real.exp (1+L^2/16) *
  (Real.exp (-b/8) + Real.exp (-L^2/128))
def traceBound (L b : ℝ) := traceConstant * (Real.exp (L^2/8) / L) *
  (Real.exp (-b/4) + Real.exp (-L^2/128))

variable {L b r u : ℝ}

theorem widthConstant_positive : 0 < widthConstant := by unfold widthConstant; positivity

theorem traceConstant_positive : 0 < traceConstant := by
  have := widthConstant_positive
  unfold traceConstant
  positivity

theorem width_positive (L b : ℝ) : 0 < width L b := by
  have := widthConstant_positive
  unfold width
  positivity

theorem traceBound_positive (hL : 1 ≤ L) : 0 < traceBound L b := by
  have := traceConstant_positive
  have hpos : 0 < L := by linarith
  unfold traceBound
  positivity

theorem edge_small (hL : 1 ≤ L) :
    L * (∫ t, edge L t ∂timeLaw) ≤
      widthConstant * Real.exp (1+L^2/16) * Real.exp (-L^2/128) := by
  have hp : 0 < L := by linarith
  have hc : 1152 ≤ widthConstant := by
    unfold widthConstant
    linarith [Real.sqrt_nonneg π]
  have hl : L*(L+8) ≤ widthConstant * Real.exp (L^2/128) := by
    calc
      _ ≤ 1152 * Real.exp (L^2/128) := by
        nlinarith [Real.add_one_le_exp (L^2/128), mul_nonneg hp.le (sub_nonneg.mpr hL)]
      _ ≤ _ := mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le
  rw [edge_integral, ← mul_assoc]
  refine (mul_le_mul_of_nonneg_right hl (Real.exp_pos _).le).trans_eq ?_
  rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
  congr 2
  ring

theorem width_linear (L b : ℝ) : width L b =
    widthConstant * Real.exp (1+L^2/16) * Real.exp (-L^2/128) +
    widthConstant * Real.exp (1+L^2/16-b/8) := by
  rw [width, mul_add, add_comm, mul_assoc _ (Real.exp (1+L^2/16)) (Real.exp (-b/8)),
    ← Real.exp_add, neg_div 8 b, ← sub_eq_add_neg]

/-- Uniform over paths at each time. This gives the first power of the width. -/
theorem envelope_integral_le (hL : 1 ≤ L) :
    (∫ t, envelope L b t ∂timeLaw) ≤ width L b := by
  have he : 0 ≤ ∫ t, edge L t ∂timeLaw := integral_nonneg fun _ => edge_nonneg hL
  unfold envelope
  rw [integral_add (edge_integrable hL) ((middle_integrable hL).restrict), width_linear]
  apply add_le_add
  · exact (le_mul_of_one_le_left he hL).trans (edge_small hL)
  · exact (middle_time hL).trans
      (mul_le_mul_of_nonneg_right (by unfold widthConstant; linarith) (Real.exp_pos _).le)

/-- Integrated at each fixed path. The extra 1/L comes from the absolute-value penalty. -/
theorem weight_integral_le (hL : 1 ≤ L) (hb : 0 ≤ b) (hr : 0 ≤ r) :
    (∫ t, weight L b r u t ∂timeLaw) ≤ width L b / L := by
  have hp : 0 < L := by linarith
  have h₁ := edge_integrable hL
  have h₂ := fixedMiddle_integrable L b r u
  have hle : (∫ t, weight L b r u t ∂timeLaw) ≤
      ∫ t, edge L t + fixedMiddle L b r u t ∂timeLaw :=
    setIntegral_mono_on (weight_integrable _ _ _ _) (h₁.add h₂)
      measurableSet_Ioo (fun _ ht => fixed_bound hL hb hr ht)
  refine hle.trans ?_
  rw [integral_add h₁ h₂, le_div_iff₀ hp, mul_comm, mul_add, width_linear]
  apply add_le_add (edge_small hL)
  refine (mul_le_mul_of_nonneg_left (fixedMiddle_time hL hr) hp.le).trans ?_
  rw [← mul_assoc, mul_div_cancel₀ _ hp.ne']
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  unfold widthConstant
  linarith [Real.sqrt_nonneg π]

theorem widths_product_le (hL : 1 ≤ L) :
    width L b / L * width L b ≤ traceBound L b := by
  have hp : 0 < L := by linarith
  have h₁ :
      (Real.exp (-b/8) + Real.exp (-L^2/128))^2 ≤
      2 * (Real.exp (-b/4) + Real.exp (-L^2/128)) := by
    have h₂ : Real.exp (-b/8)^2 = Real.exp (-b/4) := by
      rw [sq, ← Real.exp_add]
      congr 1
      ring
    have h₃ : Real.exp (-L^2/128)^2 ≤ Real.exp (-L^2/128) := by
      rw [sq, ← Real.exp_add, Real.exp_le_exp]
      nlinarith
    nlinarith [sq_nonneg (Real.exp (-b/8) - Real.exp (-L^2/128))]
  have h₄ : Real.exp (1+L^2/16)^2 = Real.exp 2 * Real.exp (L^2/8) := by
    rw [sq, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  rw [div_mul_eq_mul_div, ← sq, width, mul_pow, mul_pow, h₄]
  refine (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left h₁ (by positivity :
      0 ≤ widthConstant^2 * (Real.exp 2 * Real.exp (L^2/8)))) hp.le).trans_eq ?_
  unfold traceBound traceConstant
  ring

end GaussianTilts.Transport
