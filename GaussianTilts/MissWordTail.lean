module

public import GaussianTilts.MissWordRange
public import GaussianTilts.StepGaussian

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Set Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Miss.Word

open Paper

variable {d B u : ℕ} {ε : ℝ} {f : E d → ℝ}

def radius (d B : ℕ) (ε : ℝ) := d+B+1+⌈4/ε⌉₊

theorem radius_ge (d B : ℕ) (ε : ℝ) :
    (d:ℝ)+B+1+4/ε ≤ radius d B ε := by
  unfold radius
  push_cast
  exact add_le_add_right (Nat.le_ceil _) _

def outside (d u : ℕ) := {x : E d | (u:ℝ) < ‖x‖}

theorem outside_measurable (d u : ℕ) : MeasurableSet (outside d u) :=
  measurableSet_lt measurable_const measurable_id.norm

theorem norm_input (hf : Lip (√(B:ℝ)) f) :
    IsInput (√(B:ℝ)+1) (fun x => f x + ‖x‖) := by
  apply (lip_iff (by positivity)).mp
  intro x y
  rw [add_sub_add_comm,add_mul,one_mul]
  exact (abs_add_le _ _).trans (add_le_add (hf _ _) (abs_norm_sub_norm_le _ _))

theorem log_growth (hf : Lip (√(B:ℝ)) f) :
    Real.log (∫ x, Real.exp (f x + ‖x‖) ∂gaussian d) ≤
      Real.log (∫ x, Real.exp (f x) ∂gaussian d) + ((d:ℝ)+B+1) := by
  have h := (lip_iff (Real.sqrt_nonneg _)).mp hf
  have hl := Local.mean_le_log_moment h.integrable h.integrable_exp
  have hu := gaussian_cgf_upper (by positivity) (norm_input hf) 1
  simp only [cgf,mgf,one_mul,one_pow,mul_one] at hu
  have hi : Integrable (fun x => ‖x‖) (gaussian d) := (IsGaussian.integrable_id (μ := gaussian d)).norm
  rw [integral_add h.integrable hi] at hu
  have hb : (√(B:ℝ)+1)^2/2 ≤ (B:ℝ)+1 := by
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg B),sq_nonneg (√(B:ℝ)-1)]
  linarith [Local.norm_mean_le d, sqrt_le d]

theorem outer_integral (hf : Lip (√(B:ℝ)) f) (u : ℕ) :
    (∫ x in outside d u, Real.exp (f x) ∂gaussian d) ≤
      Real.exp (-(u:ℝ)) * (∫ x, Real.exp (f x + ‖x‖) ∂gaussian d) := by
  have h := (lip_iff (Real.sqrt_nonneg _)).mp hf
  rw [← integral_indicator (outside_measurable _ _),← integral_const_mul]
  exact integral_mono (h.integrable_exp.indicator (outside_measurable _ _))
    ((norm_input hf).integrable_exp.const_mul _) (fun x => by
      by_cases hx : x ∈ outside d u
      · rw [indicator_of_mem hx,← Real.exp_add,Real.exp_le_exp]
        change (u:ℝ) < ‖x‖ at hx
        linarith
      · rw [indicator_of_notMem hx]
        positivity)

theorem tilted_tail (hf : Lip (√(B:ℝ)) f) (he : 0 < ε) :
    (tilt f).real (outside d (radius d B ε)) ≤ ε/4 := by
  have h := (lip_iff (Real.sqrt_nonneg _)).mp hf
  change ((gaussian d).tilted f).real _ ≤ _
  rw [tilted_real_apply h.integrable_exp _]
  have hv := integral_exp_pos h.integrable_exp
  have hw := integral_exp_pos (norm_input hf).integrable_exp
  refine le_trans (div_le_div_of_nonneg_right (outer_integral hf _) hv.le) ?_
  have h₁ : Real.exp (-(radius d B ε:ℝ)) * (∫ x, Real.exp (f x + ‖x‖) ∂gaussian d) /
      (∫ x, Real.exp (f x) ∂gaussian d) ≤ Real.exp (-(4/ε)) := by
    conv_lhs =>
      arg 1;arg 2;rw [← Real.exp_log hw]
    conv_lhs =>
      arg 2;rw [← Real.exp_log hv]
    rw [← Real.exp_add,← Real.exp_sub,Real.exp_le_exp]
    linarith [log_growth hf,radius_ge d B ε]
  refine h₁.trans ?_
  rw [Real.exp_neg,← one_div,div_le_iff₀ (Real.exp_pos _)]
  have ht := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (4/ε)) he.le
  rw [mul_add,mul_div_cancel₀ _ he.ne'] at ht
  linarith

end GaussianTilts.Miss.Word
