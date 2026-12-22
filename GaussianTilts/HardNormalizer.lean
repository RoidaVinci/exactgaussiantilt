module

public import GaussianTilts.HardMax
public import GaussianTilts.Additional
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set Metric
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Paper.Hard

theorem beta_pos : 0 < beta := by norm_num [beta]

theorem amplitude_pos : 0 < amplitude := exp_pos _

theorem offset_sq : beta * offset^2 = 9*π/2 := by
  have hp := beta_pos
  rw [offset,sq_sqrt (by positivity), mul_div_cancel₀ _ hp.ne']

/-- Normalizing mass as a function of the squared radius. -/
def normal (p : ℝ) := 1 + amplitude * exp (-(9*π/2)/(1+2*beta*p)) / √(1+2*beta*p)

theorem normal_pos {p : ℝ} (hp : 0 < p) : 0 < normal p := by
  have hb := beta_pos
  have ha := amplitude_pos
  unfold normal
  positivity

theorem normal_cont {p : ℝ} (hp : 0 < p) : ContinuousAt normal p := by
  have hb := beta_pos
  unfold normal
  fun_prop (disch := positivity)

def width (z : ℂ) := 1 + 2*(beta:ℂ)/z

def analyticZ (z : ℂ) :=
  1 + (amplitude:ℂ) * Complex.exp (-(9*(π:ℂ)/2)/width z - Complex.log (width z)/2)

theorem width_real (q : ℝ) : width q = ((1+2*beta*q⁻¹:ℝ):ℂ) := by
  unfold width
  push_cast
  rw [div_eq_mul_inv]

theorem analyticZ_real {q : ℝ} (hq : 0 < q) : analyticZ q = (normal q⁻¹ : ℂ) := by
  have hb := beta_pos
  have he : 0 < 1+2*beta*q⁻¹ := by positivity
  rw [analyticZ,width_real q,← Complex.ofReal_log he.le,Complex.exp_sub,normal,
      ← Complex.ofReal_ofNat (n := 2)]
  have ht := congrArg Complex.ofReal (Real.exp_half (log (1+2*beta*q⁻¹)))
  rw [exp_log he] at ht
  push_cast at ht ⊢
  rw [ht,← mul_div_assoc]

theorem width_root : width root = 2 + 2*Complex.I := by
  apply Complex.ext <;> norm_num [width,beta, Complex.div_re,Complex.div_im,Complex.normSq_apply,
    root_re,root_im,Complex.mul_re,Complex.mul_im]

theorem log_width_root :
    Complex.log (width root) = (Real.log 8:ℂ)/2 + ((π:ℂ)/4)*Complex.I := by
  have hn : ‖width root‖ = √8 := by
    rw [← Real.sqrt_sq (norm_nonneg (width root)),Complex.sq_norm,Complex.normSq_apply,width_root]
    norm_num
  have hi : (width root).im / ‖width root‖ = sin (π/4) := by
    rw [hn,width_root,Real.sin_pi_div_four]
    norm_num
    have h : √(8:ℝ) = 2*√2 := by
      rw [show (8:ℝ) = 2^2*2 by norm_num,Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num)]
    rw [h]
    have he := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
    field_simp
    nlinarith
  apply Complex.ext
  · rw [Complex.log_re,hn,Real.log_sqrt (by norm_num)]
    norm_num [Complex.div_re,Complex.div_im,Complex.normSq_apply,Complex.log_re,Complex.log_im]
  · rw [Complex.log_im,Complex.arg_of_re_nonneg (by norm_num [width_root]),hi,
      Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
    norm_num [Complex.div_re,Complex.div_im,Complex.normSq_apply,Complex.log_re,Complex.log_im]

theorem analyticZ_root : analyticZ root = 0 := by
  have he : -((9:ℂ)*π/2)/width root = -9*π/8 + (9*π/8)*Complex.I := by
    rw [width_root]
    apply Complex.ext <;> norm_num [Complex.div_re,Complex.div_im,Complex.normSq_apply,
      Complex.mul_re,Complex.mul_im]
    ring
  rw [analyticZ,amplitude,Complex.ofReal_exp,← Complex.exp_add,he,log_width_root]
  push_cast
  rw [show (Real.log 8:ℂ)/4 + 9*π/8 +
      (-9*π/8 + 9*π/8*Complex.I - ((Real.log 8:ℂ)/2 + π/4*Complex.I)/2) =
      π * Complex.I by ring,Complex.exp_pi_mul_I]
  ring

end GaussianTilts.Paper.Hard
