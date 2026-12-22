module

public import GaussianTilts.HardBump

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set Metric
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Paper.Hard

open scoped ContDiff

def signal (x : ℝ) := tanh x / 16
def signalD (x : ℝ) := (1-tanh x ^ 2)/16
def signalDD (x : ℝ) := -2*tanh x*signalD x
def reward (s t : ℝ) := 1+signal s + bump t

theorem signal_cont : ContDiff ℝ ∞ signal := by
  unfold signal
  simp_rw [tanh_eq_sinh_div_cosh]
  exact (Real.contDiff_sinh.div Real.contDiff_cosh (fun x => (cosh_pos x).ne')).div_const _

theorem signal_bound (x : ℝ) : |signal x| ≤ 1/16 := by
  rw [signal,abs_div,abs_of_pos (by norm_num : (0:ℝ)<16)]
  exact div_le_div_of_nonneg_right (abs_tanh_lt_one x).le (by norm_num)

theorem signalD_bound (x : ℝ) : |signalD x| ≤ 1/16 := by
  unfold signalD
  exact abs_le.mpr ⟨by linarith [tanh_sq_lt_one x],by linarith [sq_nonneg (tanh x)]⟩

theorem signalDD_bound (x : ℝ) : |signalDD x| ≤ 1/8 := by
  rw [signalDD,abs_mul,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left (abs_tanh_lt_one x).le (by norm_num))
    (signalD_bound x) (abs_nonneg _) (by norm_num)).trans (by norm_num)

theorem tanh_deriv (x : ℝ) : HasDerivAt tanh (1-tanh x ^ 2) x := by
  have h := (hasDerivAt_sinh x).div (hasDerivAt_cosh x) (cosh_pos x).ne'
  have he : tanh = sinh / cosh := funext tanh_eq_sinh_div_cosh
  rw [tanh_eq_sinh_div_cosh,he]
  convert h using 1
  have hp := cosh_pos x
  field_simp

theorem signal_deriv (x : ℝ) : HasDerivAt signal (signalD x) x :=
  (tanh_deriv x).div_const 16

theorem signal_deriv₂ (x : ℝ) : HasDerivAt signalD (signalDD x) x := by
  have h := (((tanh_deriv x).fun_pow 2).const_sub (1:ℝ)).div_const 16
  unfold signalD signalDD
  convert h using 1
  unfold signalD
  norm_num
  ring

theorem reward_min (s t : ℝ) : 15/16 ≤ reward s t := by
  unfold reward
  linarith [(abs_le.mp (signal_bound s)).1,bump_pos t]

theorem reward_pos (s t : ℝ) : 0 < reward s t := by linarith [reward_min s t]

theorem reward_max (s t : ℝ) : reward s t ≤ 72 := by
  unfold reward
  linarith [(abs_le.mp (signal_bound s)).2,bump_bound t]

def rewardD (s t a b : ℝ) := signalD s*a + bumpD t*b
def rewardDD (s t a b : ℝ) := signalDD s*a^2 + bumpDD t*b^2

theorem reward_deriv {s t : ℝ → ℝ} {a b x : ℝ}
    (hs : HasDerivAt s a x) (ht : HasDerivAt t b x) :
    HasDerivAt (fun x => reward (s x) (t x)) (rewardD (s x) (t x) a b) x :=
  (((signal_deriv _).comp x hs).const_add _).add ((bump_deriv _).comp x ht)

theorem reward_deriv₂ {s t : ℝ → ℝ} {a b x : ℝ}
    (hs : HasDerivAt s a x) (ht : HasDerivAt t b x) :
    HasDerivAt (fun x => rewardD (s x) (t x) a b) (rewardDD (s x) (t x) a b) x := by
  have h := (((signal_deriv₂ _).comp x hs).mul_const a).add
    (((bump_deriv₂ _).comp x ht).mul_const b)
  unfold rewardDD
  rw [pow_two,pow_two,← mul_assoc,← mul_assoc (bumpDD _)]
  exact h

end GaussianTilts.Paper.Hard
