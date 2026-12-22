module

public import GaussianTilts.HardSignal

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set Metric
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Paper.Hard

variable {a b R : ℝ}

theorem rewardD_bound (s t : ℝ) (ha : |a| ≤ R) (hb : |b| ≤ R) :
    |rewardD s t a b| ≤ (5/16)*R := by
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  linarith [mul_le_mul (signalD_bound s) ha (abs_nonneg a) (by norm_num),
    mul_le_mul (bumpD_bound t) hb (abs_nonneg b) (by norm_num)]

theorem rewardDD_bound (s t : ℝ) (ha : |a| ≤ R) (hb : |b| ≤ R) :
    |rewardDD s t a b| ≤ (3/16)*R^2 := by
  have ha' : |a^2| ≤ R^2 := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg a) ha _
  have hb' : |b^2| ≤ R^2 := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg b) hb _
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  linarith [mul_le_mul (signalDD_bound s) ha' (abs_nonneg _) (by norm_num),
    mul_le_mul (bumpDD_bound t) hb' (abs_nonneg _) (by norm_num),sq_nonneg R]

def line (s t a b x : ℝ) := log (reward (s+x*a) (t+x*b))
def lineD (s t a b x : ℝ) := rewardD (s+x*a) (t+x*b) a b / reward (s+x*a) (t+x*b)
def lineDD (s t a b x : ℝ) :=
  rewardDD (s+x*a) (t+x*b) a b / reward (s+x*a) (t+x*b) - lineD s t a b x ^ 2

theorem affine_deriv (s a x : ℝ) : HasDerivAt (fun x => s+x*a) a x := by
  simpa using ((hasDerivAt_id' x).mul_const a).const_add s

theorem line_deriv (s t a b x : ℝ) : HasDerivAt (line s t a b) (lineD s t a b x) x :=
  (reward_deriv (affine_deriv s a x) (affine_deriv t b x)).log (reward_pos _ _).ne'

theorem line_deriv₂ (s t a b x : ℝ) : HasDerivAt (lineD s t a b) (lineDD s t a b x) x := by
  have hu := affine_deriv s a x
  have hv := affine_deriv t b x
  have hp := reward_pos (s+x*a) (t+x*b)
  have h := (reward_deriv₂ hu hv).div (reward_deriv hu hv) hp.ne'
  unfold lineDD
  convert h using 1
  · rfl
  unfold lineD
  field_simp

theorem lineD_bound (s t x : ℝ) (ha : |a| ≤ R) (hb : |b| ≤ R) :
    |lineD s t a b x| ≤ R/3 := by
  have hR := (abs_nonneg a).trans ha
  rw [lineD,abs_div,abs_of_pos (reward_pos _ _),div_le_iff₀ (reward_pos _ _)]
  exact (rewardD_bound _ _ ha hb).trans (by
    nlinarith [mul_le_mul_of_nonneg_right (reward_min (s+x*a) (t+x*b)) hR])

theorem lineDD_bound (s t x : ℝ) (ha : |a| ≤ R) (hb : |b| ≤ R) :
    |lineDD s t a b x| ≤ R^2/2 := by
  have h₁ := pow_le_pow_left₀ (abs_nonneg _) (lineD_bound s t x ha hb) 2
  rw [sq_abs] at h₁
  have h₂ : |rewardDD (s+x*a) (t+x*b) a b / reward (s+x*a) (t+x*b)| ≤ R^2/5 := by
    rw [abs_div,abs_of_pos (reward_pos _ _),div_le_iff₀ (reward_pos _ _)]
    exact (rewardDD_bound _ _ ha hb).trans (by
      nlinarith [mul_le_mul_of_nonneg_right (reward_min (s+x*a) (t+x*b)) (sq_nonneg R)])
  unfold lineDD
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg (sq_nonneg (lineD s t a b x))]
  linarith [sq_nonneg R]

theorem line_lip (s t : ℝ) (ha : |a| ≤ R) (hb : |b| ≤ R) :
    |line s t a b 1 - line s t a b 0| ≤ R := by
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (f := line s t a b) (C := R)
    (fun x _ => (line_deriv _ _ _ _ x).differentiableAt) (fun x _ => by
      rw [(line_deriv s t a b x).deriv,Real.norm_eq_abs]
      exact (lineD_bound s t x ha hb).trans (by linarith [(abs_nonneg a).trans ha]))
    (show Convex ℝ (Set.univ : Set ℝ) from convex_univ) (mem_univ (0:ℝ)) (mem_univ 1)
  simpa [Real.norm_eq_abs] using h

end GaussianTilts.Paper.Hard
