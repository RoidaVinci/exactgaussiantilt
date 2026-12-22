module

public import GaussianTilts.AllocSigns

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Allocation

/-! The construction uses the ratio S/T as its input. -/

def reward (x : ℝ) := max (Real.log x + 1) 0

theorem reward_nonneg (x : ℝ) : 0 ≤ reward x := le_max_right _ _

theorem reward_le {x : ℝ} (hx : 0 < x) : reward x ≤ x :=
  max_le (by linarith [Real.log_le_sub_one_of_pos hx]) hx.le

theorem reward_measurable : Measurable reward := by unfold reward; fun_prop

/-- The exact exponential improvement needed for higher moments. -/
def expFactor (p : ℕ) := Real.exp 1 * ((p:ℝ) / Real.exp 1)^p

theorem expFactor_pos {p : ℕ} (hp : 0 < p) : 0 < expFactor p := by
  unfold expFactor
  positivity

theorem reward_power {p : ℕ} (hp : 0 < p) {x : ℝ} (hx : 0 < x) :
    reward x ^ p ≤ expFactor p * x := by
  have hpr : 0 < (p:ℝ) := by positivity
  rcases eq_or_lt_of_le (reward_nonneg x) with h|h
  · rw [← h, zero_pow hp.ne']
    exact (mul_pos (expFactor_pos hp) hx).le
  have hy : reward x = Real.log x + 1 := max_eq_left (by
    by_contra! hn
    simp [reward, max_eq_right hn.le] at h)
  have hdiv := Real.log_le_sub_one_of_pos (div_pos h hpr)
  rw [Real.log_div h.ne' hpr.ne'] at hdiv
  have ht := mul_le_mul_of_nonneg_left hdiv hpr.le
  rw [mul_sub _ (_ / _) _, mul_div_cancel₀ _ hpr.ne'] at ht
  calc
    _ = Real.exp ((p:ℝ)*Real.log (reward x)) := by
      rw [Real.exp_natCast_mul, Real.exp_log h]
    _ ≤ Real.exp ((1 + (p:ℝ)*(Real.log p - 1)) + Real.log x) := by
      apply Real.exp_le_exp.mpr
      linarith
    _ = expFactor p * x := by
      rw [Real.exp_add, Real.exp_add, Real.exp_natCast_mul, Real.exp_sub,
        Real.exp_log hpr, Real.exp_log hx]
      rfl

theorem diff_power {p : ℕ} (hp : 0 < p) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    |reward x - reward y|^p ≤ expFactor p * (x+y) := by
  rcases le_total (reward x) (reward y) with h|h
  · have hd : |reward x - reward y| ≤ reward y := by
      rw [abs_of_nonpos (sub_nonpos.mpr h)]
      linarith [reward_nonneg x]
    exact (pow_le_pow_left₀ (abs_nonneg _) hd _).trans ((reward_power hp hy).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hx.le) (expFactor_pos hp).le))
  · have hd : |reward x - reward y| ≤ reward x := by
      rw [abs_of_nonneg (sub_nonneg.mpr h)]
      linarith [reward_nonneg y]
    exact (pow_le_pow_left₀ (abs_nonneg _) hd _).trans ((reward_power hp hx).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hy.le) (expFactor_pos hp).le))

def thresholdRatio := (Real.sqrt (Real.sqrt 2))⁻¹

theorem ratio_pos : 0 < thresholdRatio := by unfold thresholdRatio; positivity

theorem ratio_four : thresholdRatio ^ 4 = (2:ℝ)⁻¹ := by
  rw [thresholdRatio, inv_pow, show 4 = 2*2 by norm_num, pow_mul, Real.sq_sqrt
    (by positivity), Real.sq_sqrt (by positivity)]

theorem ratio_lt : thresholdRatio < 1 := by
  by_contra! h
  have := one_le_pow₀ h (n := 4)
  rw [ratio_four] at this
  norm_num at this

/-- This equals 1 - 2^(-1-j/4). -/
def threshold (j : ℕ) := 1 - thresholdRatio^j/2

theorem threshold_zero : threshold 0 = 1/2 := by norm_num [threshold]

theorem threshold_lower (j : ℕ) : 1/2 ≤ threshold j := by
  unfold threshold
  linarith [pow_le_one₀ ratio_pos.le ratio_lt.le (n := j)]

theorem threshold_pos (j : ℕ) : 0 < threshold j :=
  lt_of_lt_of_le (by norm_num) (threshold_lower j)

theorem threshold_upper (j : ℕ) : threshold j < 1 :=
  sub_lt_self _ (half_pos (pow_pos ratio_pos j))

def gap (j : ℕ) := 2 * (threshold (j+1) - threshold j)

theorem gap_eq (j : ℕ) : gap j = (1-thresholdRatio) * thresholdRatio^j := by
  unfold gap threshold
  rw [pow_succ]
  ring

theorem gap_pos (j : ℕ) : 0 < gap j := by
  rw [gap_eq]
  exact mul_pos (sub_pos.mpr ratio_lt) (pow_pos ratio_pos _)

theorem threshold_step (j : ℕ) : threshold j < threshold (j+1) := by
  have := gap_pos j
  unfold gap at this
  linarith

def capped (b u : ℝ) := min 1 (u/b)

theorem capped_mem {b u : ℝ} (hb : 0 < b) (hu : 0 ≤ u) : capped b u ∈ Set.Icc (0:ℝ) 1 :=
  ⟨le_min zero_le_one (div_nonneg hu hb.le), min_le_left _ _⟩

theorem capped_below {b u : ℝ} (hb : 0 < b) (hu : u ≤ b) : capped b u = u / b :=
  min_eq_right ((div_le_one hb).mpr hu)

theorem capped_above {b u : ℝ} (hb : 0 < b) (hu : b ≤ u) : capped b u = 1 :=
  min_eq_left ((one_le_div hb).mpr hu)

theorem capped_lt_separation {b c u v A : ℝ} (hb : 1/2 ≤ b) (hc : c < 1) (hbc : b < c)
    (hu : 0 ≤ u) (huv : u ≤ v)
    (ha : (capped b u + capped b v) / 2 ≤ A)
    (hnew : A < capped c ((u+v)/2)) :
    u < b ∧ b < v ∧ 2*(c-b) < v-u ∧ 1/4 < (u+v)/2 := by
  have hb' : 0 < b := by linarith
  have hc' : 0 < c := by linarith
  have hu' : u < b := by
    by_contra! h
    rw [capped_above hb' h, capped_above hb' (h.trans huv)] at ha
    exact (not_lt.mpr (show 1 ≤ A by linarith)) (hnew.trans_le (min_le_left _ _))
  have hv' : b < v := by
    by_contra! h
    rw [capped_below hb' hu'.le, capped_below hb' h] at ha
    have hle := div_le_div_of_nonneg_left (show 0 ≤ (u+v)/2 by linarith) hb' hbc.le
    have hgt := hnew.trans_le (min_le_right _ _)
    rw [← add_div, div_right_comm] at ha
    exact (not_lt.mpr (hle.trans ha)) hgt
  rw [capped_below hb' hu'.le, capped_above hb' hv'.le] at ha
  have he : (u/b + 1)/2 * c < (u+v)/2 :=
    (lt_div_iff₀ hc').mp (ha.trans_lt (hnew.trans_le (min_le_right _ _)))
  have he' := mul_lt_mul_of_pos_left he hb'
  field_simp at he'
  have hd : 0 < (2*b-c)*(b-u) := mul_pos (by linarith) (by linarith)
  refine ⟨hu',hv',?_,by linarith⟩
  apply lt_of_mul_lt_mul_left _ hb'.le
  nlinarith

theorem separation {j : ℕ} {u v A : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (ha : (capped (threshold j) u + capped (threshold j) v) / 2 ≤ A)
    (hnew : A < capped (threshold (j+1)) ((u+v)/2)) :
    gap j < |u-v| ∧ 1/4 < (u+v)/2 := by
  rcases le_total u v with h|h
  · obtain ⟨_,_,h₁,h₂⟩ := capped_lt_separation (threshold_lower _)
      (threshold_upper _) (threshold_step j) hu h ha hnew
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
    exact ⟨h₁,h₂⟩
  · rw [add_comm (capped _ _) (capped _ _)] at ha
    rw [add_comm u v] at hnew
    obtain ⟨_,_,h₁,h₂⟩ := capped_lt_separation (threshold_lower _)
      (threshold_upper _) (threshold_step j) hv h ha hnew
    rw [abs_of_nonneg (sub_nonneg.mpr h), add_comm u v]
    exact ⟨h₁,h₂⟩

end GaussianTilts.Allocation
