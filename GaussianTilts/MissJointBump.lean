module

public import GaussianTilts.MissStrip

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Set Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Miss.Joint

open Paper

/-! A smooth additive alternative to the maximum of the hidden signals.
The logarithm of one plus the sum of the nonnegative increments
cosh(t)-1 is a contraction in the Euclidean metric. -/

def bump (t : ℝ) := (Real.exp t + Real.exp (-t))/2 - 1

def speed (t : ℝ) := (Real.exp t - Real.exp (-t))/2

theorem bump_zero : bump 0 = 0 := by norm_num [bump]

theorem bump_nonneg (t : ℝ) : 0 ≤ bump t := by
  unfold bump
  linarith [Real.add_one_le_exp t,Real.add_one_le_exp (-t)]

theorem speed_sq (t : ℝ) : speed t ^ 2 = bump t ^ 2 + 2*bump t := by
  have h : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]
  unfold speed bump
  nlinarith

theorem bump_deriv (t : ℝ) : HasDerivAt bump (speed t) t := by
  have h := (((Real.hasDerivAt_exp t).add ((hasDerivAt_id' t).neg.exp)).div_const 2).sub_const 1
  refine h.congr_deriv ?_
  simp only [speed,Pi.neg_apply]
  ring

@[fun_prop] theorem bump_continuous : Continuous bump :=
  continuous_iff_continuousAt.mpr fun t => (bump_deriv t).continuousAt

theorem bump_upper {t : ℝ} (ht : 0 ≤ t) : bump t ≤ (Real.exp t - 1)/2 := by
  unfold bump
  linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)]

theorem bump_lower (t : ℝ) : (Real.exp t - 1)/4 - 1/16 ≤ bump t := by
  have h : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]
  unfold bump
  apply le_of_mul_le_mul_left _ (Real.exp_pos t)
  nlinarith [sq_nonneg (8*Real.exp t - 11)]

theorem bump_one : 1/2 ≤ bump 1 := by
  have ht : (8:ℝ)/3 ≤ Real.exp 1 := by
    have h : 1/32+1 ≤ Real.exp (1/32) := Real.add_one_le_exp _
    have hh := pow_le_pow_left₀ (by norm_num) h 32
    rw [← Real.exp_natCast_mul,show ((32:ℕ):ℝ) * (1/32) = 1 by norm_num] at hh
    exact le_trans (by norm_num) hh
  have he : 1/3 ≤ Real.exp (-1) := by
    rw [Real.exp_neg,← one_div]
    exact one_div_le_one_div_of_le (Real.exp_pos 1) exp_one_le_three
  unfold bump
  linarith

variable {ι : Type*} [Fintype ι]

def denom (a : ι → ℝ) := 1 + ∑ i, bump (a i)

theorem denom_pos (a : ι → ℝ) : 0 < denom a :=
  add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun _ _ => bump_nonneg _)

theorem speed_bound (a : ι → ℝ) :
    (∑ i, speed (a i)^2) ≤ (denom a)^2 := by
  have h : (∑ i, bump (a i)^2) ≤ (∑ i, bump (a i))^2 := by
    rw [sq (∑ i, _),Finset.sum_mul]
    exact Finset.sum_le_sum fun i hi => by
      rw [sq]
      exact mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (fun _ _ => bump_nonneg _) hi) (bump_nonneg _)
  simp_rw [speed_sq]
  rw [Finset.sum_add_distrib,← Finset.mul_sum,denom]
  linarith

def along (a b : ι → ℝ) (t : ℝ) (i : ι) := a i + t*(b i-a i)
def slope (a b : ι → ℝ) (t : ℝ) :=
  (∑ i, speed (along a b t i) * (b i-a i)) / denom (along a b t)

theorem along_deriv (a b : ι → ℝ) (t : ℝ) :
    HasDerivAt (fun s => Real.log (denom (along a b s))) (slope a b t) t := by
  have hi (i : ι) : HasDerivAt (fun s => along a b s i) (b i-a i) t := by
    simpa only [one_mul,along] using (((hasDerivAt_id' t).mul_const (b i-a i)).const_add (a i))
  have hh := HasDerivAt.fun_sum (u := Finset.univ)
    (A := fun i s => bump (along a b s i))
    (A' := fun i => speed (along a b t i)*(b i-a i))
    (fun i _ => (bump_deriv _).comp t (hi i))
  exact (hh.const_add 1).log (denom_pos _).ne'

theorem slope_bound (a b : ι → ℝ) (t : ℝ) {C : ℝ} (hc : 0 ≤ C)
    (hs : (∑ i, (b i-a i)^2) ≤ C^2) : |slope a b t| ≤ C := by
  have hd := denom_pos (along a b t)
  rw [slope,abs_div,abs_of_pos hd,div_le_iff₀ hd]
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow,mul_comm (C^2)]
  exact (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans
    (mul_le_mul (speed_bound _) hs (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _))

theorem log_lip (a b : ι → ℝ) {C : ℝ} (hc : 0 ≤ C)
    (hs : (∑ i, (b i-a i)^2) ≤ C^2) :
    |Real.log (denom b) - Real.log (denom a)| ≤ C := by
  obtain ⟨t,_,he⟩ := exists_hasDerivAt_eq_slope
    (fun s => Real.log (denom (along a b s))) (slope a b) zero_lt_one
    (fun t _ => (along_deriv a b t).continuousAt.continuousWithinAt)
    (fun t _ => along_deriv a b t)
  have h := slope_bound a b t hc hs
  have h₁ : along a b 1 = b := by ext i; simp [along]
  have h₀ : along a b 0 = a := by ext i; simp [along]
  rw [he,h₁,h₀,sub_zero,div_one] at h
  exact h

end GaussianTilts.Miss.Joint
