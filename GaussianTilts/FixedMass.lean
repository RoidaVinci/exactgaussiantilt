module

public import GaussianTilts.FixedRadiusSpec
public import GaussianTilts.Lower

@[expose] public section

open MeasureTheory Real Filter Topology
open scoped ENNReal
noncomputable section
namespace GaussianTilts.Fixed

private theorem small_exp {a : ℝ} (ha : 0 < a) :
    Tendsto (fun L : ℝ => exp (-(a*L^2))) atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
    ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).const_mul_atTop ha))

theorem err_limit : Tendsto err atTop (𝓝 0) := by
  have h := (small_exp (by norm_num : (0:ℝ) < 8)).const_mul 2
  rw [mul_zero] at h
  exact h.congr (fun L => by unfold err; congr 2; ring)

theorem expense_limit : Tendsto (fun L => rate L * err L) atTop (𝓝 0) := by
  have ht := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul 2
  rw [mul_zero] at ht
  refine squeeze_zero' ?_ ?_ ht
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with L hL
    unfold rate err
    positivity
  filter_upwards [eventually_ge_atTop (1:ℝ)] with L hL
  rw [rate,err,pow_one,show L * exp (L^2/8) * (2 * exp (-(4*L)^2/2)) =
      2*(L * exp (L^2/8 + -(4*L)^2/2)) by rw [exp_add];ring]
  gcongr
  nlinarith

private theorem double_cap_small (x : ℝ) :
    Tendsto (fun L => exp (-(L*(3*L))) * capZ (2*L) (critical x L)) atTop (𝓝 0) := by
  have ht := (small_exp (by norm_num : (0:ℝ) < 3)).add
    (small_exp (by norm_num : (0:ℝ) < 1))
  rw [zero_add] at ht
  refine squeeze_zero' ?_ ?_ ht
  · exact Eventually.of_forall fun L => mul_nonneg (exp_pos _).le (capZ_pos _ _).le
  filter_upwards [eventually_gt_atTop (0:ℝ),
    (critical_atTop x).eventually (eventually_gt_atTop 0)] with L hL hh
  have hp (z : ℝ) : Phi z ≤ 1 := by linarith [tail_pos z,tail_eq z]
  rw [capZ,capMass,mul_add,← mul_assoc (exp _) (exp _),← exp_add]
  apply add_le_add
  · simpa only [show L*(3*L) = 3*L^2 by ring] using
      mul_le_of_le_one_right (exp_pos (-(L*(3*L)))).le (hp (critical x L))
  · refine (mul_le_of_le_one_right (exp_pos _).le (hp _)).trans (exp_le_exp.mpr ?_)
    nlinarith

theorem mass_limit {x : ℝ} (hx : 0 < x) :
    Tendsto (fun L => mass L (critical x L)) atTop (𝓝 (1+x)) := by
  have h₁ : Tendsto (fun L => err L * exp (L*(3*L))) atTop (𝓝 0) := by
    have ht := (small_exp (by norm_num : (0:ℝ) < 5)).const_mul 2
    rw [mul_zero] at ht
    refine ht.congr fun L => ?_
    rw [err, mul_assoc,← exp_add]
    congr 2
    ring
  simpa only [mass,sub_zero] using ((capZ_critical hx).sub h₁).sub (double_cap_small x)

end GaussianTilts.Fixed
