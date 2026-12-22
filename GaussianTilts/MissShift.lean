module

public import GaussianTilts.MissRounding

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Set Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Miss

/-! A bound on the response of a bounded measurable function to a normal shift. -/

def likelihood (t z : ℝ) := Real.exp (t*z-t^2/2)
def rootLike (t z : ℝ) := Real.exp ((t/2)*z-t^2/4)

theorem rootLike_sq (t z : ℝ) : rootLike t z ^ 2 = likelihood t z := by
  rw [rootLike,sq,← Real.exp_add,likelihood]
  congr 1
  ring

theorem like_pos (t z : ℝ) : 0 < likelihood t z := Real.exp_pos _

theorem exp_linear (a c : ℝ) :
    Integrable (fun z => Real.exp (a*z-c)) seedLaw ∧
    (∫ z, Real.exp (a*z-c) ∂seedLaw) = Real.exp (a^2/2-c) := by
  have hi := (integrable_exp_mul_gaussianReal (μ := 0) (v := 1) a).div_const (Real.exp c)
  simp_rw [Real.exp_sub]
  refine ⟨hi,?_⟩
  rw [integral_div]
  have hm : (∫ z, Real.exp (a*z) ∂seedLaw) = Real.exp (a^2/2) := by
    have h := congrFun (mgf_fun_id_gaussianReal (μ := 0) (v := 1)) a
    simpa only [mgf,zero_mul,zero_add,NNReal.coe_one,one_mul] using h
  rw [hm]

theorem like_int (t : ℝ) : Integrable (likelihood t) seedLaw :=
  (exp_linear t (t^2/2)).1

theorem rootLike_int (t : ℝ) : Integrable (rootLike t) seedLaw :=
  (exp_linear (t/2) (t^2/4)).1

theorem like_mean (t : ℝ) : (∫ z, likelihood t z ∂seedLaw) = 1 := by
  unfold likelihood
  rw [(exp_linear _ _).2,sub_self,Real.exp_zero]

theorem rootLike_mean (t : ℝ) :
    (∫ z, rootLike t z ∂seedLaw) = Real.exp (-(t^2/8)) := by
  unfold rootLike
  rw [(exp_linear _ _).2]
  congr 1
  ring

theorem shift_mean (t : ℝ) {e : ℝ → ℝ} (he : Measurable e) :
    (∫ z, e (t+z) ∂seedLaw) = ∫ z, likelihood t z * e z ∂seedLaw := by
  rw [← integral_map (measurable_const_add t).aemeasurable he.aestronglyMeasurable,
    seedLaw,gaussianReal_map_const_add,zero_add,
    integral_gaussianReal_eq_integral_smul (by norm_num : (1:ℝ≥0) ≠ 0),
    integral_gaussianReal_eq_integral_smul (μ := 0) (by norm_num : (1:ℝ≥0) ≠ 0)]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [smul_eq_mul,← mul_assoc]
  congr 1
  have h := normal_shift_identity t 0 z
  rw [sub_zero,mul_zero,sub_zero] at h
  rw [likelihood,Real.exp_sub,← mul_div_assoc,h]
  field_simp

def shiftBound (t z : ℝ) :=
  4*((likelihood t z + 1) - 2 * rootLike t z) + (t^2/2)*(likelihood t z + 1)

theorem shiftBound_int (t : ℝ) : Integrable (shiftBound t) seedLaw := by
  have h := (like_int t).add (integrable_const (1:ℝ))
  exact ((h.sub ((rootLike_int t).const_mul 2)).const_mul 4).add (h.const_mul _)

theorem shiftBound_mean (t : ℝ) : (∫ z, shiftBound t z ∂seedLaw) ≤ 2*t^2 := by
  have hi : Integrable (fun z => likelihood t z + 1) seedLaw :=
    (like_int t).add (integrable_const _)
  have hj : Integrable (fun z => likelihood t z + 1 - 2 * rootLike t z) seedLaw :=
    hi.sub ((rootLike_int t).const_mul 2)
  unfold shiftBound
  rw [integral_add (hj.const_mul _) (hi.const_mul _),integral_const_mul,integral_const_mul,
    integral_sub hi ((rootLike_int t).const_mul _),integral_const_mul,
    integral_add (like_int t) (integrable_const _),like_mean,integral_const,probReal_univ,
    one_smul,rootLike_mean]
  linarith [Real.add_one_le_exp (-(t^2/8))]

theorem shiftBound_point (t z : ℝ) {e : ℝ} (he : |e| ≤ 1/2) :
    4* |t| * |likelihood t z * e - e| ≤ shiftBound t z := by
  let r := rootLike t z
  have hr : likelihood t z = r^2 := (rootLike_sq _ _).symm
  rw [show likelihood t z * e - e = (r-1)*(r+1)*e by rw [hr]; ring,abs_mul,abs_mul]
  have hk : 4* |t| * (|r-1| * |r+1| * |e|) ≤ 2* |t| * |r-1| * |r+1| := by
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he
      (by positivity : 0 ≤ |r-1| * |r+1|)) (by positivity : 0 ≤ 4 * |t|)).trans_eq (by ring)
  refine hk.trans ?_
  rw [shiftBound,hr]
  change _ ≤ 4 * (r^2 + 1 - 2*r) + (t^2/2)*(r^2+1)
  have h := sq_nonneg (2* |r-1| - (|t|/2)* |r+1|)
  rw [sub_sq,mul_pow,mul_pow,div_pow,sq_abs,sq_abs,sq_abs] at h
  nlinarith [sq_nonneg (t*(r-1))]

theorem shift_error (t : ℝ) {e : ℝ → ℝ} (he : Measurable e) (hb : ∀ x, |e x| ≤ 1/2) :
    |(∫ z, e (t+z) ∂seedLaw) - ∫ z, e z ∂seedLaw| ≤ |t|/2 := by
  by_cases ht : t = 0
  · simp [ht]
  have hi : Integrable e seedLaw :=
    (integrable_const (1/2:ℝ)).mono' he.aestronglyMeasurable
      (Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hb x)
  have hj : Integrable (fun z => likelihood t z * e z) seedLaw := by
    refine ((like_int t).mul_const (1/2)).mono' ?_ (Eventually.of_forall fun x => ?_)
    · exact (show Measurable (fun z => likelihood t z * e z) by unfold likelihood; fun_prop)
        |>.aestronglyMeasurable
    · rw [Real.norm_eq_abs,abs_mul,abs_of_pos (like_pos _ _)]
      exact mul_le_mul_of_nonneg_left (hb x) (like_pos _ _).le
  rw [shift_mean t he,← integral_sub hj hi]
  apply le_of_mul_le_mul_left _ (show 0 < 4 * |t| by positivity)
  refine (mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs) (by positivity)).trans ?_
  rw [← integral_const_mul]
  refine (integral_mono ((hj.sub hi).abs.const_mul _) (shiftBound_int _)
    (fun z => shiftBound_point t z (hb z))).trans ?_
  refine (shiftBound_mean t).trans ?_
  nlinarith [sq_abs t]

end GaussianTilts.Miss
