module

public import GaussianTilts.ProxTilted

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Paper.Prox

open Pilot
open scoped MeasureTheory

open Interpolation Transport

variable {d : ℕ} {G : ℝ} {V f v : E d → ℝ}

theorem clip_weighted_limit (h : IsInput 1 f) (hv : BM v) :
    Tendsto (fun n => ∫ x, exp (clipTest h n x) * v x ∂gaussian d) atTop
      (𝓝 (∫ x, exp (f x) * v x ∂gaussian d)) := by
  obtain ⟨C,hC⟩ := hv.bound
  have hh : Integrable (fun x => 1 + exp (f x)) (gaussian d) :=
    (integrable_const 1).add h.integrable_exp
  refine tendsto_integral_of_dominated_convergence (fun x => (1 + exp (f x)) * C)
    (fun n => ((clipTest h n).measurable.exp.mul hv.meas).aestronglyMeasurable)
    (hh.mul_const _) (fun n => Eventually.of_forall fun x => ?_)
    (Eventually.of_forall fun x => ?_)
  · rw [Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul (by simpa using clip_exp_le h 1 n x) (hC x) (abs_nonneg _) (by positivity)
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [Interpolation.clip_eventually h x] with n hn
    rw [hn]

theorem clip_tilt_limit (h : IsInput 1 f) (hv : BM v) :
    Tendsto (fun n => ∫ x, v x ∂tilt (clipTest h n).f) atTop
      (𝓝 (∫ x, v x ∂tilt f)) := by
  have hz : Tendsto (fun n => Z (clipTest h n).f) atTop (𝓝 (Z f)) := by
    have he := clip_Z h 1
    simp only [one_mul] at he
    exact he
  have hp : 0 < Z f := integral_exp_pos h.integrable_exp
  simp_rw [tilt_eq]
  exact (clip_weighted_limit h hv).div hz hp.ne'

theorem tilt_pi (h : IsInput 1 f) (T : Test d) :
    Var[T.f; tilt f] ≤ 4 * ∫ x, energy T.f x ∂tilt f := by
  have : IsProbabilityMeasure (tilt f) := h.probability
  have hp (n : ℕ) : IsProbabilityMeasure (tilt (clipTest h n).f) :=
    (show IsInput 1 (clipTest h n).f from (clipTest h n).lip).probability
  have hv := test_bm T
  rw [hv.variance]
  refine le_of_tendsto_of_tendsto'
    ((clip_tilt_limit h hv.sq).sub ((clip_tilt_limit h hv).pow 2))
    ((clip_tilt_limit h (energy_bm T)).const_mul 4) fun n => ?_
  rw [← hv.variance]
  exact bounded_tilt_pi T _ Real.toNNReal_one

theorem shift_fd (G : ℝ) (y x : E d) :
    HasFDerivAt (shift G y) (G⁻¹ • ContinuousLinearMap.id ℝ _) x :=
  ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul G⁻¹).const_add y

theorem pull_energy (G : ℝ) (y x : E d) (hv : ContDiff ℝ 1 v) :
    energy (v ∘ shift G y) x = (G^2)⁻¹ * energy v (shift G y x) := by
  have he : fderiv ℝ (v ∘ shift G y) x = G⁻¹ • fderiv ℝ v (shift G y x) := by
    rw [(((hv.differentiable one_ne_zero) _).hasFDerivAt.comp x (shift_fd G y x)).fderiv]
    ext z
    simp
  rw [energy,he,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,inv_pow,energy]

theorem energy_test (hb : testBound v) : BM (energy v) := by
  obtain ⟨C,hC⟩ := hb
  refine ⟨(measurable_fderiv ℝ v).norm.pow_const _,C^2,fun x => ?_⟩
  rw [energy,abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (hC x).2 _

theorem test_of_smooth (hv : ContDiff ℝ 1 v) (hb : testBound v) : ∃ T : Test d, T.f = v := by
  obtain ⟨C,hC⟩ := hb
  have hc := (abs_nonneg _).trans (hC 0).1
  refine ⟨⟨v,C.toNNReal,C,?_,fun x => (hC x).1⟩,rfl⟩
  apply lipschitzWith_of_nnNorm_fderiv_le (hv.differentiable one_ne_zero)
  intro x
  exact NNReal.coe_le_coe.mp (by simpa [Real.coe_toNNReal C hc] using (hC x).2)

theorem shift_bounded (hG : 0 < G) (y : E d)
    (hv : ContDiff ℝ 1 v) (hb : testBound v) : testBound (v ∘ shift G y) := by
  obtain ⟨C,hC⟩ := hb
  have hc := (abs_nonneg _).trans (hC 0).1
  refine ⟨max C (G⁻¹*C),fun x => ⟨(hC _).1.trans (le_max_left _ _),?_⟩⟩
  refine le_trans ((sq_le_sq₀ (norm_nonneg _) (show 0 ≤ G⁻¹*C by positivity)).mp ?_)
    (le_max_right _ _)
  rw [mul_pow,inv_pow]
  exact (pull_energy G y x hv).trans_le (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (hC _).2 _) (by positivity))

theorem conditional_pi (hG : 0 < G) (h : Lip G V)
    (hv : ContDiff ℝ 1 v) (hb : testBound v) (y : E d) :
    cond G V (fun x => v x ^ 2) y - (cond G V v y)^2 ≤
      4/G^2 * cond G V (energy v) y := by
  have hm := tilt_prob hG h y
  have hs : ContDiff ℝ 1 (v ∘ shift G y) := hv.comp (by unfold shift;fun_prop)
  obtain ⟨T,he⟩ := test_of_smooth hs (shift_bounded hG y hv hb)
  have hπ := tilt_pi (unit hG h y) T
  rw [(test_bm T).variance, he] at hπ
  simp_rw [pull_energy G y _ hv, integral_const_mul] at hπ
  rw [div_eq_mul_inv,mul_assoc]
  exact hπ

end GaussianTilts.Paper.Prox
