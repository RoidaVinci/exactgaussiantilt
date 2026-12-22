module

public import GaussianTilts.TransportTrace
public import GaussianTilts.TransportQuantiles

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section

namespace GaussianTilts.Transport

/-! One-dimensional change of variables without differentiating a quantile.
For an increasing bijection S and the map z=(1-t)x+t Sx, reciprocal endpoint
densities integrate over a source interval to its length and its image's
length. Their convex combination therefore pushes exactly to Lebesgue
measure under z. Convexity of exp bounds the required displacement weight
by this combination times the Gaussian density at z. -/

def logPdf (x : ℝ) := -Real.log (Real.sqrt (2*π)) - x^2/2

theorem measurable_logPdf : Measurable logPdf := by unfold logPdf; fun_prop

theorem seed_as_weight : seedLaw = reweight volume logPdf := by
  rw [seedLaw, gaussianReal_of_var_ne_zero _ one_ne_zero, reweight]
  congr 1
  funext x
  rw [Function.comp_apply, density, logPdf, Real.exp_sub, Real.exp_neg, Real.exp_log (by positivity)]
  simp only [gaussianPDF, gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, div_eq_mul_inv,
    neg_mul, Real.exp_neg]

theorem second_as_weight {v : ℝ → ℝ} (hv : Measurable v) :
    reweight seedLaw v = reweight volume (fun y => logPdf y + v y) := by
  rw [seed_as_weight, reweight, reweight, ← withDensity_mul _
    (density_measurable.comp measurable_logPdf) (density_measurable.comp hv)]
  congr 1
  funext x
  exact (density_add _ _).symm

variable {q v T : ℝ → ℝ} {t : ℝ}

theorem inv_area (hq : Measurable q) (hT : StrictMono T)
    (hmap : seedLaw.map T = reweight volume q) (a b : ℝ) :
    (∫⁻ x in Ioc a b, density (-q (T x)) ∂seedLaw) = volume (Ioc (T a) (T b)) := by
  have hu : T ⁻¹' Ioc (T a) (T b) = Ioc a b := by
    ext z
    exact and_congr hT.lt_iff_lt hT.le_iff_le
  have hinv : (reweight volume q).withDensity (fun y => density (-q y)) = volume := by
    simp_rw [density_neg]
    exact withDensity_inv_same (density_measurable.comp hq)
      (Eventually.of_forall fun x => (density_pos (q x)).ne')
      (Eventually.of_forall fun x => density_finite (q x))
  calc
    _ = ∫⁻ y in Ioc (T a) (T b), density (-q y) ∂seedLaw.map T := by
      have hme : Measurable (fun y => density (-q y)) := density_measurable.comp hq.neg
      rw [setLIntegral_map measurableSet_Ioc hme hT.monotone.measurable, hu]
    _ = _ := by rw [hmap, ← withDensity_apply _ measurableSet_Ioc, hinv]

def step (T : ℝ → ℝ) (t x : ℝ) := interpolate x (T x) t

theorem step_apply (T : ℝ → ℝ) (t x : ℝ) :
    step T t x = (1-t)*x + t*T x := rfl

theorem step_strict (hT : StrictMono T) (ht : t ∈ timeInterval) :
    StrictMono (step T t) := by
  intro x y hxy
  rw [step_apply, step_apply]
  exact add_lt_add (mul_lt_mul_of_pos_left hxy (sub_pos.mpr ht.2))
    (mul_lt_mul_of_pos_left (hT hxy) ht.1)

theorem step_surj (hT : StrictMono T) (hs : Function.Surjective T) (ht : t ∈ timeInterval) :
    Function.Surjective (step T t) := by
  have hcont : Continuous (step T t) := by
    have := hT.monotone.continuous_of_surjective hs
    unfold step interpolate
    fun_prop
  intro y
  obtain ⟨z,rfl⟩ := hs y
  apply intermediate_value_univ (min (T z) z) (max (T z) z) hcont
  have ht₀ := ht.1.le
  have ht₁ := (sub_pos.mpr ht.2).le
  constructor
  · rw [step_apply]
    linarith [mul_le_mul_of_nonneg_left (min_le_left (T z) z) ht₁,
      mul_le_mul_of_nonneg_left (hT.monotone (min_le_right (T z) z)) ht₀]
  · rw [step_apply]
    linarith [mul_le_mul_of_nonneg_left (le_max_left (T z) z) ht₁,
      mul_le_mul_of_nonneg_left (hT.monotone (le_max_right (T z) z)) ht₀]

def metricWeight (T v : ℝ → ℝ) (t x : ℝ) :=
  ENNReal.ofReal (1-t) * density (-logPdf x) +
  ENNReal.ofReal t * density (-(logPdf (T x) + v (T x)))

theorem metricWeight_measurable (hT : Measurable T) (hv : Measurable v) :
    Measurable (metricWeight T v t) := by
  have := density_measurable
  have := measurable_logPdf
  unfold metricWeight
  fun_prop

theorem metricWeight_push (hT : StrictMono T) (hs : Function.Surjective T)
    (hv : Measurable v) (hmap : seedLaw.map T = reweight seedLaw v)
    (ht : t ∈ timeInterval) :
    (seedLaw.withDensity (metricWeight T v t)).map (step T t) = volume := by
  symm
  refine Measure.ext_of_Ioc _ _ (fun a b hab => ?_)
  obtain ⟨x,rfl⟩ := step_surj hT hs ht a
  obtain ⟨y,rfl⟩ := step_surj hT hs ht b
  have hz := step_strict hT ht
  have hxy := hz.lt_iff_lt.mp hab
  have hp : step T t ⁻¹' Ioc (step T t x) (step T t y) = Ioc x y := by
    ext z
    exact and_congr hz.lt_iff_lt hz.le_iff_le
  have hi₁ : (∫⁻ z in Ioc x y, density (-logPdf z) ∂seedLaw) = volume (Ioc x y) :=
    inv_area (T := id) measurable_logPdf strictMono_id
      (by rw [Measure.map_id, seed_as_weight]) _ _
  have hi₂ := inv_area (measurable_logPdf.add hv) hT (hmap.trans (second_as_weight hv)) x y
  rw [Measure.map_apply hz.monotone.measurable measurableSet_Ioc, hp,
    withDensity_apply _ measurableSet_Ioc]
  unfold metricWeight
  have hme : Measurable (fun a => ENNReal.ofReal (1-t) * density (-logPdf a)) :=
    measurable_const.mul (density_measurable.comp measurable_logPdf.neg)
  simp only [Pi.add_apply] at hi₂
  rw [lintegral_add_left hme,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hi₁, hi₂,
    Real.volume_Ioc, Real.volume_Ioc, Real.volume_Ioc, ← ENNReal.ofReal_mul (sub_nonneg.mpr ht.2.le),
    ← ENNReal.ofReal_mul ht.1.le, ← ENNReal.ofReal_add
      (mul_nonneg (sub_nonneg.mpr ht.2.le) (sub_nonneg.mpr hxy.le))
      (mul_nonneg ht.1.le (sub_nonneg.mpr (hT hxy).le)), step_apply, step_apply]
  congr 1
  ring

theorem scalar_correction_bound (T v : ℝ → ℝ) (ht : t ∈ timeInterval) (x : ℝ) :
    correction t (v (T x)) x (T x) ≤ density (logPdf (step T t x)) * metricWeight T v t x := by
  have ht₀ := ht.1.le
  have ht₁ := (sub_pos.mpr ht.2).le
  have hc := convexOn_exp.2 (mem_univ (-logPdf x))
    (mem_univ (-(logPdf (T x) + v (T x)))) ht₁ ht₀ (by ring)
  simp only [smul_eq_mul] at hc
  have he : -t*v (T x) + s t*‖T x-x‖^2/2 = logPdf (step T t x) +
      ((1-t)*(-logPdf x) + t*(-(logPdf (T x)+v (T x)))) := by
    rw [Real.norm_eq_abs, sq_abs, step_apply]
    unfold logPdf s
    ring
  rw [correction, he, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
  refine mul_le_mul_right ?_ _
  refine (ENNReal.ofReal_mono hc).trans_eq ?_
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul ht₁,
    ENNReal.ofReal_mul ht₀]
  rfl

theorem scalar_displacement (h : Normalized seedLaw v) :
    Displacement seedLaw v (quantileMap v) := by
  let S := quantileMap v
  have hm := quantileMap_strict h
  intro t ht F hF
  have hz := (step_strict hm ht).monotone.measurable
  let A := step S t
  let H := metricWeight S v t
  let G := fun z => density (logPdf z) * F z
  have hG : Measurable G := (density_measurable.comp measurable_logPdf).mul hF
  have hH : Measurable H := metricWeight_measurable hm.monotone.measurable h.measurable
  have he : (seedLaw.withDensity H).map A = volume :=
    metricWeight_push hm (quantileMap_surj h) h.measurable (quantileMap_push h) ht
  calc
    _ ≤ ∫⁻ x, H x * G (A x) ∂seedLaw := by
      apply lintegral_mono
      intro x
      refine (mul_le_mul_right (scalar_correction_bound S v ht x) (F (A x))).trans_eq ?_
      change F (A x) * (density (logPdf (A x)) * H x) =
        H x * (density (logPdf (A x)) * F (A x))
      ac_rfl
    _ = ∫⁻ z, G z ∂(seedLaw.withDensity H).map A := by
      have hmA : Measurable (fun x => G (A x)) := hG.comp hz
      rw [lintegral_map hG hz, lintegral_withDensity_eq_lintegral_mul _ hH hmA]
      rfl
    _ = _ := by
      rw [he, seed_as_weight, reweight, lintegral_withDensity_eq_lintegral_mul _
        (density_measurable.comp measurable_logPdf) hF]
      rfl

end GaussianTilts.Transport
