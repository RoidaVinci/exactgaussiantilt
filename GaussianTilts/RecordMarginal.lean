module

public import GaussianTilts.RecordLoad

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section

namespace GaussianTilts.Allocation

/-! Exact pushforwards for an arbitrary reference space. In particular
the first endpoint remains correctly tilted when one inserts a separate
normalizer record. -/

variable {Z W F R : Type*} [MeasurableSpace Z] [MeasurableSpace W]
  [MeasurableSpace F] [MeasurableSpace R]
  {P : Measure Z} {Q : Measure W} {e : Z → W} {u : Z → ℝ} {v : W → ℝ}

theorem exp_integral_map (he : MeasurePreserving e P Q) (hv : Measurable v) :
    (∫ z, Real.exp (v (e z)) ∂P) = ∫ w, Real.exp (v w) ∂Q := by
  rw [← he.map_eq, integral_map he.measurable.aemeasurable hv.exp.aestronglyMeasurable]

theorem tilted_map (he : MeasurePreserving e P Q) (hv : Measurable v) :
    (P.tilted (v ∘ e)).map e = Q.tilted v := by
  let a := ∫ w, Real.exp (v w) ∂Q
  let b := fun w => ENNReal.ofReal (Real.exp (v w) / a)
  have hb : Measurable b := (hv.exp.div_const _).ennreal_ofReal
  simp only [Measure.tilted, Function.comp_apply, exp_integral_map he hv]
  change (P.withDensity (b ∘ e)).map e = Q.withDensity b
  apply Measure.ext_of_lintegral
  intro l hl
  rw [lintegral_map hl he.measurable,
    lintegral_withDensity_eq_lintegral_mul _ (hb.comp he.measurable)
      (show Measurable (fun z => l (e z)) from hl.comp he.measurable),
    lintegral_withDensity_eq_lintegral_mul _ hb hl]
  exact he.lintegral_comp (hb.mul hl)

theorem tilted_prod [SFinite P] [SFinite Q] (hu : Measurable u) (hv : Measurable v) :
    (P.prod Q).tilted (fun z => u z.1 + v z.2) = (P.tilted u).prod (Q.tilted v) := by
  simp only [Measure.tilted, Real.exp_add, integral_prod_mul (fun z => Real.exp (u z))
    (fun w => Real.exp (v w))]
  rw [prod_withDensity (hu.exp.div_const _).ennreal_ofReal (hv.exp.div_const _).ennreal_ofReal]
  congr 1
  funext z
  rw [mul_div_mul_comm, ENNReal.ofReal_mul
    (div_nonneg (Real.exp_pos _).le (integral_nonneg fun _ => (Real.exp_pos _).le))]

namespace Operations

variable {M : Operations (Z × W) F R}
  [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

theorem normalizer_product (M : Operations (Z × W) F R)
    (h : ∀ z, M.T z = Real.exp (u z.1 + v z.2)) :
    M.normalizer (P.prod Q) =
      (∫ z, Real.exp (u z) ∂P) * ∫ w, Real.exp (v w) ∂Q := by
  simp only [normalizer,h,Real.exp_add]
  exact integral_prod_mul (fun z => Real.exp (u z)) (fun w => Real.exp (v w))

theorem first_factor (M : Operations (Z × W) F R) (hu : Measurable u) (hv : Measurable v)
    (hi : Integrable (fun w => Real.exp (v w)) Q)
    (h : ∀ z, M.T z = Real.exp (u z.1 + v z.2)) :
    (M.targetLaw (P.prod Q)).map Prod.fst = P.tilted u := by
  have := isProbabilityMeasure_tilted hi
  rw [M.targetLaw_eq_tilted]
  simp only [h, Real.log_exp]
  rw [tilted_prod hu hv,Measure.map_fst_prod,measure_univ,one_smul]

end Operations
end GaussianTilts.Allocation
