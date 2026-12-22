module

public import GaussianTilts.RecordCost

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section

namespace GaussianTilts.Allocation

/-! A score moment of any order ≥ 2 and the conditional cost estimate at
order 2r give a bound on the weighted cost. The forward tape is integrated
out before applying Hölder, leaving the work on that tape at order r. -/

variable {Z F R : Type*} [MeasurableSpace Z] [MeasurableSpace F] [MeasurableSpace R]
  {M : Operations Z F R} {P : Measure Z} {μ : Measure F} {ν : Measure R}
  {r p B D : ℝ} [IsProbabilityMeasure P] [IsProbabilityMeasure μ]

namespace Operations

theorem weighted_joint (M : Operations Z F R) (P : Measure Z) (μ : Measure F)
    [SFinite μ] (hr : 0 < r) :
    M.weightedForward P μ r =
      (∫⁻ t, ENNReal.ofReal (M.S t.1 t.2) * M.forwardCost μ r t.1 ^ r ∂P.prod μ) ^ (1/r) := by
  have hm : Measurable (fun t : Z × F =>
      ENNReal.ofReal (M.S t.1 t.2) * M.forwardCost μ r t.1 ^ r) :=
    M.measurableS.ennreal_ofReal.mul
      (((M.forwardCost_measurable μ hr).comp measurable_fst).pow_const r)
  rw [lintegral_prod _ hm.aemeasurable,weightedForward,load]
  congr 1
  refine lintegral_congr fun z => ?_
  dsimp only
  rw [lintegral_mul_const _ (M.measurableScoreAt z).ennreal_ofReal,
    forwardCost,queryCost_pow _ _ hr]
  rfl

theorem score_two_bound (hp : 2 ≤ p)
    (hint : Integrable (fun t : Z × F => M.S t.1 t.2 ^ p) (P.prod μ))
    (hm : (∫ t, M.S t.1 t.2 ^ p ∂P.prod μ) ≤ B) (hB : 0 ≤ B) (hr : 1 ≤ r) :
    eLpNorm (fun t : Z × F => ENNReal.ofReal (M.S t.1 t.2)) 2 (P.prod μ) ^ (1/r) ≤
      ENNReal.ofReal (1+B) := by
  have h₁ : (∫⁻ t, ENNReal.ofReal (M.S t.1 t.2) ^ (2:ℝ) ∂P.prod μ) ≤
      ENNReal.ofReal (1+B) := by
    refine le_trans (b := ENNReal.ofReal (∫ t, 1 + M.S t.1 t.2 ^ p ∂P.prod μ)) ?_ ?_
    · have h₀ : ∀ t : Z × F, 0 ≤ M.S t.1 t.2 ^ p :=
        fun t => Real.rpow_nonneg (M.sPos _ _).le _
      rw [ofReal_integral_eq_lintegral_ofReal (f := fun t => 1 + M.S t.1 t.2 ^ p) ((integrable_const _).add hint)
        (Eventually.of_forall fun t => add_nonneg zero_le_one (h₀ t))]
      refine lintegral_mono fun t => ?_
      rw [ENNReal.ofReal_rpow_of_nonneg (M.sPos _ _).le (by norm_num)]
      apply ENNReal.ofReal_mono
      rcases le_total (M.S t.1 t.2) 1 with h|h
      · exact (Real.rpow_le_one (M.sPos _ _).le h (by norm_num)).trans
          (le_add_of_nonneg_right (h₀ t))
      · exact (Real.rpow_le_rpow_of_exponent_le h hp).trans (le_add_of_nonneg_left zero_le_one)
    · rw [integral_add (integrable_const _) hint]
      apply ENNReal.ofReal_mono
      simpa using add_le_add (le_refl (1:ℝ)) hm
  have hr' : 0 < r := by linarith
  have h₀ : 1 ≤ ENNReal.ofReal (1+B) :=
    ENNReal.ofReal_one.symm.trans_le (ENNReal.ofReal_mono (le_add_of_nonneg_right hB))
  have hm' : Measurable (fun t : Z × F => ENNReal.ofReal (M.S t.1 t.2)) :=
    M.measurableS.ennreal_ofReal
  rw [norm2_ennreal _ _ hm',← ENNReal.rpow_mul]
  refine (ENNReal.rpow_le_rpow h₁ (by positivity)).trans ?_
  refine (ENNReal.rpow_le_rpow_of_exponent_le h₀ ?_).trans_eq (ENNReal.rpow_one _)
  have hu : 1/r ≤ 1 := div_le_self zero_le_one hr
  linarith

theorem weighted_moment_bound (hp : 2 ≤ p)
    (hint : Integrable (fun t : Z × F => M.S t.1 t.2 ^ p) (P.prod μ))
    (hm : (∫ t, M.S t.1 t.2 ^ p ∂P.prod μ) ≤ B) (hB : 0 ≤ B) (hr : 1 ≤ r)
    (hD : eLpNorm (M.forwardCost μ r) (ENNReal.ofReal (2*r)) P ≤ ENNReal.ofReal D) :
    M.weightedForward P μ r ≤ ENNReal.ofReal ((1+B)*D) := by
  have hr' : 0 < r := by linarith
  have hf : MeasurePreserving Prod.fst (P.prod μ) P := measurePreserving_fst
  have hc : eLpNorm (M.forwardCost μ r ∘ Prod.fst) (ENNReal.ofReal (2*r)) (P.prod μ) ≤
      ENNReal.ofReal D := by
    rwa [← eLpNorm_map_measure (M.forwardCost_measurable μ hr').aestronglyMeasurable
      hf.measurable.aemeasurable, hf.map_eq]
  rw [M.weighted_joint P μ hr', ENNReal.ofReal_mul (by positivity)]
  exact (weighted_hoelder (P.prod μ) M.measurableS.ennreal_ofReal
    ((M.forwardCost_measurable μ hr').comp measurable_fst) hr').trans
      (mul_le_mul' (score_two_bound hp hint hm hB hr) hc)

omit [IsProbabilityMeasure P] in
theorem weighted_uniform_bound [IsProbabilityMeasure ν] (hR : M.ReverseLaw P μ ν)
    (hr : 1 ≤ r) (hD : ∀ z, M.forwardCost μ r z ≤ ENNReal.ofReal D) :
    M.weightedForward P μ r ≤ ENNReal.ofReal (M.K * D) := by
  have hr' : 0 < r := by linarith
  rw [ENNReal.ofReal_mul M.kPos.le]
  refine (hR.weighted_le hr).trans (mul_le_mul_right ?_ _)
  have he : M.replayCost ν μ r ^ r ≤ ENNReal.ofReal D ^ r := by
    rw [M.replayCost_pow ν μ hr']
    refine (lintegral_mono (g := fun _ => ENNReal.ofReal D ^ r) ?_).trans ?_
    · intro w
      simpa only [forwardCost,queryCost_pow _ _ hr',forwardMoment] using
        ENNReal.rpow_le_rpow (hD (M.state w)) hr'.le
    · rw [lintegral_const]
      rw [Measure.restrict_apply MeasurableSet.univ]
      exact mul_le_of_le_one_right' prob_le_one
  simpa only [ENNReal.rpow_rpow_inv hr'.ne'] using
    ENNReal.rpow_le_rpow he (inv_nonneg.mpr hr'.le)

end Operations
end GaussianTilts.Allocation
