module

public import GaussianTilts.PathMomentBase

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section

namespace GaussianTilts.PathMoment

/-! The reference law P, comparison law Q and the measure sP of
successful scores are kept distinct. We first identify the actual
Radon–Nikodym derivative and then square it using conditional Jensen. -/

open Allocation

variable {Z W F G R T : Type} [MeasurableSpace Z] [MeasurableSpace W]
  [MeasurableSpace F] [MeasurableSpace G] [MeasurableSpace R] [MeasurableSpace T]
  {P : Measure Z} {μ : Measure F} {Q : Measure W} {ν : Measure G}
  {S : Z → F → ℝ} {l : Z → ℝ} {a b : ℝ}

def tiltWeight (l : Z → ℝ) (z : Z) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (l z))

def tiltedLaw (P : Measure Z) (l : Z → ℝ) := P.withDensity (tiltWeight l)

theorem tiltWeight_meas (hl : Measurable l) : Measurable (tiltWeight l) :=
  hl.exp.ennreal_ofReal

omit [MeasurableSpace Z] in
theorem cancel (l : Z → ℝ) (z : Z) :
    tiltWeight l z * tiltWeight (-l) z = 1 := by
  rw [tiltWeight,tiltWeight,Pi.neg_apply,← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← Real.exp_add,add_neg_cancel,Real.exp_zero,ENNReal.ofReal_one]

theorem multiply (P : Measure Z) {s : Z → ℝ≥0∞} (hl : Measurable l) (hs : Measurable s) :
    P.withDensity s = (tiltedLaw P l).withDensity (tiltWeight (-l) * s) := by
  rw [tiltedLaw,← withDensity_mul P (tiltWeight_meas hl) ((tiltWeight_meas hl.neg).mul hs)]
  congr 1
  funext z
  rw [Pi.mul_apply,Pi.mul_apply,← mul_assoc,cancel,one_mul]

theorem ratio (P : Measure Z) {s : Z → ℝ≥0∞}
    (hl : Measurable l) (hs : Measurable s) [SigmaFinite (tiltedLaw P l)] :
    P.withDensity s ≪ tiltedLaw P l ∧
      (P.withDensity s).rnDeriv (tiltedLaw P l) =ᵐ[tiltedLaw P l] tiltWeight (-l) * s := by
  rw [multiply P hl hs]
  exact ⟨withDensity_absolutelyContinuous _ _, Measure.rnDeriv_withDensity _
    ((tiltWeight_meas hl.neg).mul hs)⟩

theorem mean_sq {u : F → ℝ≥0∞} (hu : Measurable u) (μ : Measure F)
    [IsProbabilityMeasure μ] :
    (∫⁻ t, u t ∂μ)^2 ≤ ∫⁻ t, u t ^ 2 ∂μ := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two hu.aemeasurable
    (measurable_const (a := (1:ℝ≥0∞))).aemeasurable
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, measure_univ] at h
  have k := ENNReal.rpow_le_rpow h (by norm_num : (0:ℝ) ≤ 2)
  simpa only [one_div, ENNReal.rpow_inv_rpow (by norm_num : (2:ℝ) ≠ 0),ENNReal.rpow_two] using k

theorem norm2_sq (Q : Measure Z) (u : Z → ℝ≥0∞) (hu : Measurable u) :
    eLpNorm u 2 Q ^ 2 = ∫⁻ z, u z ^ 2 ∂Q := by
  rw [norm2_ennreal _ _ hu,one_div,← ENNReal.rpow_two, ENNReal.rpow_inv_rpow (by norm_num)]
  simp only [ENNReal.rpow_two]

variable {M : Operations Z F R} [IsProbabilityMeasure μ]

theorem marginal_sq (M : Operations Z F R) (l : Z → ℝ) (μ : Measure F)
    [IsProbabilityMeasure μ] (z : Z) :
    tiltWeight (-l) z * M.scoreMean μ z ^ 2 ≤ ∫⁻ t, square M.S l (z,t) ∂μ := by
  refine (mul_le_mul_right
    (mean_sq (M.measurableScoreAt z).ennreal_ofReal μ) (tiltWeight (-l) z)).trans_eq ?_
  rw [← lintegral_const_mul _ ((M.measurableScoreAt z).ennreal_ofReal.pow_const (2:ℕ))]
  refine lintegral_congr fun t => ?_
  rw [square, ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_pow (M.sPos _ _).le]
  rfl

theorem rn_bound (M : Operations Z F R) (P : Measure Z) (μ : Measure F)
    [IsProbabilityMeasure μ] (hl : Measurable l) [SigmaFinite (tiltedLaw P l)] :
    P.withDensity (M.scoreMean μ) ≪ tiltedLaw P l ∧
      eLpNorm ((P.withDensity (M.scoreMean μ)).rnDeriv (tiltedLaw P l)) 2 (tiltedLaw P l) ^ 2 ≤
        ∫⁻ p, square M.S l p ∂P.prod μ := by
  have hr := ratio P hl (M.scoreMean_measurable μ)
  refine ⟨hr.1,?_⟩
  rw [eLpNorm_congr_ae hr.2,norm2_sq _ _ ((tiltWeight_meas hl.neg).mul (M.scoreMean_measurable μ)),
    tiltedLaw,
    lintegral_withDensity_eq_lintegral_mul P (tiltWeight_meas hl)
      (((tiltWeight_meas hl.neg).mul (M.scoreMean_measurable μ)).pow_const (2:ℕ)),
    lintegral_prod _ (square_meas M.measurableS hl).aemeasurable]
  refine lintegral_mono fun z => ?_
  simp only [Pi.mul_apply,mul_pow, sq (tiltWeight _ _),← mul_assoc, cancel,one_mul]
  exact marginal_sq M l μ z

theorem Moment.relative (h : Moment P μ M.S l a) (hl : Measurable l)
    [SigmaFinite (tiltedLaw P l)] :
    P.withDensity (M.scoreMean μ) ≪ tiltedLaw P l ∧
      eLpNorm ((P.withDensity (M.scoreMean μ)).rnDeriv (tiltedLaw P l)) 2 (tiltedLaw P l) ^ 2 ≤
        ENNReal.ofReal (Real.exp a) :=
  ⟨(rn_bound M P μ hl).1,(rn_bound M P μ hl).2.trans h⟩

end GaussianTilts.PathMoment
