module

public import GaussianTilts.PathMomentRatio

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section

namespace GaussianTilts.PathMoment

/-! The relative second-moment display uses a real integral on the right
and the extended nonnegative L² norm on the left. Finiteness of the
integral is proved before converting either side. -/

open Allocation

variable {Z W F G R T : Type} [MeasurableSpace Z] [MeasurableSpace W]
  [MeasurableSpace F] [MeasurableSpace G] [MeasurableSpace R] [MeasurableSpace T]
  {P : Measure Z} {μ : Measure F} {Q : Measure W} {ν : Measure G}
  {S : Z → F → ℝ} {l : Z → ℝ} {a b : ℝ}

variable {M : Operations Z F R} {Q₀ : Measure Z} {w : Z → ℝ}

def integrand (S : Z → F → ℝ) (w : Z → ℝ) (p : Z × F) := S p.1 p.2 ^ 2 / w p.1

structure Display (P : Measure Z) (μ : Measure F) (M : Operations Z F R)
    (Q₀ : Measure Z) (w : Z → ℝ) (a : ℝ) : Prop where
  probability : IsProbabilityMeasure Q₀
  absolute : P.withDensity (M.scoreMean μ) ≪ Q₀
  finite : Integrable (integrand M.S w) (P.prod μ)
  compare : eLpNorm ((P.withDensity (M.scoreMean μ)).rnDeriv Q₀) 2 Q₀ ^ 2 ≤
    ENNReal.ofReal (∫ p, M.S p.1 p.2 ^ 2 / w p.1 ∂P.prod μ)
  upper : (∫ p, M.S p.1 p.2 ^ 2 / w p.1 ∂P.prod μ) ≤ Real.exp a

theorem Display.bound (H : Display P μ M Q₀ w a) :
    eLpNorm ((P.withDensity (M.scoreMean μ)).rnDeriv Q₀) 2 Q₀ ^ 2 ≤
      ENNReal.ofReal (Real.exp a) := H.compare.trans (ENNReal.ofReal_mono H.upper)

theorem display [IsProbabilityMeasure μ] (h : Moment P μ M.S l a) (hl : Measurable l)
    (hQ : IsProbabilityMeasure Q₀) (he : Q₀ = tiltedLaw P l)
    (hw : ∀ z, w z = Real.exp (l z)) : Display P μ M Q₀ w a := by
  subst Q₀
  have hr := rn_bound M P μ hl
  have hi := h.integral M.measurableS hl
  have he : (fun p : Z × F => M.S p.1 p.2 ^ 2 / w p.1) =
      fun p => Real.exp (-l p.1) * M.S p.1 p.2 ^ 2 := by
    funext p
    rw [hw,Real.exp_neg,div_eq_mul_inv,mul_comm]
  refine ⟨hQ,hr.1,?_,?_,?_⟩
  · unfold integrand
    rw [he]
    exact hi.1
  · rw [he,ofReal_integral_eq_lintegral_ofReal hi.1 (Eventually.of_forall fun _ =>
      mul_nonneg (Real.exp_pos _).le (sq_nonneg _))]
    exact hr.2
  · rw [he]
    exact hi.2

end GaussianTilts.PathMoment
