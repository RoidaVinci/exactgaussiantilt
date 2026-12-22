module

public import GaussianTilts.AllocInsertion

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Allocation

/-! A common tape description of both operations. The successful reverse output
reports the same unnormalized score whose forward law appears in the likelihood.
Any extra record fields can be forgotten before running this procedure. -/

variable {Z F R : Type*} [MeasurableSpace Z] [MeasurableSpace F] [MeasurableSpace R]

/-- F and R are forward and reverse tape spaces. On failed tapes the state and
score can be arbitrary measurable defaults. The reverse work is always charged. -/
structure Operations (Z F R : Type*) [MeasurableSpace Z] [MeasurableSpace F] [MeasurableSpace R] where
  T : Z → ℝ
  K : ℝ
  S : Z → F → ℝ
  state : R → Z
  score : R → ℝ
  ok : Set R
  forwardWork : Z → F → ℕ
  reverseWork : R → ℕ
  kLower : 1 ≤ K
  tPos : ∀ z, 0 < T z
  sPos : ∀ z t, 0 < S z t
  scorePos : ∀ w ∈ ok, 0 < score w
  measurableT : Measurable T
  measurableS : Measurable (Function.uncurry S)
  measurableState : Measurable state
  measurableScore : Measurable score
  measurableOK : MeasurableSet ok
  measurableForwardWork : Measurable (Function.uncurry forwardWork)
  measurableReverseWork : Measurable reverseWork

namespace Operations
variable (M : Operations Z F R)

def density (p : Z × F) := ENNReal.ofReal (M.S p.1 p.2 / M.K)
def exposed (w : R) : Z × ℝ := (M.state w, M.score w)
def forwardPair (p : Z × F) : Z × ℝ := (p.1, M.S p.1 p.2)

/-- The pushforward of the paper's reverse identity under the score map.
In particular this assumption does not refer to any successful allocation. -/
def ReverseLaw (P : Measure Z) (μ : Measure F) (ν : Measure R) : Prop :=
  (ν.restrict M.ok).map M.exposed =
    ((P.prod μ).withDensity M.density).map M.forwardPair

def LogLower (P : Measure Z) (μ : Measure F) : Prop :=
  ∀ᵐ z ∂P, Integrable (fun t => Real.log (M.S z t)) μ ∧
    Real.log (M.T z) ≤ ∫ t, Real.log (M.S z t) ∂μ

def ratio (z : Z) (t : F) := M.S z t / M.T z

theorem kPos : 0 < M.K := lt_of_lt_of_le zero_lt_one M.kLower

theorem ratioPos (z : Z) (t : F) : 0 < M.ratio z t :=
  div_pos (M.sPos _ _) (M.tPos _)

theorem measurableDensity : Measurable M.density :=
  (M.measurableS.div_const _).ennreal_ofReal

theorem measurablePair : Measurable M.forwardPair := measurable_fst.prodMk M.measurableS

theorem measurableExposed : Measurable M.exposed := M.measurableState.prodMk M.measurableScore

theorem measurableRatio : Measurable (Function.uncurry M.ratio) :=
  M.measurableS.div (M.measurableT.comp measurable_fst)

theorem measurableRatioAt (z : Z) : Measurable (M.ratio z) :=
  M.measurableRatio.comp (measurable_const.prodMk measurable_id)

theorem measurableScoreAt (z : Z) : Measurable (M.S z) :=
  M.measurableS.comp (measurable_const.prodMk measurable_id)

theorem measurableWorkAt (z : Z) : Measurable (M.forwardWork z) :=
  M.measurableForwardWork.comp (measurable_const.prodMk measurable_id)

variable {M} {P : Measure Z} {μ : Measure F} {ν : Measure R}

theorem ReverseLaw.lintegral (hR : M.ReverseLaw P μ ν)
    {f : Z × ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ w in M.ok, f (M.exposed w) ∂ν) =
    ∫⁻ p, M.density p * f (M.forwardPair p) ∂P.prod μ := by
  rw [← lintegral_map hf M.measurableExposed,show _ = _ from hR,
    lintegral_map hf M.measurablePair]
  exact lintegral_withDensity_eq_lintegral_mul _ M.measurableDensity (hf.comp M.measurablePair)

theorem ReverseLaw.integrable_score [IsProbabilityMeasure ν] (hR : M.ReverseLaw P μ ν) :
    Integrable (fun p : Z × F => M.S p.1 p.2 / M.K) (P.prod μ) := by
  refine ⟨(M.measurableS.div_const M.K).aestronglyMeasurable,?_⟩
  have he := hR.lintegral (f := fun _ => 1) measurable_const
  simp only [mul_one, lintegral_const,one_mul] at he
  rw [hasFiniteIntegral_iff_ofReal (f := fun p : Z × F => M.S p.1 p.2 / M.K) (Eventually.of_forall fun p =>
    (div_pos (M.sPos p.1 p.2) M.kPos).le)]
  exact he.symm.trans_lt (measure_lt_top _ _)

theorem ReverseLaw.good [IsProbabilityMeasure P] [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hR : M.ReverseLaw P μ ν) (hlog : M.LogLower P μ) :
    ∀ᵐ z ∂P, Good μ (M.ratio z) := by
  filter_upwards [hR.integrable_score.prod_right_ae, hlog] with z hz hL
  have he : (fun t => Real.log (M.ratio z t)) = fun t =>
      Real.log (M.S z t) - Real.log (M.T z) :=
    funext fun t => Real.log_div (M.sPos z t).ne' (M.tPos z).ne'
  refine ⟨M.measurableRatioAt z, M.ratioPos z, ?_, ?_, ?_⟩
  · have hi := (hz.mul_const M.K).div_const (M.T z)
    unfold ratio
    simpa only [div_mul_cancel₀ _ M.kPos.ne'] using hi
  · rw [he]
    exact hL.1.sub (integrable_const _)
  · rw [he, integral_sub hL.1 (integrable_const _)]
    simpa using sub_nonneg.mpr hL.2

end Operations

end GaussianTilts.Allocation
