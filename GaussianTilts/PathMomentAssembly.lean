module

public import GaussianTilts.PathMomentComparison
public import GaussianTilts.PathMomentDisplay

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section

namespace GaussianTilts.PathMoment

/-! Assemble the same scaled product of signed paths and independent
oriented array as the final sampler, using the unnormalized target on the
two endpoints. The scale parameter is the public log loss per path. -/

open Allocation

variable {d : ℕ} {B s t u h n ξ a b r D : ℝ}
  {f : Space d → ℝ} {X Y : Part d}

variable {L : ℝ}

def pair (X Y : Part d) (hf : Measurable f) (hL : 0 ≤ L) :=
  (X.M.ops 0).merge (Y.M.ops 0) (Real.exp (7+2*L)) (Real.one_le_exp (by linarith))
    (fun z => Real.exp (f (X.endpoint z.1) + (-f) (Y.endpoint z.2)))
    (fun _ => Real.exp_pos _)
    (((hf.comp X.endpoint_meas).comp measurable_fst).add
      ((hf.neg.comp Y.endpoint_meas).comp measurable_snd)).exp

def assembled (X Y : Part d) (U : Sampler d) (B : ℝ) (hf : Measurable f) (hL : 0 ≤ L) :=
  FinalSampler.combined (pair X Y hf hL) U B hf

def denominator (X Y : Part d) (B : ℝ) (f : Space d → ℝ) (z : State X Y B) :=
  Real.exp (f (X.endpoint z.1.1) - logZ f) *
    Real.exp ((-f) (Y.endpoint z.1.2) - logZ (-f))

theorem denominator_eq (X Y : Part d) (B : ℝ) (f : Space d → ℝ) (z : State X Y B) :
    denominator X Y B f z = Real.exp (logRatio X Y B f z) := by
  rw [denominator,← Real.exp_add]
  rfl

/-- The generic bound keeps the two path exponents separate. -/
def total (L a b : ℝ) := 2*(7+2*L)+(a+b)+2

theorem assembled_moment (H : X.Bound f B 0 B a) (J : Y.Bound (-f) B 0 B b)
    (U : Sampler d) (hB : 0 < B) (hf : Measurable f) (hL : 0 ≤ L) :
    Moment (base X Y U B f) (tapes X Y B) (assembled X Y U B hf hL).S
      (logRatio X Y B f) (total L a b) := by
  have hm : Moment (X.P.prod Y.P) (X.μ.prod Y.μ) (pair X Y hf hL).S
      (fun z => X.finalLog f z.1 + Y.finalLog (-f) z.2) (2*(7+2*L)+(a+b)) := by
    unfold pair
    exact (H.finalMoment hB).merge (J.finalMoment hB) (X.finalLog_meas hf)
      (Y.finalLog_meas hf.neg) _ _ _
  exact hm.attach (((X.finalLog_meas hf).comp measurable_fst).add
    ((Y.finalLog_meas hf.neg).comp measurable_snd)) U B hf

theorem assembled_display (H : X.Bound f B 0 B a) (J : Y.Bound (-f) B 0 B b)
    (U : Sampler d) (hB : 0 < B) (hf : IsObserved B ξ f) (hL : 0 ≤ L) :
    Display (base X Y U B f) (tapes X Y B) (assembled X Y U B hf.1 hL)
      (comparison X Y U B f) (denominator X Y B f) (total L a b) := by
  have : IsProbabilityMeasure (tapes X Y B) := by unfold tapes; infer_instance
  exact display (assembled_moment H J U hB hf.1 hL) (logRatio_meas X Y B hf.1)
    (comparison_probability H J U hB hf) (comparison_eq X Y U B hf.1) (denominator_eq X Y B f)

end GaussianTilts.PathMoment
