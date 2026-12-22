module

public import GaussianTilts.PathMomentInterval
public import GaussianTilts.PathMomentMerge

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section

namespace GaussianTilts.PathMoment

/-! The comparison distribution on increments is the product of the two
endpoint tilts with the original array distribution. Its endpoint projection
is the product law Q in the paper. -/

open Allocation

variable {d : ℕ} {B s t u h n ξ a b r D : ℝ}
  {f : Space d → ℝ} {X Y : Part d}

namespace Part

def comparison (X : Part d) (f : Space d → ℝ) := tiltedLaw X.P (X.finalLog f)

theorem Bound.comparison_eq (H : X.Bound f B 0 B a) (hB : 0 < B)
    (hf : IsObserved B ξ f) :
    X.comparison f = X.P.tilted (f ∘ X.endpoint) := by
  have h := H.endpointLaw hB
  rw [comparison,tiltedLaw,Measure.tilted]
  congr 1
  funext z
  simp only [tiltWeight,finalLog,Real.exp_sub,Function.comp_apply,exp_integral_map h hf.1,
    logZ,Real.exp_log (integral_exp_pos hf.integrable_exp)]

theorem Bound.probability (H : X.Bound f B 0 B a) (hB : 0 < B)
    (hf : IsObserved B ξ f) :
    IsProbabilityMeasure (X.comparison f) := by
  rw [H.comparison_eq hB hf]
  exact isProbabilityMeasure_tilted
    (((H.endpointLaw hB).integrable_comp hf.1.exp.aestronglyMeasurable).mpr hf.integrable_exp)

theorem Bound.project (H : X.Bound f B 0 B a) (hB : 0 < B)
    (hf : IsObserved B ξ f) :
    MeasurePreserving X.endpoint (X.comparison f) (target f) := by
  rw [H.comparison_eq hB hf]
  exact ⟨X.endpoint_meas,tilted_map (H.endpointLaw hB) hf.1⟩

end Part

abbrev State (X Y : Part d) (B : ℝ) := (X.Z × Y.Z) × Normalizer.Table B

def base (X Y : Part d) (U : Sampler d) (B : ℝ) (f : Space d → ℝ) : Measure (State X Y B) :=
  (X.P.prod Y.P).prod (Normalizer.baseLaw U B f)

def tapes (X Y : Part d) (B : ℝ) := (X.μ.prod Y.μ).prod (Normalizer.forwardLaw B)

def comparison (X Y : Part d) (U : Sampler d) (B : ℝ) (f : Space d → ℝ) :
    Measure (State X Y B) :=
  ((X.comparison f).prod (Y.comparison (-f))).prod (Normalizer.baseLaw U B f)

def project (X Y : Part d) (B : ℝ) (z : State X Y B) :=
  ((X.endpoint z.1.1,Y.endpoint z.1.2),z.2)

def logRatio (X Y : Part d) (B : ℝ) (f : Space d → ℝ) (z : State X Y B) :=
  X.finalLog f z.1.1 + Y.finalLog (-f) z.1.2

theorem logRatio_meas (X Y : Part d) (B : ℝ) (hf : Measurable f) :
    Measurable (logRatio X Y B f) :=
  ((X.finalLog_meas hf).comp measurable_fst.fst).add
    ((Y.finalLog_meas hf.neg).comp measurable_fst.snd)

theorem comparison_eq (X Y : Part d) (U : Sampler d) (B : ℝ) (hf : Measurable f) :
    comparison X Y U B f = tiltedLaw (base X Y U B f) (logRatio X Y B f) := by
  have := Normalizer.baseLaw_probability U B hf
  rw [comparison, Part.comparison, Part.comparison, tilted_prod X.P (Q := Y.P)
    (X.finalLog_meas hf) (Y.finalLog_meas hf.neg)]
  exact tilted_left _ _ (((X.finalLog_meas hf).comp measurable_fst).add
    ((Y.finalLog_meas hf.neg).comp measurable_snd))

theorem comparison_probability (H : X.Bound f B 0 B a) (J : Y.Bound (-f) B 0 B b)
    (U : Sampler d) (hB : 0 < B) (hf : IsObserved B ξ f) :
    IsProbabilityMeasure (comparison X Y U B f) := by
  have := Normalizer.baseLaw_probability U B hf.1
  have := H.probability hB hf
  have := J.probability hB (Path.neg_observed hf)
  unfold comparison
  infer_instance

theorem comparison_projection (H : X.Bound f B 0 B a) (J : Y.Bound (-f) B 0 B b)
    (U : Sampler d) (hB : 0 < B) (hf : IsObserved B ξ f) :
    MeasurePreserving (project X Y B) (comparison X Y U B f)
      (((target f).prod (target (-f))).prod (Normalizer.baseLaw U B f)) := by
  have hneg := Path.neg_observed hf
  have := hf.probability
  have := hneg.probability
  have := Normalizer.baseLaw_probability U B hf.1
  have := H.probability hB hf
  have := J.probability hB hneg
  exact ((H.project hB hf).prod (J.project hB hneg)).prod
    (MeasurePreserving.id (Normalizer.baseLaw U B f))

end GaussianTilts.PathMoment
