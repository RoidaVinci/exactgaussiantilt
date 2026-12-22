module

public import GaussianTilts.PathPairCost

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section

namespace GaussianTilts.Path

/-! Two independent pilot calls and an independent uniform trigger in a
single standard-normal tape. Even the failed pilots are charged. -/

open Pilot
variable {d : ℕ} {B s h n ξ r D : ℝ} {f : Space d → ℝ} {P : Sampler d}

def sensorSeed (t : ℝ) := (pairDecode t).1
def triggerSeed (t : ℝ) := (pairDecode t).2
def suffixSeed (t : ℝ) := sensorSeed (sensorSeed t)
def prefixSeed (t : ℝ) := triggerSeed (sensorSeed t)

theorem sensorSeed_law : MeasurePreserving sensorSeed seedLaw seedLaw :=
  measurePreserving_fst.comp pairDecode_law
theorem triggerSeed_law : MeasurePreserving triggerSeed seedLaw seedLaw :=
  measurePreserving_snd.comp pairDecode_law
theorem suffixSeed_law : MeasurePreserving suffixSeed seedLaw seedLaw :=
  sensorSeed_law.comp sensorSeed_law
theorem prefixSeed_law : MeasurePreserving prefixSeed seedLaw seedLaw :=
  triggerSeed_law.comp sensorSeed_law

def threshold (t : ℝ) := 0.49 + 0.02 * (Program.uniformSeed (triggerSeed t) : ℝ)

@[fun_prop] theorem threshold_m : Measurable threshold :=
  measurable_const.add (measurable_const.mul
    (measurable_subtypeVal.comp (Program.uniformSeed_measurable.comp triggerSeed_law.measurable)))

theorem threshold_band (t : ℝ) : threshold t ∈ Icc (0.49:ℝ) 0.51 := by
  obtain ⟨h₀,h₁⟩ := (Program.uniformSeed (triggerSeed t)).property
  unfold threshold
  constructor <;> linarith

theorem triple_law :
    MeasurePreserving (fun t => ((suffixSeed t,prefixSeed t),Program.uniformSeed (triggerSeed t)))
      seedLaw (pairSeed.prod (volume : Measure unitInterval)) :=
  (pairDecode_law.prod Program.uniformSeed_law).comp pairDecode_law

def difference {X : Type} [MeasurableSpace X] (p q : Randomized d X ℝ) :
    Randomized d X ℝ :=
  (link p ((adapt q Prod.fst measurable_fst).map
    (fun z : ((X × ℝ) × ℝ) × ℝ => z.1.1.2 - z.2)
    (measurable_fst.fst.snd.sub measurable_snd)))

def differenceExecution {X : Type} [MeasurableSpace X] {p q : Randomized d X ℝ}
    (U : Execution p f r D) (V : Execution q f r D) (hr : 1 ≤ r) :
    Execution (difference p q) f r (2*D) :=
  (U.link ((V.pre (measurable_fst (β := ℝ))).map
    (measurable_fst.fst.snd.sub measurable_snd)) hr).relax (two_mul D).symm.le

def pairProgram (P : Sampler d) (B s h n : ℝ) : Randomized d (Space d × Space d) ℝ :=
  withSeed (difference
    (derivedProgram (stepPilot P B s n) (suffixPoint B s h) (suffixPoint_m d B s h))
    (derivedProgram (stepPilot P B s n) (prefixPoint B s) (prefixPoint_m d B s)))
    sensorSeed sensorSeed_law.measurable

def pairExecution (H : Segment B s h n) (hn : 24 ≤ n) (hf : IsObserved B ξ f)
    (hξ : ξ ≤ 1) (hr : 1 ≤ r) (hD : 0 ≤ D) (hP : ExactOn P 1 ξ r D) :
    Execution (pairProgram P B s h n) f r (pairConstant D * n^8 * scale (B-s)) :=
  (withSeedExecution (differenceExecution
    (derivedExecution hf.1 (suffixPoint_m d B s h)
      (H.feasible hn hξ hr hD hP (H.suffix_observed hf)))
    (derivedExecution hf.1 (prefixPoint_m d B s)
      (H.feasible hn hξ hr hD hP (H.prefix_observed hf))) hr) sensorSeed_law).relax
    (pair_price B s hn hD)

theorem pair_value (H : Segment B s h n) (hn : 24 ≤ n) (hf : IsObserved B ξ f)
    (hξ : ξ ≤ 1) (hr : 1 ≤ r) (hD : 0 ≤ D) (hP : ExactOn P 1 ξ r D)
    (x w : Space d) (t : ℝ) :
    (pairExecution H hn hf hξ hr hD hP).value (x,w) t =
      (stepPilot P B s n).out (l f B s h x w) (suffixSeed t) -
        (stepPilot P B s n).out (tail f B s x) (prefixSeed t) := rfl

def sensor {p : Randomized d (Space d × Space d) ℝ} {C : ℝ}
    (U : Execution p f r C) (x : Space d) : Step.Sensor d ℝ where
  estimate z := U.value (x,z.1) z.2
  threshold := threshold
  hm := U.out_m.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  hu := threshold_m
  band := threshold_band

theorem pilot_tail {Q : Estimator d} {C : ℝ}
    (hq : PilotOn Q B ξ (accuracy n) (risk n) r C) (hf : IsObserved B ξ f)
    {u : ℝ → ℝ} (hu : MeasurePreserving u seedLaw seedLaw) :
    seedLaw.real {t | 1/(2*n^2) < |Q.out f (u t) - logZ f|} ≤ Real.exp (-(n^2))/2 := by
  let S := {t | |Q.out f t - logZ f| ≤ accuracy n}
  have hm : MeasurableSet S :=
    measurableSet_le ((Q.out_measurable hf.1).sub_const _).abs measurable_const
  have he : {t | 1/(2*n^2) < |Q.out f (u t) - logZ f|} = u ⁻¹' Sᶜ := by
    ext t
    simp [S,accuracy]
  rw [he,hu.measureReal_preimage hm.compl.nullMeasurableSet, measureReal_compl hm,probReal_univ]
  have hh : 1 - Real.exp (-(n^2))/2 ≤ seedLaw.real S := (hq _ hf).2.1
  linarith

theorem sensor_accurate (H : Segment B s h n) (hn : 24 ≤ n) (hf : IsObserved B ξ f)
    (hξ : ξ ≤ 1) (hr : 1 ≤ r) (hD : 0 ≤ D) (hP : ExactOn P 1 ξ r D)
    (x : Space d) :
    (sensor (pairExecution H hn hf hξ hr hD hP) x).accurate seedLaw n (g f B s h x) := by
  intro w
  have hq := H.stage_pilot hn hξ hr hD hP
  exact Step.pilot_pair_bound
    (pilot_tail hq (H.suffix_observed hf (x,w)) suffixSeed_law)
    (pilot_tail hq (H.prefix_observed hf (x,w)) prefixSeed_law)

end GaussianTilts.Path
