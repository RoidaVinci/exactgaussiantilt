module

public import GaussianTilts.PilotRepeat
public import GaussianTilts.PilotParameters
public import GaussianTilts.Minimax

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section

namespace GaussianTilts.Pilot

/-! The implemented proximal transition. A proposed coordinate in the unit
sampler is mapped to a single point of the original scalar oracle. The only
input to the unit sampler is the reply after a softplus transformation. -/

variable {d : ℕ} {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y]
  [MeasurableSpace Z]
  {L ξ r D : ℝ} {f : Space d → ℝ} {P : Sampler d}

def adapt (p : Randomized d X Y) (g : Z → X) (hg : Measurable g) :
    Randomized d Z Y :=
  p.pre (fun z => (g z.1,z.2)) ((hg.comp measurable_fst).prodMk measurable_snd)

def gaussianDraw (d : ℕ) := Program.decode (gaussian d)

theorem gaussianDraw_law (d : ℕ) :
    MeasurePreserving (gaussianDraw d) seedLaw (gaussian d) := Program.decode_law _

@[fun_prop] theorem gaussianDraw_m (d : ℕ) : Measurable (gaussianDraw d) :=
  (gaussianDraw_law d).measurable

theorem gaussianDraw_integral {v : Space d → ℝ} (hv : Measurable v) :
    (∫ t, v (gaussianDraw d t) ∂seedLaw) = ∫ x, v x ∂gaussian d := by
  rw [← integral_map (gaussianDraw_m _).aemeasurable hv.aestronglyMeasurable,
    (gaussianDraw_law d).map_eq]

abbrev Position (d : ℕ) := ℝ × Space d

def derivedPoint (L : ℝ) (z : (Position d × ℝ) × Space d) :=
  residual L z.1.1.2 z.2

def derivedAnswer (z : ((Position d × ℝ) × Space d) × ℝ) :=
  soft (z.2 - z.1.1.1.1)

@[fun_prop] theorem derivedPoint_m (L : ℝ) : Measurable (derivedPoint (d := d) L) := by
  unfold derivedPoint residual
  fun_prop

@[fun_prop] theorem derivedAnswer_m : Measurable (derivedAnswer (d := d)) := by
  unfold derivedAnswer
  fun_prop

def unitCost (D : ℝ) := D * scale 1

theorem unitCost_nonneg (hD : 0 ≤ D) : 0 ≤ unitCost D := mul_nonneg hD (scale_pos _).le

def posteriorProgram (P : Sampler d) (L : ℝ) : Randomized d (Position d) (Space d) :=
  ((P.asProgram.pre Prod.snd measurable_snd).translate (derivedPoint L) derivedAnswer
    (derivedPoint_m L) derivedAnswer_m).map (derivedPoint L) (derivedPoint_m L)

def derivedOracle (f : Space d → ℝ) (L : ℝ) (z : Position d × ℝ) :=
  potential f L z.1.1 z.1.2

theorem derivedOracle_m (hf : Measurable f) (L : ℝ) :
    Measurable (Function.uncurry (derivedOracle f L)) := by
  unfold Function.uncurry derivedOracle potential residual
  fun_prop

def posteriorExecution (hL : 1 ≤ L) (hf : IsObserved (L^2) ξ f) (hr : 1 ≤ r)
    (hD : 0 ≤ D) (hP : ExactOn P 1 ξ r D) :
    Execution (posteriorProgram P L) f r (unitCost D) where
  out z := residual L z.1.2 (P.out (derivedOracle f L z) z.2)
  cost z := P.count (derivedOracle f L z) z.2
  ready := {z | P.Terminates (derivedOracle f L z) z.2}
  out_m := (derivedPoint_m L).comp (measurable_id.prodMk
    (Parameters.out P (derivedOracle_m hf.1 L) measurable_snd))
  cost_m := Parameters.count P (derivedOracle_m hf.1 L) measurable_snd
  ready_m := Parameters.terminates P (derivedOracle_m hf.1 L) measurable_snd
  ae_ready x := (hP _ (potential_observed hL hf x.1 x.2)).1
  runs z hz := by
    have hu : P.asProgram.Runs (derivedOracle f L z) z.2
        (P.out (derivedOracle f L z) z.2) (P.count (derivedOracle f L z) z.2) :=
      Policy.runs_asProgram hz
    have hv := Program.Runs.pre (w := z) measurable_snd hu
    have hw := hv.translate (f := f) (derivedPoint_m L) derivedAnswer_m (fun _ => rfl)
    exact hw.map (derivedPoint_m L)
  bound x := by
    have ho := potential_observed hL hf x.1 x.2
    exact (Allocation.queryCost_eq seedLaw (P.count_measurable ho.1)
      (zero_lt_one.trans_le hr)).trans_le (hP _ ho).2.2
  nonneg := unitCost_nonneg hD

theorem posterior_mean (hL : 1 ≤ L) (hf : IsObserved (L^2) ξ f) (hr : 1 ≤ r)
    (hD : 0 ≤ D) (hP : ExactOn P 1 ξ r D) (a : ℝ) (y : Space d)
    {v : Space d → ℝ} (hv : BM v) :
    (∫ t, v ((posteriorExecution hL hf hr hD hP).value (a,y) t) ∂seedLaw) =
      posterior f L a v y := by
  have hp := potential_observed hL hf a y
  have he := (hP _ hp).2.1
  rw [posterior, ← he, integral_map (P.out_measurable hp.1).aemeasurable
    (hv.comp (by unfold residual; fun_prop)).meas.aestronglyMeasurable]
  rfl

def freshObservation (L : ℝ) (z : Position d × ℝ) :=
  observation L z.1.2 (gaussianDraw d z.2)

@[fun_prop] theorem freshObservation_m (L : ℝ) : Measurable (freshObservation (d := d) L) := by
  unfold freshObservation observation
  fun_prop

def offsetPair (z : Position d × Space d) : Position d := (z.1.1,z.2)
@[fun_prop] theorem offsetPair_m : Measurable (offsetPair (d := d)) :=
  measurable_fst.fst.prodMk measurable_snd

def transitionProgram (P : Sampler d) (L : ℝ) : Randomized d (Position d) (Space d) :=
  link (Program.pure (Space d) (freshObservation L) (freshObservation_m L))
    (adapt (posteriorProgram P L) offsetPair offsetPair_m)

def transitionExecution (hL : 1 ≤ L) (hf : IsObserved (L^2) ξ f) (hr : 1 ≤ r)
    (hD : 0 ≤ D) (hP : ExactOn P 1 ξ r D) :
    Execution (transitionProgram P L) f r (unitCost D) :=
  ((Execution.pure f hr (freshObservation_m L)).link
    ((posteriorExecution hL hf hr hD hP).pre offsetPair_m) hr).relax (zero_add _).le

theorem transition_mean (hL : 1 ≤ L) (hf : IsObserved (L^2) ξ f) (hr : 1 ≤ r)
    (hD : 0 ≤ D) (hP : ExactOn P 1 ξ r D) (a : ℝ) (x : Space d)
    {v : Space d → ℝ} (hv : BM v) :
    (∫ t, v ((transitionExecution hL hf hr hD hP).value (a,x) t) ∂seedLaw) =
      step f L a v x := by
  refine ((Execution.pure f hr (freshObservation_m L)).link_mean
    ((posteriorExecution hL hf hr hD hP).pre offsetPair_m) hr (a,x) hv).trans ?_
  change (∫ s, ∫ t, v ((posteriorExecution hL hf hr hD hP).value
    (a,observation L x (gaussianDraw d s)) t) ∂seedLaw ∂seedLaw) = _
  simp_rw [posterior_mean hL hf hr hD hP _ _ hv]
  exact gaussianDraw_integral ((hv.posterior hL hf a).comp (by unfold observation; fun_prop)).meas

end GaussianTilts.Pilot
