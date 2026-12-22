module

public import GaussianTilts.PathEnergy
public import GaussianTilts.PilotTheorem

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section

namespace GaussianTilts.Path

/-! Running a scalar policy on a translated oracle indexed by an arbitrary
ordinary input. The original seed, output, pathwise charge and measurable
termination event are preserved. -/

open Pilot Allocation

variable {d : ℕ} {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
  {f : Space d → ℝ} {r C : ℝ} {P : Policy d Y} {a : X → Space d → Space d}

def derived (f : Space d → ℝ) (a : X → Space d → Space d) (x : X) :=
  fun v => f (a x v)

def queryPoint (a : X → Space d → Space d) (z : (X × ℝ) × Space d) := a z.1.1 z.2

theorem queryPoint_m (ha : Measurable (Function.uncurry a)) : Measurable (queryPoint a) :=
  ha.comp (measurable_fst.fst.prodMk measurable_snd)

def derivedProgram (P : Policy d Y) (a : X → Space d → Space d)
    (ha : Measurable (Function.uncurry a)) : Randomized d X Y :=
  (P.asProgram.pre Prod.snd measurable_snd).translate (queryPoint a) Prod.snd
    (queryPoint_m ha) measurable_snd

def translated (f : Space d → ℝ) (a : X → Space d → Space d) (z : X × ℝ) :=
  derived f a z.1

theorem translated_m (hf : Measurable f) (ha : Measurable (Function.uncurry a)) :
    Measurable (Function.uncurry (translated f a)) := hf.comp (queryPoint_m ha)

structure Feasible (P : Policy d Y) (f : Space d → ℝ) (a : X → Space d → Space d)
    (r C : ℝ) : Prop where
  term : ∀ x, ∀ᵐ t ∂seedLaw, P.Terminates (derived f a x) t
  cost : ∀ x, queryCost seedLaw (P.count (derived f a x)) r ≤ ENNReal.ofReal C
  pos : 0 ≤ C

def derivedExecution (hf : Measurable f) (ha : Measurable (Function.uncurry a))
    (h : Feasible P f a r C) : Execution (derivedProgram P a ha) f r C where
  out z := P.out (translated f a z) z.2
  cost z := P.count (translated f a z) z.2
  ready := {z | P.Terminates (translated f a z) z.2}
  out_m := Parameters.out P (translated_m hf ha) measurable_snd
  cost_m := Parameters.count P (translated_m hf ha) measurable_snd
  ready_m := Parameters.terminates P (translated_m hf ha) measurable_snd
  ae_ready x := h.term x
  runs z hz := by
    have hu : P.asProgram.Runs (translated f a z) z.2
        (P.out (translated f a z) z.2) (P.count (translated f a z) z.2) :=
      Policy.runs_asProgram hz
    have hv := Program.Runs.pre (w := z) measurable_snd hu
    exact hv.translate (f := f) (queryPoint_m ha) measurable_snd (fun _ => rfl)
  bound x := h.cost x
  nonneg := h.pos

@[simp] theorem derived_value (hf : Measurable f) (ha : Measurable (Function.uncurry a))
    (h : Feasible P f a r C) (x : X) (t : ℝ) :
    (derivedExecution hf ha h).value x t = P.out (derived f a x) t := rfl

def withSeed (p : Randomized d X Y) (u : ℝ → ℝ) (hu : Measurable u) : Randomized d X Y :=
  p.pre (fun z => (z.1,u z.2)) (measurable_fst.prodMk (hu.comp measurable_snd))

def withSeedExecution {p : Randomized d X Y} (U : Execution p f r C)
    {u : ℝ → ℝ} (hu : MeasurePreserving u seedLaw seedLaw) :
    Execution (withSeed p u hu.measurable) f r C where
  out z := U.out (z.1,u z.2)
  cost z := U.cost (z.1,u z.2)
  ready := (fun z : X × ℝ => (z.1,u z.2)) ⁻¹' U.ready
  out_m := U.out_m.comp (measurable_fst.prodMk (hu.measurable.comp measurable_snd))
  cost_m := U.cost_m.comp (measurable_fst.prodMk (hu.measurable.comp measurable_snd))
  ready_m := U.ready_m.preimage (measurable_fst.prodMk (hu.measurable.comp measurable_snd))
  ae_ready x := hu.quasiMeasurePreserving.ae (U.ae_ready x)
  runs _ hz := U.runs _ hz
  bound x := (queryCost_comp hu (U.charge_m x) r).trans_le (U.bound x)
  nonneg := U.nonneg

end GaussianTilts.Path
