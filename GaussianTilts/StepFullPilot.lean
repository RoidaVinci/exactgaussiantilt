module

public import GaussianTilts.StepFullResult
public import GaussianTilts.PathPilot

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace Classical
noncomputable section
set_option synthInstance.maxSize 4096
namespace GaussianTilts.Step.Full

variable {d m : ℕ} {Ω β T : Type} [MeasurableSpace Ω] [MeasurableSpace β] [MeasurableSpace T]
  {μ : Measure Ω} {ν : Measure β} {ρ : Measure T}
  {D : Local.Source d β T} {l l₀ : Space d → β → ℝ} {δ ξ : ℝ}

variable [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ]

variable {p : Sensor d ℝ} {a : Slot d (ℝ × ℝ) → ℝ × ℝ}

/-! The pilot projections retain both real-valued estimates for every
candidate, and an independent uniform trigger for the first candidate. -/

abbrev Pilots (d : ℕ) := Slot d (ℝ × ℝ) → ℝ × ℝ
abbrev Shown (d m : ℕ) (β : Type) :=
  Batch d (ℝ × ℝ) m × ℝ × (Unit ⊕ Local.Full.Record d β)

def readPair (a : Pilots d) (z : Slot d ℝ) :=
  a (z.1,Path.suffixSeed z.2,Path.prefixSeed z.2)

structure Reports (p : Sensor d ℝ) (a : Pilots d) : Prop where
  measured : Measurable a
  difference : ∀ z, p.estimate z = (readPair a z).1 - (readPair a z).2
  threshold : p.threshold = Path.threshold

def observations (a : Pilots d) (z : Slot d (ℝ × ℝ)) : Slot d (ℝ × ℝ) :=
  (z.1,a z)

def pilotLaw (a : Pilots d) := (law d Pilot.pairSeed).map (observations a)

def rise (z : unitInterval) : ℝ := 0.49 + 0.02 * (z:ℝ)

def uniform := (volume : Measure unitInterval).map rise

theorem rise_meas : Measurable rise :=
  measurable_const.add (measurable_const.mul measurable_subtypeVal)

instance uniform_probability : IsProbabilityMeasure uniform :=
  (Measure.isProbabilityMeasure_map_iff rise_meas.aemeasurable).mpr inferInstance

def extract (a : Pilots d) (z : Slot d ℝ) : Slot d (ℝ × ℝ) × ℝ :=
  ((z.1,readPair a z),Path.threshold z.2)

def display (a : Pilots d) (z : Batch d ℝ m) : Batch d (ℝ × ℝ) m × ℝ :=
  (fun i => (extract a (z i)).1,Path.threshold (z none).2)

def showRecord (a : Pilots d) (q : Record d ℝ m β) : Shown d m β :=
  ((display a q.1).1,(display a q.1).2,q.2)

theorem observations_meas (ha : Measurable a) : Measurable (observations a) :=
  measurable_fst.prodMk ha

theorem pilot_probability (ha : Measurable a) : IsProbabilityMeasure (pilotLaw a) :=
  (Measure.isProbabilityMeasure_map_iff (observations_meas ha).aemeasurable).mpr inferInstance

theorem extract_law (ha : Measurable a) :
    MeasurePreserving (extract a) (law d seedLaw) ((pilotLaw a).prod uniform) := by
  have hu : MeasurePreserving rise volume uniform := ⟨rise_meas,rfl⟩
  have hp : MeasurePreserving (observations a) (law d Pilot.pairSeed) (pilotLaw a) :=
    ⟨observations_meas ha,rfl⟩
  exact (hp.prod hu).comp ((measurePreserving_prodAssoc (gaussian d)
    Pilot.pairSeed (volume : Measure unitInterval)).symm.comp
      ((MeasurePreserving.id (gaussian d)).prod Path.triple_law))

/-- The complete array of Gaussian candidates and both pilot outputs
has product law H^M, independently of the threshold. -/
theorem display_law (ha : Measurable a) (m : ℕ) :
    MeasurePreserving (display (m := m) a) (batchLaw d seedLaw m)
      ((Measure.pi (fun _ : Index m => pilotLaw a)).prod uniform) := by
  have := pilot_probability ha
  have hp := measurePreserving_pi (fun _ : Index m => law d seedLaw)
    (fun _ => (pilotLaw a).prod uniform) (f := fun _ => extract a) (fun _ => extract_law ha)
  have ht := measurePreserving_arrowProdEquivProdArrow _ _ (Index m) (fun _ => pilotLaw a)
    (fun _ => uniform)
  have hu := measurePreserving_eval (fun _ : Index m => uniform) none
  exact ((MeasurePreserving.id (Measure.pi (fun _ : Index m => pilotLaw a))).prod hu).comp
    (ht.comp hp)

theorem showRecord_meas (ha : Measurable a) :
    Measurable (showRecord (m := m) (β := β) a) := by
  have hp : Measurable (fun q : Record d ℝ m β => display a q.1) :=
    (display_law ha m).measurable.comp measurable_fst
  exact hp.fst.prodMk (hp.snd.prodMk measurable_snd)

open _root_.GaussianTilts.Path

def outputs (P : Sampler d) (B s h n : ℝ) (f : Space d → ℝ) (x : Space d) : Pilots d :=
  fun z => ((stepPilot P B s n).out (Path.l f B s h x z.1) z.2.1,
    (stepPilot P B s n).out (Path.tail f B s x) z.2.2)

theorem outputs_meas (P : Sampler d) (B s h n : ℝ) {f : Space d → ℝ} (hf : Measurable f)
    (x : Space d) : Measurable (outputs P B s h n f x) := by
  have hu : Measurable (Function.uncurry (fun z : Slot d (ℝ × ℝ) => Path.l f B s h x z.1)) :=
    hf.comp ((suffixPoint_m d B s h).comp
      ((measurable_const.prodMk measurable_fst.fst).prodMk measurable_snd))
  have hv : Measurable (Function.uncurry (fun _ : Slot d (ℝ × ℝ) => Path.tail f B s x)) :=
    hf.comp (shift_m _ _ measurable_const measurable_snd)
  exact (Pilot.Parameters.out (stepPilot P B s n) hu measurable_snd.fst).prodMk
    (Pilot.Parameters.out (stepPilot P B s n) hv measurable_snd.snd)

/-- The concrete prefix and suffix estimators implement the two
independent pilot draws and difference used in the path sensor. -/
theorem paired {B s h n r C : ℝ} {f : Space d → ℝ} {P : Sampler d}
    (H : Segment B s h n) (hn : 24 ≤ n) (hf : IsObserved B ξ f)
    (hξ : ξ ≤ 1) (hr : 1 ≤ r) (hC : 0 ≤ C) (hP : ExactOn P 1 ξ r C)
    (x : Space d) :
    Reports (sensor (pairExecution H hn hf hξ hr hC hP) x) (outputs P B s h n f x) := by
  exact ⟨outputs_meas P B s h n hf.1 x,
    fun z => pair_value H hn hf hξ hr hC hP x z.1 z.2,rfl⟩

end GaussianTilts.Step.Full
