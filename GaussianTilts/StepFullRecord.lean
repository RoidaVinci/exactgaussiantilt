module

public import GaussianTilts.StepJointLaw
public import GaussianTilts.LocalCompleteLaw

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace Classical
noncomputable section
set_option synthInstance.maxSize 4096
namespace GaussianTilts.Step.Full

variable {d m : ℕ} {Ω β T : Type} [MeasurableSpace Ω] [MeasurableSpace β] [MeasurableSpace T]
  {μ : Measure Ω} {ν : Measure β} {ρ : Measure T}
  {D : Local.Source d β T} {l l₀ : Space d → β → ℝ} {δ ξ : ℝ}

/-! The augmented state of a short step. The ordered array retains every
Gaussian and every pilot seed, including the seed of the trigger, even
when an estimate is inaccurate. The local component is a dummy exactly
when the first slot did not request it. The successful reverse record is
a function of the actual unconditioned mixture tape. -/

abbrev Record (d : ℕ) (Ω : Type) (m : ℕ) (β : Type) :=
  Batch d Ω m × (Unit ⊕ Local.Full.Record d β)

abbrev Input (d : ℕ) (Ω : Type) (m : ℕ) (T : Type) :=
  Batch d Ω m × Local.ForwardTape d T

abbrev Back (d : ℕ) (Ω : Type) (m : ℕ) (T : Type) :=
  BackTape d Ω m (Local.ForwardTape d T) (Local.ReverseTape d T)

abbrev Rare (d : ℕ) (Ω : Type) (m : ℕ) (T : Type) :=
  LocalTape d Ω m (Local.ReverseTape d T)

def bonus (l : Space d → β → ℝ) (δ : ℝ) : Record d Ω m β → ℝ :=
  fun z => Sum.elim (fun _ => 0) (Local.Full.value l δ) z.2

def state (z : Record d Ω m β) := (z.1 none).1

def complete (z : Local.Full.Record d β × Fill d Ω m) : Record d Ω m β :=
  (Sensor.completed (Local.Full.pair z.1).1 z.2,.inr z.1)

def rare (D : Local.Source d β T) (l : Space d → β → ℝ) (δ : ℝ)
    (z : Rare d Ω m T) := complete (Local.Full.reverse D l δ z.1,z.2)

theorem bonus_meas (hl : Measurable (Function.uncurry l)) (δ : ℝ) :
    Measurable (bonus (Ω := Ω) (m := m) l δ) :=
  (measurable_const.sumElim (Local.Full.value_measurable hl δ)).comp measurable_snd

theorem state_meas : Measurable (state (d := d) (Ω := Ω) (m := m) (β := β)) :=
  ((measurable_pi_apply none).comp measurable_fst).fst

theorem complete_meas :
    Measurable (complete (d := d) (Ω := Ω) (m := m) (β := β)) :=
  (Sensor.completed_meas.comp ((Local.Full.pair_measurable.comp measurable_fst).fst.prodMk
    measurable_snd)).prodMk (measurable_inr.comp measurable_fst)

theorem rare_meas (D : Local.Source d β T) (hl : Measurable (Function.uncurry l)) (δ : ℝ) :
    Measurable (rare (Ω := Ω) (m := m) D l δ) :=
  complete_meas.comp (((Local.Full.reverse_measurable D hl δ).comp measurable_fst).prodMk
    measurable_snd)

variable (p : Sensor d Ω)

def score (l : Space d → β → ℝ) (δ n : ℝ) (z : Record d Ω m β) :=
  p.R z.1 + kappa n * bonus l δ z

def trigger : Set (Record d Ω m β) := {z | z.1 none ∈ p.request}

def forward (D : Local.Source d β T) (l : Space d → β → ℝ) (δ : ℝ)
    (z : Input d Ω m T) : Record d Ω m β :=
  (z.1, if z.1 none ∈ p.request then .inr (Local.Full.forward D l δ ((z.1 none).1,z.2))
    else .inl ())

def reference (D : Local.Source d β T) (l : Space d → β → ℝ) (δ : ℝ)
    (μ : Measure Ω) (m : ℕ) (ρ : Measure T) :=
  (joint d μ m (Local.forwardLaw d ρ)).map (forward p D l δ)

def central (D : Local.Source d β T) (l : Space d → β → ℝ) (δ : ℝ)
    (z : CentralTape d Ω m (Local.ForwardTape d T)) :=
  forward p D l δ (p.selected z.1,z.2)

def keep (D : Local.Source d β T) (l : Space d → β → ℝ) (δ : ℝ) :
    Set (Rare d Ω m T) :=
  {z | z.1 ∈ D.reverseOK l δ ∧ rare D l δ z ∈ trigger p}

def expose (D : Local.Source d β T) (l : Space d → β → ℝ) (δ : ℝ) :
    Back d Ω m T → Record d Ω m β :=
  Sum.elim (central p D l δ) (rare D l δ)

def good (D : Local.Source d β T) (l : Space d → β → ℝ) (δ : ℝ) :
    Set (Back d Ω m T) :=
  {z | Sum.elim (fun _ => True) (fun t => t ∈ keep p D l δ) z}

def result (D : Local.Source d β T) (l : Space d → β → ℝ) (δ : ℝ)
    (z : Back d Ω m T) : Unit ⊕ Record d Ω m β :=
  if z ∈ good p D l δ then .inr (expose p D l δ z) else .inl ()

theorem score_meas (hl : Measurable (Function.uncurry l)) (δ n : ℝ) :
    Measurable (score (m := m) p l δ n) :=
  (p.R_meas.comp measurable_fst).add (measurable_const.mul (bonus_meas hl δ))

theorem trigger_meas : MeasurableSet (trigger (m := m) (β := β) p) :=
  p.request_meas.preimage ((measurable_pi_apply none).comp measurable_fst)

theorem forward_meas (D : Local.Source d β T) (hl : Measurable (Function.uncurry l)) (δ : ℝ) :
    Measurable (forward (m := m) p D l δ) := by
  have hw : Measurable (fun z : Input d Ω m T => z.1 none) :=
    (measurable_pi_apply none).comp measurable_fst
  exact measurable_fst.prodMk (Measurable.ite (hw p.request_meas)
    (measurable_inr.comp ((Local.Full.forward_measurable D hl δ).comp
      (hw.fst.prodMk measurable_snd))) measurable_const)

theorem central_meas (D : Local.Source d β T) (hl : Measurable (Function.uncurry l)) (δ : ℝ) :
    Measurable (central (m := m) p D l δ) :=
  (forward_meas p D hl δ).comp ((p.selected_meas.comp measurable_fst).prodMk measurable_snd)

theorem keep_meas (D : Local.Source d β T) (hl : Measurable (Function.uncurry l)) (δ : ℝ) :
    MeasurableSet (keep (m := m) p D l δ) :=
  (measurable_fst (D.reverseOK_measurable hl δ)).inter ((rare_meas D hl δ) (trigger_meas p))

theorem expose_meas (D : Local.Source d β T) (hl : Measurable (Function.uncurry l)) (δ : ℝ) :
    Measurable (expose (m := m) p D l δ) :=
  (central_meas p D hl δ).sumElim (rare_meas D hl δ)

theorem good_meas (D : Local.Source d β T) (hl : Measurable (Function.uncurry l)) (δ : ℝ) :
    MeasurableSet (good (m := m) p D l δ) :=
  measurableSet_sum_iff.mpr ⟨MeasurableSet.univ,keep_meas p D hl δ⟩

theorem result_meas (D : Local.Source d β T) (hl : Measurable (Function.uncurry l)) (δ : ℝ) :
    Measurable (result (m := m) p D l δ) :=
  Measurable.ite (good_meas p D hl δ) (measurable_inr.comp (expose_meas p D hl δ))
    measurable_const

end GaussianTilts.Step.Full
