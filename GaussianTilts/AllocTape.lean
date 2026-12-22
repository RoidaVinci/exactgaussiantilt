module

public import GaussianTilts.AllocAccepted

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Allocation

/-! A single experiment. All probability measures here are independent of the
oracle. Their sole parameter from the allocation argument is the moment index k. -/

variable {Z F R : Type*} [MeasurableSpace Z] [MeasurableSpace F] [MeasurableSpace R]
  {μ : Measure F} {ν : Measure R} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {k : ℕ}

abbrev Draw (R F : Type*) := Σ j : ℕ, R × (Slot j → F)
abbrev Tape (R F : Type*) := Draw R F × ℝ

theorem draw_mk_measurable (j : ℕ) :
    Measurable (Sigma.mk (β := fun j : ℕ => R × (Slot j → F)) j) := by
  intro s hs
  exact MeasurableSpace.measurableSet_iInf.mp hs j

theorem measurable_draw {A : Type*} [MeasurableSpace A] {f : Draw R F → A}
    (hf : ∀ j, Measurable fun p => f ⟨j,p⟩) : Measurable f := by
  intro s hs
  exact MeasurableSpace.measurableSet_iInf.mpr fun j => hf j hs

def drawLaw (ν : Measure R) (μ : Measure F) (k : ℕ) : Measure (Draw R F) :=
  Measure.sum fun j => ENNReal.ofReal (levelProb k j) •
    (ν.prod (iid μ j)).map (Sigma.mk j)

theorem drawLaw_probability (ν : Measure R) (μ : Measure F) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hk : 0 < k) : IsProbabilityMeasure (drawLaw ν μ k) := by
  constructor
  rw [drawLaw, Measure.sum_apply _ MeasurableSet.univ]
  simp only [smul_apply,Measure.map_apply (draw_mk_measurable _) MeasurableSet.univ,
    Set.preimage_univ, measure_univ,smul_eq_mul,mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => (levelProb_pos hk j).le)
    (levelProb_hasSum hk).summable, (levelProb_hasSum hk).tsum_eq, ENNReal.ofReal_one]

omit [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] in
theorem drawLaw_lintegral {f : Draw R F → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ d, f d ∂drawLaw ν μ k) =
      ∑' j, ENNReal.ofReal (levelProb k j) *
        ∫⁻ p, f ⟨j,p⟩ ∂ν.prod (iid μ j) := by
  rw [drawLaw, lintegral_sum_measure]
  simp_rw [lintegral_smul_measure,smul_eq_mul,lintegral_map hf (draw_mk_measurable _)]

def unitUniform := (volume : Measure ℝ).restrict (Set.Ioc 0 1)

instance uniform_probability : IsProbabilityMeasure unitUniform := by
  constructor
  simp [unitUniform]

theorem uniform_pass {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) :
    unitUniform (Set.Ioc 0 p) = ENNReal.ofReal p := by
  rw [unitUniform, Measure.restrict_apply measurableSet_Ioc,
    Set.inter_eq_self_of_subset_left (Set.Ioc_subset_Ioc_right hp.2),
    Real.volume_Ioc, sub_zero]

def tapeLaw (ν : Measure R) (μ : Measure F) (k : ℕ) : Measure (Tape R F) :=
  (drawLaw ν μ k).prod unitUniform

theorem tapeLaw_probability (ν : Measure R) (μ : Measure F) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hk : 0 < k) : IsProbabilityMeasure (tapeLaw ν μ k) := by
  have := drawLaw_probability ν μ hk
  unfold tapeLaw
  infer_instance

namespace Operations
variable (M : Operations Z F R)

def candidate (d : Draw R F) := M.state d.2.1
def potentialPass (k : ℕ) (d : Draw R F) := M.pass k d.1 (M.exposed d.2.1) d.2.2

def passRate (k : ℕ) (d : Draw R F) :=
  M.ok.indicator (fun w => M.pass k d.1 (M.exposed w) d.2.2) d.2.1

def event (k : ℕ) : Set (Tape R F) := {p | p.2 ∈ Set.Ioc 0 (M.passRate k p.1)}
def output (p : Tape R F) := M.candidate p.1

/-- The forward work counts all n_j slots, even the overwritten one. Failure
stops immediately. On success two additional calls suffice to compute T. -/
def fillWork (z : Z) (j : ℕ) (u : Slot j → F) :=
  ∑ i : Slot j, M.forwardWork z (u i)

def drawWork (d : Draw R F) := M.reverseWork d.2.1 +
  M.ok.indicator (fun w => 2 + M.fillWork (M.state w) d.1 d.2.2) d.2.1

def work (p : Tape R F) := M.drawWork p.1

theorem candidate_measurable : Measurable M.candidate :=
  measurable_draw fun _ => M.measurableState.comp measurable_fst

theorem output_measurable : Measurable M.output :=
  M.candidate_measurable.comp measurable_fst

theorem potentialPass_measurable (k : ℕ) : Measurable (M.potentialPass k) := by
  refine measurable_draw fun j => ?_
  exact measurable_curry_left (M.pass_measurable k j) M.measurableExposed

theorem passRate_measurable (k : ℕ) : Measurable (M.passRate k) := by
  have hs : MeasurableSet {d : Draw R F | d.2.1 ∈ M.ok} :=
    M.measurableOK.preimage (measurable_draw (f := fun d : Draw R F => d.2.1)
      fun _ => measurable_fst)
  have he : M.passRate k = {d : Draw R F | d.2.1 ∈ M.ok}.indicator (M.potentialPass k) := by
    ext d
    simp [passRate,potentialPass,Set.indicator]
  rw [he]
  exact (M.potentialPass_measurable k).indicator hs

theorem passRate_mem (hk : 0 < k) (d : Draw R F) : M.passRate k d ∈ Set.Icc (0:ℝ) 1 := by
  unfold passRate
  by_cases hd : d.2.1 ∈ M.ok
  · rw [Set.indicator_of_mem hd]
    exact M.pass_mem hk (p := M.exposed d.2.1) (M.scorePos _ hd) _
  · rw [Set.indicator_of_notMem hd]
    exact ⟨le_rfl,zero_le_one⟩

theorem event_measurable (k : ℕ) : MeasurableSet (M.event k) :=
  (measurableSet_lt measurable_const measurable_snd).inter
    (measurableSet_le measurable_snd ((M.passRate_measurable k).comp measurable_fst))

theorem fillWork_measurable (j : ℕ) :
    Measurable (Function.uncurry (fun z => M.fillWork z j)) := by
  change Measurable fun p : Z × (Slot j → F) => ∑ i, M.forwardWork p.1 (p.2 i)
  refine Finset.measurable_sum _ fun i _ => ?_
  exact measurable_curry_comp M.measurableForwardWork measurable_fst
    ((measurable_pi_apply i).comp measurable_snd)

theorem drawWork_measurable : Measurable M.drawWork := by
  refine measurable_draw fun j => ?_
  have hf : Measurable fun d : R × (Slot j → F) => 2 + M.fillWork (M.state d.1) j d.2 :=
    measurable_const.add (measurable_curry_left (M.fillWork_measurable j) M.measurableState)
  have he : (fun p => M.drawWork ⟨j,p⟩) =
      fun d : R × (Slot j → F) => M.reverseWork d.1 +
        (Prod.fst ⁻¹' M.ok).indicator
          (fun p : R × (Slot j → F) => 2 + M.fillWork (M.state p.1) j p.2) d := by
    ext d
    by_cases hd : d.1 ∈ M.ok
    · have hd' : d ∈ Prod.fst ⁻¹' M.ok := hd
      simp [drawWork,hd,hd']
    · have hd' : d ∉ Prod.fst ⁻¹' M.ok := hd
      simp [drawWork,hd,hd']
  rw [he]
  exact (M.measurableReverseWork.comp measurable_fst).add
    (hf.indicator (M.measurableOK.preimage measurable_fst))

theorem work_measurable : Measurable M.work := M.drawWork_measurable.comp measurable_fst

end Operations

end GaussianTilts.Allocation
