module

public import GaussianTilts.PaperRoutineProof
public import GaussianTilts.ProgramAllocation

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Paper

namespace AllocationBridge

variable {Q Ω X : Type} [MeasurableSpace Q] [MeasurableSpace Ω] [MeasurableSpace X]
  (p : Program Q Ω X)

/-- Converting a program to a transcript algorithm only uses the fixed tape law. -/
def algorithm [StandardBorelSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] :
    Algorithm Q X where
  Ω := Ω
  μ := μ
  action := (Routine.ofProgram p).action
  valid := (Routine.ofProgram p).valid

variable [Nonempty Q] (f : Q → ℝ) (N : Ω → ℕ)

private def stop (t : Ω) (i : ℕ) := p.view f i t ∈ Set.range Sum.inr ∨ N t = i

private theorem stops (t : Ω) : ∃ i, stop p f N t i := ⟨N t, Or.inr rfl⟩

open Classical in
/-- The bound N makes this definition total on exceptional tapes. It does
not appear in the algorithm. On every valid tape this is the first report. -/
private def paid (t : Ω) := Nat.find (stops p f N t)

private theorem paid_le (t : Ω) : paid p f N t ≤ N t := by
  classical
  exact Nat.find_min' (stops p f N t) (Or.inr rfl)

private theorem paid_measurable (hf : Measurable f) (hN : Measurable N) :
    Measurable (paid p f N) := by
  classical
  exact measurable_find (stops p f N) fun i =>
    (measurableSet_range_inr.preimage (p.view_measurable hf i)).union
      (measurableSet_eq_fun hN measurable_const)

variable {p f N}

private theorem paid_eq {t : Ω} {x : X} {k : ℕ} (h : p.Runs f t x k) (hk : k ≤ N t) :
    paid p f N t = k := by
  classical
  obtain ⟨hq,hd⟩ := h.checked
  refine (Nat.find_eq_iff (stops p f N t)).mpr ⟨Or.inl ⟨(k,x),hd.symm⟩,?_⟩
  intro i hi hs
  rcases hs with ⟨v,hv⟩ | hc
  · obtain ⟨q,hq⟩ := hq i hi
    exact Sum.inr_ne_inl (hv.trans hq.symm)
  · omega

theorem solves [StandardBorelSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {r : ℝ} {b : ℝ≥0∞} {y : Ω → X} {good : Measure X → Prop}
    (_hr : 0 < r) (hf : Measurable f) (hy : Measurable y) (hN : Measurable N)
    (h : ∀ᵐ t ∂μ, p.RunsLE f t (y t) (N t))
    (hg : good (μ.map y)) (hb : Allocation.queryCost μ N r ≤ b) :
    (algorithm p μ).Solves f r b good := by
  refine ⟨y,paid p f N,hy,paid_measurable p f N hf hN,?_,hg,?_⟩
  · filter_upwards [h] with t ht
    obtain ⟨k,hk,hrun⟩ := ht
    exact (paid_eq hrun hk).symm ▸ (Routine.ofProgram_runs hrun)
  · exact (Allocation.queryCost_mono μ (paid_le p f N) r).trans hb

end AllocationBridge

end GaussianTilts.Paper
