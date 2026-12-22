module
public import GaussianTilts.BalancedEconomyTotal
public import GaussianTilts.PoolSampler

@[expose] public section

/-! Exact unit-tilt sampling with a common finite second moment. The dimension-independent mean bound obtained with the rational schedule is 162.72. -/

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal BigOperators
noncomputable section
namespace GaussianTilts.Paper.Balanced.Wrapper

open Arc

variable {d : ℕ} {f : E d → ℝ}

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 650000

theorem unit_16272 (rearrange : Ehrhard) (comparison : Pinelis)
    (contract : Caffarelli) (ls : Gross) :
    ∃ C ≥ (0:ℝ), ∀ d : ℕ, 0 < d →
      ∃ A : Algorithm (Query d) (E d), ∀ f, Lip 1 f → Paid A f 162.72 C := by
  obtain ⟨C,hC,h⟩ := sampler Economy.plan Economy.valid fixedBudget
  refine ⟨C,hC,fun d hd => ?_⟩
  let := forward_probability hd
  let := reverse_probability hd
  let := forward_standard d
  let := reverse_standard d
  obtain ⟨A,hA⟩ := h d (Forward d) (Reverse d) (forwardLaw d) (reverseLaw d) (primitives d)
  refine ⟨A,fun f hl => ?_⟩
  obtain ⟨y,N,hy,hN,ht,he,h₁,h₂⟩ :=
    hA f hl _ (implemented hd rearrange comparison hl)
      (within rearrange contract ls hd hl rfl)
  exact ⟨y,N,hy,hN,ht,he,h₁.trans (ENNReal.ofReal_mono Economy.cost_upper),h₂⟩

theorem theorem2 (rearrange : Ehrhard) (comparison : Pinelis)
    (contract : Caffarelli) (ls : Gross) : Explicit := by
  obtain ⟨C,hC,h⟩ := unit_16272 rearrange comparison contract ls
  exact ⟨scales.2,162.72,C,by norm_num,by norm_num,hC,h⟩

end GaussianTilts.Paper.Balanced.Wrapper
