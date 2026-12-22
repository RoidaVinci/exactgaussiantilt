module

public import GaussianTilts.NormalizerCost

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Normalizer

/-! The oriented normalizer, with one common absolute constant. The stronger
separate estimates (loss 7, second moment exp 2 and mass exp(−6)) are
available individually and may be used in the path assembly. -/

open Allocation

def bound := Real.exp 6
theorem bound_ge : 7 ≤ bound := by unfold bound; linarith [Real.add_one_le_exp 6]

variable {d : ℕ} {U : Sampler d} {f : Space d → ℝ} {B D ξ r : ℝ}

theorem oriented_array (h : Assumptions U B ξ r D f) :
    let M := ops U B h.observed.1 bound
    let P := baseLaw U B f
    let μ := forwardLaw B
    let ν := reverseLaw B
    IsProbabilityMeasure P ∧
    M.K = 1 ∧
    M.ReverseLaw P μ ν ∧
    M.LogLower P μ ∧
    (routines U B).Exec f M P μ ν ∧
    Measurable (A B) ∧
    (∀ a, M.T a = Real.exp (logZ f + logZ (-f) - A B a - bound)) ∧
    (∀ a, logZ f + logZ (-f) - A B a - bound ≤ ∫ u, Real.log (M.S a u) ∂μ) ∧
    (∫ p, M.S p.1 p.2 ^ 2 ∂P.prod μ) ≤ bound ∧
    1 / bound ≤ (∫ a, Real.exp (logZ f + logZ (-f) - A B a) ∂P) ∧
    (∀ a, queryCost μ (M.forwardWork a) r ≤ ENNReal.ofReal (costConstant D * scale B)) ∧
    queryCost ν M.reverseWork r ≤ ENNReal.ofReal (costConstant D * scale B) ∧
    M.replayCost ν μ r ≤ ENNReal.ofReal (costConstant D * scale B) := by
  refine ⟨baseLaw_probability U B h.observed.1,rfl,ops_reverse _ _ _ _,
    h.log_lower bound_ge,h.exec _,A_measurable _,?_,?_,?_,?_,
    h.forward_cost _,h.reverse_cost _,h.replay_cost _⟩
  · intro a
    rw [← C_one]
    rfl
  · intro a
    rw [← C_one]
    exact (sub_le_sub_left bound_ge _).trans (h.log_score a).2
  · exact (ops_second U B h.observed.1 bound).trans (Real.exp_le_exp.mpr (by norm_num))
  · rw [← C_one,bound,one_div,← Real.exp_neg]
    exact h.exp_lower

end GaussianTilts.Normalizer
