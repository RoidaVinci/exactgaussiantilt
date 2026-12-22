module
public import GaussianTilts.BalancedChecks
public import GaussianTilts.BalancedMark

@[expose] public section

/-! The marked work is bounded independently of the dyadic schedule and of the ambient dimension. -/

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal BigOperators
noncomputable section
namespace GaussianTilts.Paper.Balanced.Wrapper

open Arc

variable {d : ℕ} {f : E d → ℝ}

set_option synthInstance.maxSize 4096

theorem mean_mark (rearrange : Ehrhard) (contract : Caffarelli) (ls : Gross)
    (hd : 0 < d) (hl : Lip 1 f) :
    (values (lip_one hl).continuous.measurable).markCharge f (forwardLaw d) (reverseLaw d) 1 ≤
      ENNReal.ofReal 50.59 := by
  refine (mark_bound rearrange contract ls hd hl (checks rearrange contract ls hd hl)
    (Or.inl rfl)).trans ?_
  rw [splitFactor,ite_eq_left rfl,one_mul,directBudget,ite_eq_left rfl,reserve,ite_eq_left rfl,
    pow_one,← ENNReal.ofReal_ofNat (n := 48)]
  simp (disch := positivity) only [← ENNReal.ofReal_add,← ENNReal.ofReal_mul]
  exact ENNReal.ofReal_mono (by norm_num)

theorem second_mark (rearrange : Ehrhard) (contract : Caffarelli) (ls : Gross)
    (hd : 0 < d) (hl : Lip 1 f) :
    (values (lip_one hl).continuous.measurable).markCharge f (forwardLaw d) (reverseLaw d) 2 ≤
      ENNReal.ofReal 12000 := by
  refine (mark_bound rearrange contract ls hd hl (checks rearrange contract ls hd hl)
    (Or.inr rfl)).trans ?_
  have h : (2:ℕ) ≠ 1 := by decide
  simp only [splitFactor,directBudget,reserve,ite_eq_right h,
    ← ENNReal.ofReal_ofNat (n := 48),← ENNReal.ofReal_ofNat (n := 2)]
  simp (disch := positivity) only [← ENNReal.ofReal_add,← ENNReal.ofReal_mul,
    ← ENNReal.ofReal_pow]
  exact ENNReal.ofReal_mono (by norm_num)

end GaussianTilts.Paper.Balanced.Wrapper
