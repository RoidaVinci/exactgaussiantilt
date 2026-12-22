module

public import GaussianTilts.Statements

@[expose] public section

open Real Filter
open scoped ENNReal
noncomputable section
namespace GaussianTilts.Paper

/-- Expected cost at L = √(c log d), with the dimension fixed before
taking the infimum over scalar-query algorithms. -/
def dimensionCost (ε c : ℝ) (d : ℕ) :=
  best (d := d) (√(c * Real.log d)) 1 (fun f => TV f ε)

/-- Section 1.1 and Appendix B. The constants can depend on c and ε. -/
def DimensionOrderClaim : Prop :=
  ∀ ε c : ℝ, 0 ≤ ε → ε < 1 → 0 < c →
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ᶠ d : ℕ in atTop,
      ENNReal.ofReal (a * √(Real.log d) * (d:ℝ)^(c/8)) ≤ dimensionCost ε c d ∧
      dimensionCost ε c d ≤ ENNReal.ofReal (b * √(Real.log d) * (d:ℝ)^(c/8))

/-- A linear expected query budget works precisely below the critical
value. At equality the factor √(log d) already excludes such a budget. -/
def LinearBudgetClaim : Prop :=
  ∀ ε c : ℝ, 0 ≤ ε → ε < 1 → 0 < c →
    ((∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℕ in atTop,
       dimensionCost ε c d ≤ ENNReal.ofReal (C * d)) ↔ c < 8)

end GaussianTilts.Paper
