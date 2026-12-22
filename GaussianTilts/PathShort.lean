module

public import GaussianTilts.PathTerminal

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section

namespace GaussianTilts.Path

/-- One short increment using an exact sampler for the residual budget.
The constants precede all dimensions and budgets, including the bound D
for the recursive procedure. -/
def Short : Prop :=
  ∀ r D₀ : ℝ, 1 ≤ r → 0 ≤ D₀ →
    ∃ (A : ℝ) (nMin : ℕ), 1 ≤ A ∧ 24 ≤ nMin ∧
      ∀ {d : ℕ} {B s h ξ D : ℝ} {n : ℕ} {U P : Sampler d},
        0 < d → Segment B s h n → nMin ≤ n → 0 ≤ ξ → ξ ≤ 1 →
        ξ ≤ Local.tol d (1/√(n:ℝ)) → ξ ≤ 1/(n:ℝ)^2 → 0 ≤ D →
        ExactOn U 1 ξ r D₀ → ExactOn P (B-s-h) ξ r D →
        Available d B ξ r s (s+h) (A/(n:ℝ)^2)
          (A*(n:ℝ)^10*scale (B-s) +
            A*Real.exp (-(√(n:ℝ))/(256*r)) * (1+D*scale B))

end GaussianTilts.Path
