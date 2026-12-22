module

public import GaussianTilts.Statements

@[expose] public section

open MeasureTheory Real
open scoped ENNReal
noncomputable section
namespace GaussianTilts.Paper

/-- The scale W in Appendix T.2 for moment orders that can grow with L. -/
def growingScale (L r : ℝ) : ℝ :=
  ((1+L)*Real.exp (L^2/8)) * √r * Real.exp ((Real.log r)^2/(2*L^2))

/-- In a common dimension every exact policy has a hard input. The
threshold and tail probability refer to its actual query count. -/
def GrowingTailClaim : Prop :=
  ∀ (L : ℝ) (k : ℕ), 4 ≤ L → 1 ≤ k → (k:ℝ) ≤ Real.exp (L^2/2) →
    ∃ d : ℕ, 0 < d ∧ ∀ A : Algorithm (E d) (E d),
      (∀ f, Lip L f → A.Solves f 1 ⊤ (Exact f)) →
      ∃ f, Lip L f ∧ ∀ (y : A.Ω → E d) (N : A.Ω → ℕ),
        Measurable y → Measurable N →
        (∀ᵐ t ∂A.μ, A.EndsAt f t (y t) (N t)) →
        Real.exp (-(15*Real.log 2)*k) <
          A.μ.real {t | (1/(2:ℝ)^17)*growingScale L k < (N t:ℝ)}

/-- Appendix T.2, p. 52. The bound is uniform in the real order r. -/
def GrowingMomentClaim : Prop :=
  ∀ L r : ℝ, 4 ≤ L → 1 ≤ r → r ≤ Real.exp (L^2/2) →
    ENNReal.ofReal ((1/(2:ℝ)^33)*growingScale L r) ≤ sampling 0 r L

end GaussianTilts.Paper
