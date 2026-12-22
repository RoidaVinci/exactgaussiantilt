module

public import GaussianTilts.TransportSharpness

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section

namespace GaussianTilts.Transport

/-- Mixture transport and the Poincaré inequality.
The test class in the trace estimate is enlarged to C¹.
The coupling is independent of b. The derivative-free monotone rearrangement
used for displacement comparison covers arbitrary fixed measurable perturbations. -/
theorem theorem7 :
    (0 < traceConstant ∧
      ∀ (d : ℕ) (L ξ : ℝ) (f : Space d → ℝ), 1 ≤ L → ξ ≤ 1 → IsObserved (L^2) ξ f →
        ∃ T : Space d → Space d, Measurable T ∧ (gaussian d).map T = target f ∧
          ∀ b : ℝ, 0 ≤ b → ∀ g : Space d → ℝ, ContDiff ℝ 1 g → testBound g →
            (∫ x, (g (T x)-g x)^2 ∂gaussian d) ≤
              (traceConstant * (Real.exp (L^2/8)/L) *
                (Real.exp (-b/4) + Real.exp (-L^2/128))) *
              ∫ x, ‖fderiv ℝ g x‖^2 ∂nu f b) ∧
    (∀ A : ℝ, 0 ≤ A → 0 < gapConstant A ∧
      ∀ (d : ℕ) (L ξ b : ℝ) (f : Space d → ℝ), 1 ≤ L → ξ ≤ 1 → IsObserved (L^2) ξ f →
        |b| ≤ A → PoincareBound (mixture f b) (gapConstant A * (Real.exp (L^2/8)/L))) ∧
    (∃ c : ℝ, 0 < c ∧ ∀ L : ℝ, 1 ≤ L → ∃ f : Space 1 → ℝ, IsInput L f ∧
      ∀ D : ℝ, PoincareBound (mixture f 0) D → c * (Real.exp (L^2/8)/L) ≤ D) := by
  refine ⟨⟨traceConstant_positive, fun _ _ _ _ hL hξ hf => trace_theorem hL hξ hf⟩,
    fun A hA => ⟨gapConstant_positive _,?_⟩, mixture_sharp⟩
  intro d L ξ b f hL hξ hf hb
  refine ⟨(mul_pos (gapConstant_positive _) (gapScale_positive hL)).le, ?_⟩
  intro g hg h
  exact mixture_poincare hL hξ hf hA ((le_abs_self b).trans hb)
    (hg.of_le (by simp)) h

end GaussianTilts.Transport
