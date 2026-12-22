module
public import GaussianTilts.BalancedRoute

public import Mathlib.Probability.Kernel.Representation

@[expose] public section

/-! The auxiliary seed is uniform. Conditional on the entire vector of paid responses, the selected word has the exact likelihood density against the fair law. -/

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal BigOperators
noncomputable section
namespace GaussianTilts.Paper.Balanced.Wrapper

open Arc

variable {d : ℕ} {f : E d → ℝ}

variable {n : ℕ}

def signKernel (n : ℕ) (l : ℝ) : Kernel (E (2*n)) (Word n) where
  toFun v := (fair (Word n)).withDensity (fun ε => ENNReal.ofReal (likelihood ε l v))
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    simp only [withDensity_apply _ hs]
    change Measurable (fun v => ∫⁻ ε, ENNReal.ofReal (likelihood ε l v) ∂(fair (Word n)).restrict s)
    have ht : Measurable (fun p : E (2*n) × Word n => likelihood p.2 l p.1) := by
      apply measurable_from_prod_countable_left
      intro ε
      simp only [likelihood,normalizer,statistic,Fintype.expect_eq_sum_div_card]
      fun_prop
    exact ht.ennreal_ofReal.lintegral_prod_right'

theorem signMass (n : ℕ) (l : ℝ) (v : E (2*n)) :
    (∫⁻ ε, ENNReal.ofReal (likelihood ε l v) ∂fair (Word n)) = 1 := by
  have hi : Integrable (fun ε => likelihood ε l v) (fair (Word n)) := by
    refine (integrable_const (count n)).mono'
      (measurable_of_countable _).aestronglyMeasurable (Eventually.of_forall fun ε => ?_)
    rw [Real.norm_of_nonneg (likelihood_pos _ _ _).le]
    exact likelihood_le _ _ _
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun ε =>
    (likelihood_pos _ _ _).le),fair_expect, likelihood_mean,ENNReal.ofReal_one]

instance signs_probability (n : ℕ) (l : ℝ) : IsMarkovKernel (signKernel n l) := by
  refine ⟨fun v => ⟨?_⟩⟩
  change (fair (Word n)).withDensity (fun ε => ENNReal.ofReal (likelihood ε l v)) Set.univ = _
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,signMass]

def selectSign (n : ℕ) (l : ℝ) : E (2*n) → unitInterval → Word n :=
  (signKernel n l).exists_measurable_map_eq_unitInterval.choose

theorem selectSign_meas (n : ℕ) (l : ℝ) :
    Measurable (Function.uncurry (selectSign n l)) :=
  (signKernel n l).exists_measurable_map_eq_unitInterval.choose_spec.1

theorem selectSign_law (l : ℝ) (v : E (2*n)) (G : Word n → ℝ≥0∞) :
    (∫⁻ u : unitInterval, G (selectSign n l v u)) =
      ∫⁻ ε, ENNReal.ofReal (likelihood ε l v) * G ε ∂fair (Word n) := by
  have he : (volume : Measure unitInterval).map (selectSign n l v) = signKernel n l v :=
    (signKernel n l).exists_measurable_map_eq_unitInterval.choose_spec.2 v
  have hm : Measurable (selectSign n l v) :=
    (selectSign_meas n l).comp (measurable_const.prodMk measurable_id)
  rw [← lintegral_map (measurable_of_countable G) hm,he]
  exact lintegral_withDensity_eq_lintegral_mul _ (measurable_of_countable _) (measurable_of_countable G)

end GaussianTilts.Paper.Balanced.Wrapper
