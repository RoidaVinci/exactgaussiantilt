module
public import GaussianTilts.BalancedImplemented
public import GaussianTilts.BalancedComparison

@[expose] public section

/-! Conditioning on the fresh independent Gaussian columns for one fixed mark. -/

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal BigOperators
noncomputable section
namespace GaussianTilts.Paper.Balanced.Wrapper

open Arc

variable {d : ℕ} {f : E d → ℝ}

open Classical
set_option maxHeartbeats 800000

abbrev panel (d i : ℕ) := Columns d (halfCount fast i)

def rawAverage (i : ℕ) (W : Forward d → Pool d → panel d i → Pattern i → ℝ)
    (t : Forward d) (z : Pool d) :=
  ∫ V, 𝔼 ε, W t z V ε ∂stdGaussian (panel d i)

theorem marginal_column {i : ℕ} {G : Scene d → ℝ}
    {W : Forward d → Pool d → panel d i → Pattern i → ℝ}
    (h : ∀ t z V w ε, G (restored t i ε (z,V,w)) = W t z V ε)
    (t : Forward d)
    (hi : Integrable (fun p : Raw d i × Pattern i => G (restored t i p.2 p.1))
      ((seed d (halfCount fast i)).prod (fair (Pattern i)))) :
    (∫ p : Raw d i × Pattern i, G (restored t i p.2 p.1)
      ∂(seed d (halfCount fast i)).prod (fair (Pattern i))) =
        ∫ z, rawAverage i W t z ∂poolLaw d := by
  rw [integral_prod _ hi,integral_prod _ hi.integral_prod_left]
  refine integral_congr_ae ?_
  filter_upwards [hi.integral_prod_left.prod_right_ae] with z hz
  rw [integral_prod _ hz]
  refine integral_congr_ae (Filter.Eventually.of_forall fun V => ?_)
  simp only [fair_expect,h,integral_const,probReal_univ,one_smul]

theorem scene_to_column (hd : 0 < d) {i : ℕ} {G : Scene d → ℝ}
    {W : Forward d → Pool d → panel d i → Pattern i → ℝ}
    (hi : Integrable G (sceneLaw d))
    (h : ∀ t z V w ε, G (restored t i ε (z,V,w)) = W t z V ε) :
    (∫ x, G x ∂sceneLaw d) =
      ∫ t, (∫ z, rawAverage i W t z ∂poolLaw d) ∂forwardLaw d := by
  let := forward_probability hd
  have hp := rebuildScene_law hd i
  have hj := hp.integrable_comp_of_integrable hi
  have he : (∫ x, (G ∘ rebuildScene i) x ∂markedLaw d i) = ∫ x, G x ∂sceneLaw d := by
    have hm : AEStronglyMeasurable G ((markedLaw d i).map (rebuildScene i)) := by rw [hp.map_eq]; exact hi.aestronglyMeasurable
    simp only [Function.comp_apply]
    rw [← integral_map hp.measurable.aemeasurable hm, hp.map_eq]
  rw [← he,integral_prod _ hj]
  exact integral_congr_ae (hj.prod_right_ae.mono fun t ht => marginal_column h t ht)

theorem raw_const_le (hd : 0 < d) {i : ℕ} {G : Scene d → ℝ}
    {W : Forward d → Pool d → panel d i → Pattern i → ℝ} {c : ℝ}
    (hi : Integrable G (sceneLaw d))
    (h : ∀ t z V w ε, G (restored t i ε (z,V,w)) = W t z V ε)
    (h₀ : ∀ t z V ε, 0 ≤ W t z V ε)
    (h₁ : ∀ t z, rawAverage i W t z ≤ c) :
    (∫ x, G x ∂sceneLaw d) ≤ c := by
  let := forward_probability hd
  rw [scene_to_column hd hi h]
  have hn (t) (z) : 0 ≤ rawAverage i W t z :=
    integral_nonneg fun V => Finset.expect_nonneg fun ε _ => h₀ t z V ε
  refine le_trans (integral_mono_of_nonneg (Filter.Eventually.of_forall fun t =>
    integral_nonneg (hn t)) (integrable_const (μ := forwardLaw d) c) (Filter.Eventually.of_forall fun t => ?_)) ?_
  · simpa using integral_mono_of_nonneg (Filter.Eventually.of_forall (hn t)) (integrable_const (μ := poolLaw d) c)
      (Filter.Eventually.of_forall (h₁ t))
  · simp

end GaussianTilts.Paper.Balanced.Wrapper
