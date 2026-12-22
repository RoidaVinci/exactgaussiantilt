module

public import GaussianTilts.FixedRadiusSpec
public import GaussianTilts.LocalExponential
public import GaussianTilts.Cutoff

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Fixed

private theorem mean_gap (d : ℕ) :
    √d ≤ (∫ x, ‖x‖ ∂gaussian d) + 1 := by
  have lip : IsInput 1 (fun x : Space d => ‖x‖) := by
    simpa only [IsInput, Real.toNNReal_one] using (lipschitzWith_one_norm (E := Space d))
  have hi := (IsGaussian.memLp_id (gaussian d) 2 (by norm_num)).norm
  simp only [id_eq] at hi
  have hv : Var[fun x => ‖x‖; gaussian d] ≤ 1 := by
    rw [variance_eq_integral hi.aemeasurable]
    exact Local.subgaussian_second (by fun_prop) (gaussian_subgaussian_one lip)
  rw [variance_eq_sub hi] at hv
  simp only [Pi.pow_apply, norm_sq_mean] at hv
  have hn : 0 ≤ ∫ x, ‖x‖ ∂gaussian d := integral_nonneg fun _ => norm_nonneg _
  exact Real.sqrt_le_iff.mpr ⟨by positivity, by linarith⟩

theorem err_pos (L : ℝ) : 0 < err L := by
  unfold err
  positivity

/-- Gaussian concentration for the radius, centred at √d uniformly in d. -/
theorem exception (d : ℕ) {L : ℝ} (hL : 1 ≤ L) :
    (gaussian d).real (badRadius d (12*L)) ≤ err L := by
  let m := ∫ x, ‖x‖ ∂gaussian d
  have lip : IsInput 1 (fun x : Space d => ‖x‖) := by
    simpa only [IsInput, Real.toNNReal_one] using (lipschitzWith_one_norm (E := Space d))
  have h := gaussian_subgaussian_one lip
  have h₁ : m ≤ √d := Local.norm_mean_le d
  have h₂ : √d ≤ m+1 := mean_gap d
  have hsub : badRadius d (12*L) ⊆ {x : Space d | 4*L ≤ ‖x‖ - m} ∪
      {x : Space d | 4*L ≤ -(‖x‖ - m)} := by
    intro x hx
    change 12*L ≤ |‖x‖-√d| at hx
    rcases le_abs.mp hx with hpos|hneg
    · exact Or.inl (by change 4*L ≤ ‖x‖-m; linarith)
    · exact Or.inr (by change 4*L ≤ -(‖x‖-m); linarith)
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
  have h₀ : 0 ≤ 4*L := by linarith
  rw [err, two_mul]
  simpa only [NNReal.coe_one, mul_one, Pi.neg_apply, m] using
    add_le_add (h.measure_ge_le h₀) (h.neg.measure_ge_le h₀)

end GaussianTilts.Fixed
