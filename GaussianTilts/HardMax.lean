module

public import GaussianTilts.HardBarrier

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set Metric
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Paper.Hard

/-- Quantitative continuation for this window, proved by applying
the maximum modulus principle after multiplying by an exponential.
The constants are independent of all parameters of the experiment. -/
theorem propagate {F : ℂ → ℂ} {u c : ℝ} (hc : 0 ≤ c)
    (hF : DifferentiableOn ℂ F window) (hU : ∀ z ∈ window, ‖F z‖ ≤ exp u)
    (hE : ∀ q ∈ Icc (5/2:ℝ) (7/2), ‖F q‖ ≤ exp (u - 5*c)) :
    ‖F root‖ * exp (c*(barrier root).re) ≤ exp u := by
  let H := fun z => F z * Complex.exp (c * barrier z)
  have hd : DifferentiableOn ℂ H (closure sector) := by
    have hg := (barrier_diff.mono sector_cl).const_mul (c:ℂ)
    exact (hF.mono (sector_cl.trans quadrant_window)).mul
      (Complex.differentiable_exp.comp_differentiableOn hg)
  have he (z : ℂ) : ‖H z‖ = ‖F z‖ * exp (c*(barrier z).re) := by
    unfold H
    rw [norm_mul,Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,
      sub_zero]
  rw [← he]
  refine Complex.norm_le_of_forall_mem_frontier_norm_le sector_bdd hd.diffContOnCl ?_
    (subset_closure root_sector)
  intro z hz
  rw [he]
  rcases le_or_gt (barrier z).re 0 with h|h
  · refine (mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonneg_of_nonpos hc h))).trans ?_
    exact hU _ (quadrant_window (sector_cl (frontier_subset_closure hz)))
  · obtain ⟨q,hq,rfl⟩ := (barrier_edge hz).2 h
    refine (mul_le_mul_of_nonneg_right (hE q hq) (exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith [(barrier_edge hz).1])

/-- A fixed nonzero value at the pole rules out exponential smallness
on the real interval of arbitrarily high rate. -/
theorem obstruction {v M : ℝ} (hv : 0 < v) (hM : 0 ≤ M) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n → ∀ F : ℂ → ℂ, DifferentiableOn ℂ F window →
      ‖F root‖ = v → (∀ z ∈ window, ‖F z‖ ≤ exp (M*n)) →
      (∀ q ∈ Icc (5/2:ℝ) (7/2), ‖F q‖ ≤ exp (-C*n)) → False := by
  let a := (M + |log v| + 1) / (barrier root).re
  have hp := barrier_root
  have ha : 0 < a := by unfold a; positivity
  refine ⟨5*a, by positivity, fun n hn F hF hroot hU hE => ?_⟩
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have h := propagate (c := a*n) (by positivity) hF hU (fun q hq => (hE q hq).trans <|
    exp_le_exp.mpr (by nlinarith))
  rw [hroot, ← exp_log hv, ← exp_add, exp_le_exp] at h
  have he : a*(barrier root).re = M+|log v|+1 := div_mul_cancel₀ _ hp.ne'
  nlinarith [congrArg (· * (n:ℝ)) he,mul_le_mul_of_nonneg_left hn' (abs_nonneg (log v)),
    neg_abs_le (log v)]

end GaussianTilts.Paper.Hard
