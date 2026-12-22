module

public import GaussianTilts.GaussianLog

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts

variable {d : ℕ} {H : Space d → ℝ} {L s t : ℝ}

/-- A uniform bound on every positive-temperature interval, needed in the array
of normalizer estimates. -/
theorem gaussian_cgf_increment (hL : 0 ≤ L) (hH : IsInput L H) (hs : 0 ≤ s) (hst : s ≤ t) :
    cgf H (gaussian d) t - cgf H (gaussian d) s ≤
      (t-s)*(∫ x, H x ∂gaussian d) + (t^2-s^2)*L^2/2 := by
  let m := ∫ x, H x ∂gaussian d
  let F := fun u => u*m + u^2*L^2/2 - cgf H (gaussian d) u
  let D := fun u => m + u*L^2 - deriv (cgf H (gaussian d)) u
  have hd : ∀ u, HasDerivAt F (D u) u := by
    intro u
    have he := (((hasDerivAt_id' u).mul_const m).add
      ((((hasDerivAt_id' u).pow 2).mul_const (L^2)).div_const 2)).sub
        (analyticAt_cgf (hH.exp_interior u)).differentiableAt.hasDerivAt
    convert! he using 1
    unfold D
    norm_num
    ring
  have hn : ∀ u ∈ interior (Set.Icc s t), 0 ≤ D u := by
    rw [interior_Icc]
    intro u hu
    have h := gaussian_log_derivative hL hH (hs.trans hu.1.le)
    unfold D m
    linarith
  have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
    (f := F) (f' := D) (fun u _ => (hd u).continuousAt.continuousWithinAt)
    (fun u _ => (hd u).hasDerivWithinAt) hn
  have h := hmono (Set.left_mem_Icc.mpr hst) (Set.right_mem_Icc.mpr hst) hst
  unfold F m at h
  linarith

theorem gaussian_cgf_nonneg (hL : 0 ≤ L) (hH : IsInput L H) (hs : 0 ≤ s) :
    cgf H (gaussian d) s ≤ s * (∫ x, H x ∂gaussian d) + L^2*s^2/2 := by
  have h := gaussian_cgf_increment hL hH le_rfl hs
  rw [cgf_zero] at h
  linarith

theorem gaussian_cgf_upper (hL : 0 ≤ L) (hH : IsInput L H) (s : ℝ) :
    cgf H (gaussian d) s ≤ s * (∫ x, H x ∂gaussian d) + L^2*s^2/2 := by
  rcases le_total 0 s with hs|hs
  · exact gaussian_cgf_nonneg hL hH hs
  have hn : IsInput L (-H) := LipschitzWith.neg hH
  have h := gaussian_cgf_nonneg hL hn (neg_nonneg.mpr hs)
  simpa [cgf,mgf,Pi.neg_def,integral_neg] using h

/-- Gaussian concentration with the optimal variance proxy. -/
theorem gaussian_subgaussian (hL : 0 ≤ L) (hH : IsInput L H) :
    HasSubgaussianMGF (fun x => H x - ∫ y, H y ∂gaussian d)
      (L^2).toNNReal (gaussian d) := by
  let m := ∫ y, H y ∂gaussian d
  have he (t : ℝ) : (fun x => Real.exp (t * (H x - m))) =
      (fun x => Real.exp (t * H x) / Real.exp (t*m)) := by
    funext x
    rw [mul_sub, Real.exp_sub]
  refine ⟨fun t => ?_, fun t => ?_⟩
  · rw [he t]
    exact (hH.const_mul t).integrable_exp.div_const _
  · rw [mgf, he t, integral_div, Real.coe_toNNReal _ (sq_nonneg _),
      div_le_iff₀ (Real.exp_pos _), ← Real.exp_add]
    change mgf H (gaussian d) t ≤ _
    rw [← Real.log_le_iff_le_exp (mgf_pos (hH.const_mul t).integrable_exp), add_comm]
    exact gaussian_cgf_upper hL hH t

theorem gaussian_subgaussian_one (h : IsInput 1 H) :
    HasSubgaussianMGF (fun x => H x - ∫ y, H y ∂gaussian d) 1 (gaussian d) := by
  simpa using gaussian_subgaussian zero_le_one h

end GaussianTilts
