module

public import GaussianTilts.MissPairBound

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Set Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Miss

variable {d n : ℕ} {u s : ℝ} {v : Fin n → Space d}

def orthant (v : Fin n → Space d) (u : ℝ) :=
  {x | ∀ i, project (v i) x ≤ u}

theorem orthant_ms (v : Fin n → Space d) (u : ℝ) : MeasurableSet (orthant v u) := by
  simp only [orthant,ofPred_forall]
  exact MeasurableSet.iInter fun i =>
    measurableSet_le (project_continuous _).measurable measurable_const

theorem Phi_atBot : Tendsto Phi atBot (𝓝 0) := by
  rw [show Phi = cdf seedLaw from (funext (cdf_eq_real seedLaw)).symm]
  exact tendsto_cdf_atBot _

theorem level_limit (w x : Space d) (h : project w x ≠ u) :
    Tendsto (fun m : ℝ => Phi (level w u m⁻¹ x)) atTop
      (𝓝 (if project w x ≤ u then 1 else 0)) := by
  have hm : Tendsto (fun m : ℝ => mag m⁻¹) atTop (𝓝 1) := by
    simpa [Function.comp_def,mag] using ((mag_deriv 0).continuousAt.tendsto.comp tendsto_inv_atTop_zero)
  have ht : Tendsto (fun m : ℝ => mag m⁻¹*u - project w x) atTop
      (𝓝 (u-project w x)) := by simpa using (hm.mul_const u).sub_const (project w x)
  simp only [level,div_inv_eq_mul]
  rcases lt_or_gt_of_ne h with hx|hx
  · rw [ite_eq_left hx.le]
    exact Phi_tendsto.comp (ht.pos_mul_atTop (sub_pos.mpr hx) tendsto_id)
  · rw [ite_eq_right (not_le.mpr hx)]
    exact Phi_atBot.comp (ht.neg_mul_atTop (sub_neg.mpr hx) tendsto_id)

theorem box_limit (x : Space d) (h : ∀ i, project (v i) x ≠ u) :
    Tendsto (fun m : ℝ => box v u m⁻¹ Finset.univ x) atTop
      (𝓝 ((orthant v u).indicator (1 : Space d → ℝ) x)) := by
  have ht := tendsto_finsetProd Finset.univ
    (f := fun i (m : ℝ) => Phi (level (v i) u m⁻¹ x))
    (a := fun i => if project (v i) x ≤ u then 1 else 0)
    (fun i _ => level_limit (v i) x (h i))
  have he : (∏ i, if project (v i) x ≤ u then (1:ℝ) else 0) =
      (orthant v u).indicator (1 : Space d → ℝ) x := by
    by_cases hx : x ∈ orthant v u
    · rw [indicator_of_mem hx]
      change ∀ i, project (v i) x ≤ u at hx
      simp [hx]
    · rw [indicator_of_notMem hx]
      change ¬∀ i, project (v i) x ≤ u at hx
      obtain ⟨i,hi⟩ := not_forall.mp hx
      exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)
  rw [← he]
  exact ht

theorem smooth_limit (hv : ∀ i, ‖v i‖ = 1) (u : ℝ) :
    Tendsto (fun m : ℝ => smooth v u m⁻¹) atTop (𝓝 ((gaussian d).real (orthant v u))) := by
  have : NullSingletonClass seedLaw := nullSingletonClass_gaussianReal one_ne_zero
  have ha : ∀ᵐ x ∂gaussian d, ∀ i, project (v i) x ≠ u := by
    refine ae_all_iff.mpr fun i => ?_
    have hp : MeasurePreserving (project (v i)) (gaussian d) seedLaw :=
      ⟨(project_continuous _).measurable,project_map (hv i)⟩
    exact hp.quasiMeasurePreserving.ae (seedLaw.ae_ne u)
  rw [← integral_indicator_one (orthant_ms v u)]
  refine tendsto_integral_filter_of_dominated_convergence
    (F := fun m : ℝ => box v u m⁻¹ Finset.univ) (fun _ => (1:ℝ))
    (Eventually.of_forall fun _ => (box_good _ _ _ _).int.aestronglyMeasurable) ?_
    (integrable_const _) ?_
  · refine Eventually.of_forall fun m => Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs]
    exact (box_good _ _ _ _).abs_le _
  · filter_upwards [ha] with x hx
    exact box_limit x hx

theorem remove_noise (hv : ∀ i, ‖v i‖ = 1) (hu : 0 < u)
    (hl : Real.exp (-u^2) / u^2 ≤ 8*π * (tail u)^2) (hs : 0 < s) :
    smooth v u s - s*(8*π*((n:ℝ)*tail u)^2) ≤ (gaussian d).real (orthant v u) := by
  refine ge_of_tendsto (smooth_limit hv u) ?_
  filter_upwards [eventually_gt_atTop 0, tendsto_inv_atTop_zero.eventually (gt_mem_nhds hs)]
    with m hm hms
  have hp : 0 < m⁻¹ := by positivity
  have hcont : ContinuousOn (smooth v u) (Icc m⁻¹ s) := fun t ht =>
    (smooth_deriv hv u (hp.trans_le ht.1)).continuousAt.continuousWithinAt
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope (smooth v u)
    (fun t => ∑ i, ∫ x, score v u t i x ∂gaussian d) hms hcont
    (fun t ht => smooth_deriv hv u (hp.trans ht.1))
  have h := slope_bound hv (hp.trans ht.1) hu hl
  rw [he,div_le_iff₀ (sub_pos.mpr hms)] at h
  have : 0 ≤ m⁻¹ * (8 * π * ((n:ℝ) * tail u)^2) := by positivity
  linarith

end GaussianTilts.Miss
