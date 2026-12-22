module

public import GaussianTilts.Normal

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts

/-- Scaled tail integral after substituting z = h + t/h. -/
def millsKernel (h t : ℝ) := Real.exp (-t - (h⁻¹*t)^2/2)
def millsIntegral (h : ℝ) := ∫ t in Set.Ioi 0, millsKernel h t

theorem millsIntegral_tendsto : Tendsto millsIntegral atTop (𝓝 1) := by
  rw [← integral_exp_neg_Ioi_zero]
  refine tendsto_integral_filter_of_dominated_convergence (F := millsKernel)
    (fun t => Real.exp (-t)) ?_ ?_ (integrableOn_exp_neg_Ioi 0) ?_
  · exact Eventually.of_forall fun h => Measurable.aestronglyMeasurable (by
      unfold millsKernel
      fun_prop)
  · exact Eventually.of_forall fun h => Eventually.of_forall fun t => by
      rw [millsKernel, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
      exact sub_le_self _ (by positivity)
  · refine Eventually.of_forall fun t => ?_
    have ht : Tendsto (fun h : ℝ => -t - (h⁻¹*t)^2/2) atTop (𝓝 (-t)) := by
      simpa using ((tendsto_const_nhds (x := -t)).sub
        (((tendsto_inv_atTop_zero (𝕜 := ℝ)).mul_const t).pow 2 |>.div_const 2))
    exact ht.rexp

theorem translated_tail (h : ℝ) :
    tail h = ∫ z in Set.Ioi 0, gaussianPDFReal (-h) 1 z := by
  have he : seedLaw.map (fun z => z - h) = gaussianReal (-h) 1 := by
    rw [gaussianReal_map_sub_const, zero_sub]
  rw [← gaussian_real_density, ← he, measureReal_def, Measure.map_apply
    (show Measurable (fun z : ℝ => z - h) by fun_prop) measurableSet_Ioi]
  simp [tail, measureReal_def, Set.preimage, Set.Ioi, sub_pos]

theorem mills_identity {h : ℝ} (hh : 0 < h) :
    h * tail h = (Real.sqrt (2*π))⁻¹ * Real.exp (-(h^2)/2) * millsIntegral h := by
  have he : (∫ t in Set.Ioi 0, gaussianPDFReal (-h) 1 (h⁻¹*t)) = h * tail h := by
    rw [integral_comp_mul_left_Ioi _ _ (inv_pos.mpr hh), mul_zero, inv_inv,
      smul_eq_mul, translated_tail]
  rw [← he, millsIntegral, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, millsKernel, mul_assoc,
    ← Real.exp_add]
  congr 2
  field_simp
  ring

theorem mills_limit :
    Tendsto (fun h : ℝ => h * tail h * Real.exp (h^2/2)) atTop
      (𝓝 ((Real.sqrt (2*π))⁻¹)) := by
  have ht := millsIntegral_tendsto.const_mul ((Real.sqrt (2*π))⁻¹)
  rw [mul_one] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with h hh
  rw [mills_identity hh, mul_right_comm _ (millsIntegral h), mul_assoc _ _ (Real.exp _),
    ← Real.exp_add, show -(h^2)/2 + h^2/2 = 0 by ring, Real.exp_zero, mul_one]

/-- Parameter x in the critical window is positive. -/
def critical (x L : ℝ) := L/2 - Real.log x / L

theorem critical_atTop (x : ℝ) : Tendsto (critical x) atTop atTop := by
  have ht : Tendsto (fun L : ℝ => Real.log x / L) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  unfold critical
  simpa only [id, sub_eq_add_neg] using
    (tendsto_id.atTop_div_const (by norm_num : (0:ℝ) < 2)).atTop_add ht.neg

theorem complement_critical_atTop (x : ℝ) :
    Tendsto (fun L : ℝ => L - critical x L) atTop atTop := by
  have ht : Tendsto (fun L : ℝ => Real.log x / L) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have h := (tendsto_id.atTop_div_const (by norm_num : (0:ℝ) < 2)).atTop_add ht
  exact h.congr (fun L => by simp only [id, critical]; ring)

theorem capMass_critical {x : ℝ} (hx : 0 < x) :
    Tendsto (fun L => capMass L (critical x L)) atTop (𝓝 x) := by
  have ht := (Phi_tendsto.comp (complement_critical_atTop x)).const_mul x
  rw [mul_one] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with L hL
  simp only [Function.comp_apply, capMass]
  rw [show L^2/2 - L * critical x L = Real.log x from by
    unfold critical
    field_simp
    ring, Real.exp_log hx]

theorem capZ_critical {x : ℝ} (hx : 0 < x) :
    Tendsto (fun L => capZ L (critical x L)) atTop (𝓝 (1+x)) :=
  (Phi_tendsto.comp (critical_atTop x)).add (capMass_critical hx)

theorem fraction_critical {x : ℝ} (hx : 0 < x) :
    Tendsto (fun L => capFraction L (critical x L)) atTop (𝓝 (x/(1+x))) :=
  (capMass_critical hx).div (capZ_critical hx) (by positivity)

theorem critical_ratio (x : ℝ) :
    Tendsto (fun L => L / critical x L) atTop (𝓝 2) := by
  have ht : Tendsto (fun L : ℝ => Real.log x / L / L) atTop (𝓝 0) :=
    (tendsto_const_nhds.div_atTop tendsto_id).div_atTop tendsto_id
  have h := ((tendsto_const_nhds (x := (1:ℝ)/2)).sub ht).inv₀ (by norm_num)
  norm_num at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with L hL
  rw [← inv_div]
  unfold critical
  field_simp

theorem critical_loss {x : ℝ} (hx : 0 < x) :
    Tendsto (fun L => Real.exp (L^2/8 - (critical x L)^2/2)) atTop (𝓝 (Real.sqrt x)) := by
  have ht : Tendsto (fun L : ℝ => Real.log x / L) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have h := ((tendsto_const_nhds (x := Real.log x / 2)).sub
    ((ht.pow 2).div_const 2)).rexp
  rw [zero_pow (by norm_num : 2 ≠ 0), zero_div, sub_zero, Real.exp_half,
    Real.exp_log hx] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with L hL
  congr 1
  unfold critical
  field_simp
  ring

theorem critical_constant {x : ℝ} (hx : 0 < x) :
    2 * (Real.sqrt (2*π))⁻¹ * Real.sqrt x = Real.sqrt (2*x/π) := by
  rw [← Real.sqrt_sq (by positivity : (0:ℝ) ≤ 2), ← Real.sqrt_inv,
    ← Real.sqrt_mul (sq_nonneg _), ← Real.sqrt_mul (by positivity)]
  congr 1
  have := Real.pi_pos
  field_simp
  ring

/-- The polynomial prefactor is retained in this limit. -/
theorem critical_tail_limit {x : ℝ} (hx : 0 < x) :
    Tendsto (fun L => rate L * tail (critical x L)) atTop (𝓝 (Real.sqrt (2*x/π))) := by
  rw [← critical_constant hx]
  refine (((critical_ratio x).mul (mills_limit.comp (critical_atTop x))).mul
    (critical_loss hx)).congr' ?_
  filter_upwards [(critical_atTop x).eventually (eventually_gt_atTop 0)] with L hL
  simp only [Function.comp_apply, rate]
  rw [mul_assoc, mul_assoc, ← Real.exp_add, show (critical x L)^2/2 +
    (L^2/8 - (critical x L)^2/2) = L^2/8 by ring]
  field_simp

end GaussianTilts
