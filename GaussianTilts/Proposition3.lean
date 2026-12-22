module

public import GaussianTilts.Cutoff
public import GaussianTilts.Mills

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts

variable {L h t M a ε τ α : ℝ}

theorem exists_cap_dimension (ht : t < h) (a M : ℝ) :
    ∃ n : ℕ, t*(Real.sqrt (↑(n+1 : ℕ)) + a + M) ≤
      h*(Real.sqrt (↑(n+1 : ℕ)) - a) := by
  let K := (t*(a+M) + h*a) / (h-t)
  obtain ⟨n,hn⟩ := exists_nat_gt (K^2)
  have hbound : K ≤ Real.sqrt (↑(n+1 : ℕ)) :=
    (le_abs_self _).trans (Real.abs_le_sqrt (by push_cast; linarith))
  have hlt := (div_le_iff₀ (sub_pos.mpr ht)).mp hbound
  exact ⟨n, by linarith⟩

theorem radialError_nonneg (a : ℝ) : 0 ≤ radialError a :=
  div_nonneg radialVariance_nonneg (sq_nonneg _)

theorem finite_cap_bound (hL : 0 < L) (ht : 0 < t) (hh : t < h)
    (ha : 0 < a) (hM : 0 ≤ M) (hz : 0 < massLower L h M a) :
    ENNReal.ofReal (((1 - (Phi h + radialError a) / massLower L h M a) - ε) /
      (tail t + radialError a)) ≤ complexity ε 1 L + 1 := by
  obtain ⟨n,hR⟩ := exists_cap_dimension hh a M
  let R := Real.sqrt (↑(n+1 : ℕ)) + a + M
  refine hidden_sampling_bound (ν := gaussian (n+1))
    (hiddenCap_measurable _ h R) (add_pos_of_pos_of_nonneg (tail_pos t) (radialError_nonneg a))
    (cap_query_bound (Nat.succ_pos n) (ht.trans hh) ht ha hR) ?_
  filter_upwards [norm_unitDir_ae (Nat.succ_pos n)] with g hg
  exact ⟨capPotential L h R (unitDir g), cap_lipschitz hL.le hg,
    fun _ hz' => cap_vanishes hz',
    cap_probability_lower (Nat.succ_pos n) hL.le hg ha hM le_rfl hz⟩

theorem finite_estimation_bound (hL : 0 < L) (ht : 0 < t) (hh : t < h)
    (ha : 0 < a) (M : ℝ) (hz : Real.exp (2*τ) < massLower L h M a) :
    ENNReal.ofReal ((1-2*α) / (tail t + radialError a)) ≤ estimationCost τ α L := by
  obtain ⟨n,hR⟩ := exists_cap_dimension hh a M
  let R := Real.sqrt (↑(n+1 : ℕ)) + a + M
  refine hidden_estimation_bound (ν := gaussian (n+1))
    (hiddenCap_measurable _ h R) (add_pos_of_pos_of_nonneg (tail_pos t) (radialError_nonneg a))
    (cap_query_bound (Nat.succ_pos n) (ht.trans hh) ht ha hR) ?_
  filter_upwards [norm_unitDir_ae (Nat.succ_pos n)] with g hg
  refine ⟨capPotential L h R (unitDir g), cap_lipschitz hL.le hg, fun _ hz' => cap_vanishes hz', ?_⟩
  have hI := (cap_lipschitz (h := h) (R := R) hL.le hg).integrable_exp
  exact (Real.lt_log_iff_exp_lt (integral_exp_pos hI)).mpr
    (hz.trans_le (mass_lower (Nat.succ_pos n) hL.le hg ha le_rfl))

/- We can choose the dimension separately for every real M. The radial buffer
a = exp(LM) goes to infinity fast enough to make both truncation errors vanish. -/
theorem radial_error_limit (hL : 0 < L) :
    Tendsto (fun M => radialError (Real.exp (L*M))) atTop (𝓝 0) := by
  have he : Tendsto (fun M => Real.exp (L*M)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hL)
  exact tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp he)

theorem mass_lower_limit (hL : 0 < L) (h : ℝ) :
    Tendsto (fun M => massLower L h M (Real.exp (L*M))) atTop (𝓝 (capZ L h)) := by
  have he : Tendsto (fun M => Real.exp (L*M)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hL)
  have h₁ : Tendsto (fun M => radialError (Real.exp (L*M)) * Real.exp (L*M)) atTop (𝓝 0) := by
    refine ((tendsto_const_nhds (x := radialVariance)).div_atTop he).congr ?_
    intro M
    unfold radialError
    field_simp
  have h₂ : Tendsto (fun M => Real.exp (-(L*M)) * capZ (2*L) h) atTop (𝓝 0) := by
    simp_rw [Real.exp_neg]
    simpa using (tendsto_inv_atTop_zero.comp he).mul_const (capZ (2*L) h)
  have ht := ((tendsto_const_nhds (x := capZ L h)).sub h₁).sub h₂
  rw [sub_zero, sub_zero] at ht
  exact ht

theorem trial_threshold_limit (h : ℝ) :
    Tendsto (fun M : ℝ => h - M⁻¹) atTop (𝓝 h) := by
  simpa using ((tendsto_const_nhds (x := h)).sub tendsto_inv_atTop_zero)

theorem query_limit (hL : 0 < L) (h : ℝ) :
    Tendsto (fun M => tail (h-M⁻¹) + radialError (Real.exp (L*M))) atTop (𝓝 (tail h)) := by
  have ht := (tail_continuous.continuousAt.tendsto.comp
    (trial_threshold_limit h)).add (radial_error_limit hL)
  rw [add_zero] at ht
  exact ht

theorem probability_limit (hL : 0 < L) (h : ℝ) :
    Tendsto (fun M => 1 - (Phi h + radialError (Real.exp (L*M))) /
      massLower L h M (Real.exp (L*M))) atTop (𝓝 (capFraction L h)) := by
  have ht := (tendsto_const_nhds (x := (1:ℝ))).sub
    (((tendsto_const_nhds (x := Phi h)).add (radial_error_limit hL)).div
      (mass_lower_limit hL h) (capZ_pos _ _).ne')
  rw [add_zero, show 1 - Phi h / capZ L h = capFraction L h from by
    have hz := (capZ_pos L h).ne'
    unfold capFraction
    field_simp
    unfold capZ
    ring] at ht
  exact ht

/-- Proposition 6. Expansion gives the finite-height denominator Φ(h)+A. -/
theorem proposition3 (hL : 0 < L) (hh : 0 < h) (ε : ℝ) :
    ENNReal.ofReal ((capFraction L h - ε) / tail h) ≤ complexity ε 1 L + 1 := by
  have ht := ((probability_limit hL h).sub_const ε).div (query_limit hL h) (tail_pos h).ne'
  refine le_of_tendsto (ENNReal.tendsto_ofReal ht) ?_
  filter_upwards [eventually_gt_atTop 0, (trial_threshold_limit h).eventually
    (lt_mem_nhds hh), (mass_lower_limit hL h).eventually (lt_mem_nhds (capZ_pos L h))] with M hM hm hz
  exact finite_cap_bound hL hm (sub_lt_self _ (inv_pos.mpr hM)) (Real.exp_pos _) hM.le hz

/-- Log normalizer analogue. The output itself is not charged as a query. -/
theorem estimation_cap_bound (hL : 0 < L) (hh : 0 < h)
    (hz : Real.exp (2*τ) < capZ L h) (α : ℝ) :
    ENNReal.ofReal ((1-2*α) / tail h) ≤ estimationCost τ α L := by
  refine le_of_tendsto (ENNReal.tendsto_ofReal
    ((tendsto_const_nhds (x := 1-2*α)).div (query_limit hL h) (tail_pos h).ne')) ?_
  filter_upwards [eventually_gt_atTop 0, (trial_threshold_limit h).eventually
    (lt_mem_nhds hh), (mass_lower_limit hL h).eventually (lt_mem_nhds hz)] with M hM hm hZ
  exact finite_estimation_bound hL hm (sub_lt_self _ (inv_pos.mpr hM)) (Real.exp_pos _) M hZ

end GaussianTilts
