module

public import GaussianTilts.Additional
public import GaussianTilts.PaperResultsProof
public import GaussianTilts.PaperTransportProof

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal
noncomputable section
namespace GaussianTilts.Paper

theorem rate_log_limit {c : ℝ} (hc : 0 < c) :
    Tendsto (fun L : ℝ => Real.log (c * L * Real.exp (L^2/8)) / L^2)
      atTop (𝓝 (1/8)) := by
  have hl : Tendsto (fun L : ℝ => Real.log L / L^2) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      tendsto_inv_atTop_zero ?_ ?_
    · filter_upwards [eventually_ge_atTop (1:ℝ)] with L hL
      exact div_nonneg (Real.log_nonneg hL) (sq_nonneg L)
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with L hL
      calc
        _ ≤ L / L^2 := div_le_div_of_nonneg_right
          (by linarith [Real.log_le_sub_one_of_pos hL]) (sq_nonneg _)
        _ = L⁻¹ := by field_simp
  have hk : Tendsto (fun L : ℝ => Real.log c / L^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
  have he := (hk.add hl).add_const (1/8)
  rw [add_zero, zero_add] at he
  refine he.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with L hL
  rw [Real.log_mul (mul_pos hc hL).ne' (Real.exp_pos _).ne', Real.log_exp,
    Real.log_mul hc.ne' hL.ne']
  field_simp

/-- Sharp order including the logarithmic limit for every fixed
tolerance below one and every fixed moment order at least one. -/
theorem order : OrderClaim := by
  obtain ⟨hl,hu,hc⟩ := theorem1
  refine ⟨?_,?_,hc,?_⟩
  · intro ε he he'
    obtain ⟨c,hc,h⟩ := hl ε he he'
    refine ⟨c/2,by positivity,?_⟩
    filter_upwards [h,eventually_ge_atTop (1:ℝ)] with L hb hL
    exact le_trans (ENNReal.ofReal_mono (mul_le_mul_of_nonneg_right
      (by nlinarith : c/2*(1+L) ≤ c*L) (Real.exp_pos _).le)) hb
  · intro r hr
    obtain ⟨_,D,_,hD,_,h⟩ := hu r hr
    exact ⟨D,hD,h⟩
  · intro ε r he he' hr
    obtain ⟨c,hc',h⟩ := hl ε he he'
    obtain ⟨C,_,hC,_,H,_⟩ := hu r hr
    have hb : ∀ᶠ L : ℝ in atTop, 0 < L ∧
        ENNReal.ofReal (c*L*Real.exp (L^2/8)) ≤ sampling ε r L ∧
        sampling ε r L ≤ ENNReal.ofReal (C*L*Real.exp (L^2/8)) := by
      filter_upwards [h,H,eventually_gt_atTop (0:ℝ)] with L h₁ h₂ hL
      obtain ⟨h₃,h₄⟩ := hc ε r L he hr hL.le
      exact ⟨hL,h₁.trans h₃,h₄.trans h₂⟩
    have hfin : ∀ᶠ L : ℝ in atTop, 0 < sampling ε r L ∧ sampling ε r L < ⊤ := by
      filter_upwards [hb] with L hh
      obtain ⟨hL,h₁,h₂⟩ := hh
      exact ⟨lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (by positivity)) h₁,
        h₂.trans_lt ENNReal.ofReal_lt_top⟩
    refine ⟨hfin,tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (rate_log_limit hc') (rate_log_limit hC) ?_ ?_⟩
    · filter_upwards [hb,hfin] with L hh hf
      obtain ⟨hL,h₁,_⟩ := hh
      refine div_le_div_of_nonneg_right (Real.log_le_log (by positivity) ?_) (sq_nonneg _)
      simpa only [ENNReal.toReal_ofReal (by positivity : 0 ≤ c*L*Real.exp (L^2/8))]
        using ENNReal.toReal_mono hf.2.ne h₁
    · filter_upwards [hb,hfin] with L hh hf
      obtain ⟨hL,_,h₂⟩ := hh
      refine div_le_div_of_nonneg_right
        (Real.log_le_log (ENNReal.toReal_pos hf.1.ne' hf.2.ne) ?_) (sq_nonneg _)
      simpa only [ENNReal.toReal_ofReal (by positivity : 0 ≤ C*L*Real.exp (L^2/8))]
        using ENNReal.toReal_mono ENNReal.ofReal_ne_top h₂

theorem Lip.observed_zero {d : ℕ} {L : ℝ} {f : E d → ℝ} (h : Lip L f) (hL : 0 ≤ L) :
    Observed (L^2) 0 f := by
  refine ⟨((lip_iff hL).mp h).measurable,f,?_,by simp⟩
  rwa [Real.sqrt_sq hL]

theorem mixture_estimate : MixtureClaim := by
  obtain ⟨⟨D,hD,H⟩,h,_⟩ := theorem7
  obtain ⟨C,hC,K⟩ := h 0 le_rfl
  refine ⟨⟨D,hD,?_⟩,⟨C,hC,?_⟩⟩
  · intro d L f hL hf
    exact H d L 0 f hL le_rfl zero_le_one (hf.observed_zero (by linarith))
  · intro d L f hL hf
    exact K d L 0 0 f hL le_rfl zero_le_one (hf.observed_zero (by linarith)) (by simp)

end GaussianTilts.Paper
