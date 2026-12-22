module

public import GaussianTilts.UnitBound
public import GaussianTilts.Lower

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section

namespace GaussianTilts.Pilot

/-! Minimax log-normalizer estimation. The upper estimate holds for
arbitrary positive accuracy and failure parameters. For each fixed
failure probability below one half, the lower bound gives matching order. -/

variable {d : ℕ} {L τ α τ' α' c C : ℝ}

theorem pilot_estimates {Q : Estimator d} (h : PilotOn (d := d) Q (L^2) 0 τ' α' 1 C)
    (hτ : τ' ≤ τ) (hα : α' ≤ α) : Estimates Q L τ α := by
  intro f hf
  obtain ⟨ht,he,_⟩ := h f (hf.observed le_rfl le_rfl)
  exact ⟨ht,((sub_le_sub_left hα 1).trans he).trans
    (measureReal_mono fun _ hx => hx.trans hτ)⟩

theorem estimation_upper (hp : PilotBound 1 c C) (hc : 0 < c) (hτ : 0 < τ)
    (hα : 0 < α) (L : ℝ) :
    estimationCost τ α L ≤ ENNReal.ofReal
      (C * pilotScale (L^2) (min τ 1) (min α (1/4))) := by
  refine iSup_le fun d => ?_
  obtain ⟨Q,hQ⟩ := hp (d+1) (L^2) 0 (min τ 1) (min α (1/4)) (sq_nonneg _)
    le_rfl (by unfold tolerance; positivity) (lt_min hτ zero_lt_one) (min_le_right _ _)
    (lt_min hα (by norm_num)) (min_le_right _ _)
  refine iInf_le_of_le Q (iInf_le_of_le
    (pilot_estimates hQ (min_le_left _ _) (min_le_left _ _)) ?_)
  exact iSup_le fun f => iSup_le fun hf => (hQ f (hf.observed le_rfl le_rfl)).2.2

theorem estimation_lower (hτ : 0 < τ) (hα : α < 1/2) :
    ∃ c > 0, ∀ᶠ L : ℝ in atTop, ENNReal.ofReal (c * rate L) ≤ estimationCost τ α L := by
  let b := (1-2*α) * Real.sqrt (π / (2*(Real.exp (2*τ)-1)))
  have hb : 0 < b := by
    have he : 0 < Real.exp (2*τ)-1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))
    exact mul_pos (by linarith) (by positivity)
  have hx := (ENNReal.ofReal_lt_ofReal_iff hb).mpr (half_lt_self hb)
  refine ⟨b/2,by positivity,?_⟩
  filter_upwards [eventually_lt_of_lt_liminf (hx.trans_le (estimation_liminf hτ α)),
    eventually_gt_atTop (0:ℝ)] with L h hL
  rw [ENNReal.ofReal_mul (by positivity)]
  exact (ENNReal.le_div_iff_mul_le
    (Or.inl (ENNReal.ofReal_pos.mpr (rate_pos hL)).ne') (Or.inl ENNReal.ofReal_ne_top)).mp h.le

theorem estimation_order (hu : UnitSampler.UnitCompiler) (hτ : 0 < τ)
    (hα : 0 < α) (hα' : α < 1/2) :
    ∃ c D : ℝ, 0 < c ∧ 0 < D ∧ ∀ᶠ L : ℝ in atTop,
      ENNReal.ofReal (c * rate L) ≤ estimationCost τ α L ∧
      estimationCost τ α L ≤ ENNReal.ofReal (D * rate L) := by
  obtain ⟨c,hc,hl⟩ := estimation_lower hτ hα'
  obtain ⟨c',C,hc',hC,hp⟩ := UnitSampler.pilot_of_compiler hu (le_refl 1)
  let t := min τ 1
  let a := min α (1/4)
  have ht := lt_min hτ zero_lt_one
  have ha := lt_min hα (by norm_num : (0:ℝ) < 1/4)
  let D := C * t⁻¹^2 * Real.log (2/t) * Real.log (1/a)
  have hD : 0 < D := by
    have ht' : 0 < Real.log (2/t) := lt_of_lt_of_le (by norm_num)
      (half_le_log_tol ht (min_le_right _ _))
    have ha' : 0 < Real.log (1/a) := lt_of_lt_of_le (by norm_num)
      (half_le_log_conf ha (min_le_right _ _))
    unfold D
    positivity
  refine ⟨c,2*D,hc,by positivity,?_⟩
  filter_upwards [hl,eventually_ge_atTop (1:ℝ)] with L h₁ h₂
  refine ⟨h₁,(estimation_upper hp hc' hτ hα L).trans (ENNReal.ofReal_mono ?_)⟩
  calc
    _ = D * scale (L^2) := by unfold D t a pilotScale; ring
    _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left (scale_sq_le h₂) hD.le]

end GaussianTilts.Pilot
