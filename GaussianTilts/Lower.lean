module

public import GaussianTilts.Proposition3

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts

/-! Unconditional lower bounds for the two minimax problems. -/

variable {x ε τ α : ℝ}

theorem rate_atTop : Tendsto rate atTop atTop := by
  apply tendsto_atTop_mono' _ (f₁ := id) _ tendsto_id
  filter_upwards [eventually_ge_atTop 0] with L hL
  exact le_mul_of_one_le_right hL (Real.one_le_exp (by positivity))

def gain (x ε : ℝ) := (x/(1+x) - ε) / Real.sqrt (2*x/π)
def sampleFloor (x ε L : ℝ) :=
  (capFraction L (critical x L) - ε) / tail (critical x L) - 1

theorem sampleFloor_le (_hx : 0 < x) (ε : ℝ) :
    ∀ᶠ L : ℝ in atTop, ENNReal.ofReal (sampleFloor x ε L) ≤ complexity ε 1 L := by
  filter_upwards [eventually_gt_atTop 0, (critical_atTop x).eventually
    (eventually_gt_atTop 0)] with L hL hh
  rw [sampleFloor, ENNReal.ofReal_sub _ zero_le_one, ENNReal.ofReal_one, tsub_le_iff_right]
  exact proposition3 hL hh ε

theorem sampleFloor_limit (hx : 0 < x) (ε : ℝ) :
    Tendsto (fun L => sampleFloor x ε L / rate L) atTop (𝓝 (gain x ε)) := by
  have ht := (((fraction_critical hx).sub_const ε).div
    (critical_tail_limit hx) (by positivity)).sub
    ((tendsto_const_nhds (x := (1:ℝ))).div_atTop rate_atTop)
  rw [sub_zero] at ht
  refine ht.congr ?_
  intro L
  rw [sampleFloor, sub_div, div_div, mul_comm (tail _), Pi.div_apply]

theorem liminf_of_floor {G : ℝ → ℝ≥0∞} {f : ℝ → ℝ} {a : ℝ}
    (h : ∀ᶠ L in atTop, ENNReal.ofReal (f L) ≤ G L)
    (ht : Tendsto (fun L => f L / rate L) atTop (𝓝 a)) :
    ENNReal.ofReal a ≤ liminf (fun L => G L / ENNReal.ofReal (rate L)) atTop := by
  rw [← (ENNReal.tendsto_ofReal ht).liminf_eq]
  refine liminf_le_liminf ?_
  filter_upwards [h, eventually_gt_atTop 0] with L hL hpos
  rw [ENNReal.ofReal_div_of_pos (rate_pos hpos)]
  exact ENNReal.div_le_div_right hL _

/-- The entire one-parameter family of leading lower constants. -/
theorem sampling_liminf (hx : 0 < x) (ε : ℝ) :
    ENNReal.ofReal (gain x ε) ≤
      liminf (fun L => complexity ε 1 L / ENNReal.ofReal (rate L)) atTop :=
  liminf_of_floor (sampleFloor_le hx ε) (sampleFloor_limit hx ε)

theorem exact_liminf :
    ENNReal.ofReal (Real.sqrt (2*π) / 4) ≤
      liminf (fun L => complexity 0 1 L / ENNReal.ofReal (rate L)) atTop := by
  have he : gain 1 0 = Real.sqrt (2*π)/4 := by
    rw [gain, mul_one, Real.sqrt_div (by norm_num), Real.sqrt_mul (by norm_num)]
    have hp := Real.pi_pos
    have h2 : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
    field_simp
    nlinarith [congrArg (fun t => t * Real.sqrt π) h2]
  rw [← he]
  exact sampling_liminf zero_lt_one 0

theorem lower_for_gain (hx : 0 < x) (he : ε < x/(1+x)) : LowerOrder ε := by
  have hp : 0 < gain x ε := div_pos (sub_pos.mpr he) (by positivity)
  refine ⟨gain x ε / 2, by positivity, ?_⟩
  filter_upwards [eventually_gt_atTop 0, sampleFloor_le hx ε,
    (sampleFloor_limit hx ε).eventually_const_lt (half_lt_self hp)] with L hL hle hl
  exact (ENNReal.ofReal_mono ((lt_div_iff₀ (rate_pos hL)).mp hl).le).trans hle

/-- Lower half of Theorem 1 for every fixed TV tolerance below one. -/
theorem sampling_lower (ε : ℝ) (_hε : 0 ≤ ε) (he : ε < 1) : LowerOrder ε := by
  have h : 0 < 1 - ε := sub_pos.mpr he
  apply lower_for_gain (x := 1 / (1-ε)) (by positivity)
  rw [lt_div_iff₀ (by positivity)]
  field_simp
  nlinarith [sq_pos_of_pos h]

theorem estimation_liminf_at (hτ : 0 < τ) (hx : Real.exp (2*τ)-1 < x) (α : ℝ) :
    ENNReal.ofReal ((1-2*α) / Real.sqrt (2*x/π)) ≤
      liminf (fun L => estimationCost τ α L / ENNReal.ofReal (rate L)) atTop := by
  have hp : 0 < x := by linarith [Real.one_lt_exp_iff.mpr (by positivity : 0 < 2*τ)]
  apply liminf_of_floor (f := fun L => (1-2*α)/tail (critical x L))
  · filter_upwards [eventually_gt_atTop 0, (critical_atTop x).eventually
      (eventually_gt_atTop 0), (capZ_critical hp).eventually_const_lt
      (by linarith : Real.exp (2*τ) < 1+x)] with L hL hh hz
    exact estimation_cap_bound hL hh hz α
  · refine ((tendsto_const_nhds (x := 1-2*α)).div (critical_tail_limit hp)
      (by positivity)).congr ?_
    intro L
    rw [div_div, mul_comm (tail _), Pi.div_apply]

/-- Explicit lower constant for log-normalizer estimation. -/
theorem estimation_liminf (hτ : 0 < τ) (α : ℝ) :
    ENNReal.ofReal ((1-2*α) * Real.sqrt (π / (2*(Real.exp (2*τ)-1)))) ≤
      liminf (fun L => estimationCost τ α L / ENNReal.ofReal (rate L)) atTop := by
  let b := Real.exp (2*τ)-1
  have hb : 0 < b := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))
  have ht : ContinuousAt (fun x : ℝ => (1-2*α) / Real.sqrt (2*x/π)) b := by
    fun_prop (disch := positivity)
  have h := ENNReal.tendsto_ofReal
    (ht.continuousWithinAt (s := Set.Ioi b)).tendsto
  rw [show π / (2*(Real.exp (2*τ)-1)) = (2*b/π)⁻¹ from (inv_div ..).symm,
    Real.sqrt_inv, ← div_eq_mul_inv]
  refine le_of_tendsto h ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact estimation_liminf_at hτ hx α

/-- The only remaining premise in the sharp order statement is the upper bound. -/
theorem sharpOrder_of_robust (hu : RobustTheorem) : SharpOrder :=
  sharpOrder_of_lower_robust sampling_lower hu

end GaussianTilts
