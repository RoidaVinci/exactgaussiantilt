module

public import GaussianTilts.AllocArrays

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Allocation

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : Ω → ℝ} {j : ℕ}

/-- Conditional hypotheses at one fixed state, using X = S/T. -/
structure Good (μ : Measure Ω) (X : Ω → ℝ) : Prop where
  measurable : Measurable X
  pos : ∀ t, 0 < X t
  integrable : Integrable X μ
  logInt : Integrable (fun t => Real.log (X t)) μ
  meanLog : 0 ≤ ∫ t, Real.log (X t) ∂μ

omit [IsProbabilityMeasure μ] in
theorem Good.memLp (hX : Good μ X) : MemLp (reward ∘ X) 2 μ := by
  have hm := reward_measurable.comp hX.measurable
  rw [memLp_two_iff_integrable_sq hm.aestronglyMeasurable]
  refine (hX.integrable.const_mul (expFactor 2)).mono'
    (hm.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact reward_power (by norm_num) (hX.pos t)

theorem Good.mean_reward (hX : Good μ X) : 1 ≤ ∫ t, reward (X t) ∂μ := by
  have hi := (hX.logInt.add (integrable_const (1:ℝ)))
  have hm := integral_mono hi (hX.memLp.integrable (by norm_num))
    (fun t => le_max_left (Real.log (X t) + 1) 0)
  rw [integral_add' hX.logInt (integrable_const _)] at hm
  simp only [integral_const, probReal_univ, one_smul,Function.comp_def] at hm
  exact (le_add_of_nonneg_left hX.meanLog).trans hm

theorem G_lower (x : Block j) {m : ℝ} (hm : 1 ≤ m) :
    1 - |avgY x - m| ≤ G j x := by
  refine le_trans ?_ (g_le_G x)
  apply le_min
  · exact sub_le_self _ (abs_nonneg _)
  · have h₁ : 1 - |avgY x - m| ≤ avgY x := by
      linarith [neg_le_abs (avgY x - m)]
    exact h₁.trans ((le_div_iff₀ (threshold_pos j)).mpr
      (mul_le_of_le_one_right (avgY_nonneg x) (threshold_upper _).le))

def totalMean (μ : Measure Ω) (X : Ω → ℝ) (j : ℕ) :=
  ∫ u, G j (values X u) ∂iid μ j

def incrementMean (μ : Measure Ω) (X : Ω → ℝ) (j : ℕ) :=
  ∫ u, increment (values X u) ∂iid μ j

theorem integrable_G (hX : Measurable X) (j : ℕ) :
    Integrable (fun u => G j (values X u)) (iid μ j) :=
  integrable_unit ((G_measurable _).comp (measurable_values hX)) fun _ => G_mem _

theorem incrementMean_nonneg (μ : Measure Ω) (X : Ω → ℝ) (j : ℕ) :
    0 ≤ incrementMean μ X j := integral_nonneg fun _ => (increment_mem _).1

theorem totalMean_le (μ : Measure Ω) [IsProbabilityMeasure μ] (hX : Measurable X) (j : ℕ) :
    totalMean μ X j ≤ 1 := by
  have h := integral_mono (integrable_G (μ := μ) hX j) (integrable_const (1:ℝ))
    (fun _ => (G_mem _).2)
  simpa [totalMean] using h

/-- A quantitative replacement for invoking a law of large numbers on
varying product spaces. The second moment follows from the score bound. -/
theorem totalMean_lower (hX : Good μ X) (j : ℕ) :
    1 - Real.sqrt (Var[reward ∘ X; μ] / (2:ℝ)^j) ≤ totalMean μ X j := by
  let Y := reward ∘ X
  let U := fun u : Slot j → Ω => avg (values Y u)
  let m := ∫ t, Y t ∂μ
  have hU : MemLp U 2 (iid μ j) := memLp_block_avg hX.memLp j
  have hΔ : Integrable (fun u => |U u - m|) (iid μ j) :=
    ((hU.integrable (by norm_num)).sub (integrable_const m)).abs
  have hm : (∫ u, U u ∂iid μ j) = m :=
    integral_block_avg (hX.memLp.integrable (by norm_num)) _
  have hσ := integral_abs_centered_le hU
  rw [hm, show Var[U; iid μ j] = Var[Y; μ] / (2:ℝ)^j from variance_block_avg hX.memLp _] at hσ
  have h := integral_mono ((integrable_const (1:ℝ)).sub hΔ)
    (integrable_G hX.measurable j)
    (fun u => G_lower (values X u) hX.mean_reward)
  rw [integral_sub' (integrable_const _) hΔ] at h
  simp only [integral_const,probReal_univ,one_smul] at h
  exact (sub_le_sub_left hσ _).trans h

theorem totalMean_limit (hX : Good μ X) :
    Tendsto (totalMean μ X) atTop (𝓝 1) := by
  have h := (tendsto_const_nhds (x := Var[reward ∘ X; μ])).div_atTop
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2))
  have h' := (tendsto_const_nhds (x := (1:ℝ))).sub h.sqrt
  rw [Real.sqrt_zero, sub_zero] at h'
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le h' tendsto_const_nhds
    (totalMean_lower hX) (totalMean_le μ hX.measurable)

theorem previous_mean (μ : Measure Ω) [IsProbabilityMeasure μ] (hX : Measurable X) (j : ℕ) :
    (∫ u, previous (j+1) (values X u) ∂iid μ (j+1)) = totalMean μ X j := by
  let f := fun u : Slot j → Ω => G j (values X u)
  have hm : Measurable f := (G_measurable _).comp (measurable_values hX)
  have hi : Integrable f (iid μ j) := integrable_G hX _
  change (∫ u, (f (leftHalf u)+f (rightHalf u))/2 ∂iid μ (j+1)) = ∫ u, f u ∂iid μ j
  have hl : Integrable (fun u => f (leftHalf u)) (iid μ (j+1)) :=
    ((left_law μ j).integrable_comp hm.aestronglyMeasurable).mpr hi
  have hr : Integrable (fun u => f (rightHalf u)) (iid μ (j+1)) :=
    ((right_law μ j).integrable_comp hm.aestronglyMeasurable).mpr hi
  rw [integral_div, integral_add hl hr,
    reindex_integral (left_law μ j) hm, reindex_integral (right_law μ j) hm]
  ring

theorem telescoping (μ : Measure Ω) [IsProbabilityMeasure μ] (hX : Measurable X) (j : ℕ) :
    (∑ i ∈ Finset.range (j+1), incrementMean μ X i) = totalMean μ X j := by
  induction j with
  | zero =>
    rw [Finset.sum_range_one]
    simp [incrementMean,totalMean,increment_zero,G]
  | succ j ih =>
    rw [Finset.sum_range_succ, ih]
    have hprev : Integrable (fun u => previous (j+1) (values X u)) (iid μ (j+1)) := by
      apply integrable_unit ((previous_measurable _).comp (measurable_values hX))
      intro u
      exact ⟨previous_nonneg _, (le_max_right _ _).trans
        ((G_eq _).symm.trans_le (G_mem _).2)⟩
    rw [incrementMean]
    simp only [increment]
    rw [integral_sub (integrable_G hX _) hprev, previous_mean μ hX]
    exact add_sub_cancel _ _

theorem increment_hasSum (hX : Good μ X) : HasSum (incrementMean μ X) 1 := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (incrementMean_nonneg _ _), ← tendsto_add_atTop_iff_nat 1]
  simp only [telescoping μ hX.measurable]
  exact totalMean_limit hX

end GaussianTilts.Allocation
