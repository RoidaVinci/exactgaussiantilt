module

public import GaussianTilts.PilotSearch

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section

namespace GaussianTilts.Pilot

/-! Deterministic control of the search length, error and number of kernel
calls, valid for all histories including failed runs. -/

variable {L : ℝ}

def width (L : ℝ) (i : ℕ) := initialWidth L * (3/4)^i

theorem width_pos (hL : 1 ≤ L) (i : ℕ) : 0 < width L i :=
  mul_pos (initialWidth_pos hL) (by positivity)

theorem width_le (hL : 1 ≤ L) (i : ℕ) : width L i ≤ 17*L^2 :=
  (mul_le_of_le_one_right (initialWidth_pos hL).le
    (pow_le_one₀ (by norm_num) (by norm_num))).trans (initialWidth_le hL)

@[simp] theorem width_zero (L : ℝ) : width L 0 = initialWidth L := by simp [width]

theorem width_succ (L : ℝ) (i : ℕ) : width L (i+1) = width L i * (3/4) := by
  simp only [width, pow_succ, mul_assoc]

theorem reached (L : ℝ) : ∃ i : ℕ, width L i ≤ threshold := by
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 3/4)
    (by norm_num)).const_mul (initialWidth L)
  rw [mul_zero] at ht
  obtain ⟨i,hi⟩ := (ht.eventually_lt_const threshold_pos).exists
  exact ⟨i,hi.le⟩

def depth (L : ℝ) := Nat.find (reached L)

theorem width_final (L : ℝ) : width L (depth L) ≤ threshold :=
  Nat.find_spec (reached L)

theorem width_before {i : ℕ} (hi : i < depth L) : threshold < width L i :=
  lt_of_not_ge (Nat.find_min (reached L) hi)

theorem sum_reciprocal (hL : 1 ≤ L) :
    (∑ i ∈ Finset.range (depth L), 1 / width L i) ≤ 4 / threshold := by
  cases hd : depth L with
  | zero =>
    simpa using div_nonneg (by norm_num : (0:ℝ) ≤ 4) threshold_pos.le
  | succ n =>
    have hlast : threshold < width L n := width_before (by rw [hd]; omega)
    have h₁ : 3 * threshold ≤ 4 * width L (n+1) := by
      rw [width_succ]
      linarith
    have h₂ : 3 / width L (n+1) ≤ 4 / threshold := by
      rw [div_le_div_iff₀ (width_pos hL _) threshold_pos]
      exact h₁
    have he (i : ℕ) : 1 / width L i = 3 / width L (i+1) - 3 / width L i := by
      rw [width_succ]
      have hp := width_pos hL i
      field_simp
      ring
    simp_rw [he]
    rw [Finset.sum_range_sub (fun i => 3/width L i)]
    exact (sub_le_self _ (div_nonneg (by norm_num) (width_pos hL _).le)).trans h₂

theorem search_error_total (hL : 1 ≤ L) :
    (∑ i ∈ Finset.range (depth L), searchConstant / width L i) ≤ 1 / 100 := by
  have hp : 0 < searchConstant := by linarith [searchConstant_ge]
  have h := mul_le_mul_of_nonneg_left (sum_reciprocal hL) hp.le
  rw [Finset.mul_sum] at h
  simp_rw [mul_one_div] at h
  refine h.trans_eq ?_
  unfold threshold
  field_simp
  ring

theorem search_cost_total (hL : 1 ≤ L) :
    (∑ i ∈ Finset.range (depth L), (searchSteps L (width L i) : ℝ)) ≤
      40000 * scale (L^2) := by
  refine (Finset.sum_le_sum (s := Finset.range (depth L)) (fun i _ =>
    searchSteps_cost hL (width_pos hL i) (width_le hL i))).trans ?_
  have hp : 0 < 10000 * scale (L^2) := mul_pos (by norm_num) (scale_pos _)
  have h := mul_le_mul_of_nonneg_left (sum_reciprocal hL) hp.le
  rw [Finset.mul_sum] at h
  simp_rw [mul_one_div] at h
  refine h.trans ?_
  have h' := div_le_self (by norm_num : (0:ℝ) ≤ 4) threshold_ge
  linarith [mul_le_mul_of_nonneg_left h' hp.le]

end GaussianTilts.Pilot
