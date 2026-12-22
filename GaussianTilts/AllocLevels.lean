module

public import GaussianTilts.AllocEnvelope

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Allocation

variable {k : ℕ} {r : ℝ}

def levelRatio (k : ℕ) := ((2:ℝ)^k * thresholdRatio^(2*k))⁻¹

theorem levelRatio_pos (k : ℕ) : 0 < levelRatio k :=
  inv_pos.mpr (mul_pos (by positivity) (pow_pos ratio_pos _))

theorem levelRatio_sq (k : ℕ) : levelRatio k ^ 2 = ((2:ℝ)^k)⁻¹ := by
  unfold levelRatio
  rw [inv_pow, mul_pow, ← pow_mul thresholdRatio, show 2*k*2 = 4*k by ring,
    pow_mul, ratio_four, inv_pow]
  field_simp

theorem weight_geometric (k j : ℕ) :
    weight k (j+1) = weight k 1 * levelRatio k ^ j := by
  rw [weight, weight, gap_eq, gap_eq, regularizer, regularizer, levelRatio]
  simp only [pow_zero, one_pow, inv_one, mul_one, mul_pow, inv_pow]
  rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul,
    mul_comm j k, mul_comm j (2*k)]
  have h := ratio_pos
  have h' := sub_pos.mpr ratio_lt
  field_simp

theorem ratio_lt_one (hk : 2*r < k) : (2:ℝ)^r * levelRatio k < 1 := by
  have h : ((2:ℝ)^r)^2 < (2:ℝ)^k := by
    rw [← Real.rpow_mul_natCast (by norm_num)]
    exact (Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by
      push_cast
      linarith : r * (↑(2:ℕ)) < (k:ℝ))).trans_eq (Real.rpow_natCast _ _)
  have hsq : ((2:ℝ)^r * levelRatio k)^2 < 1 := by
    rw [mul_pow, levelRatio_sq, ← div_eq_mul_inv]
    exact (div_lt_one (by positivity)).mpr h
  nlinarith

/-- The strict condition is 4r < p, with p=2k. -/
theorem weighted_summable (hk : 2*r < k) :
    Summable fun j : ℕ => weight k j * ((2:ℝ)^j)^r := by
  rw [← summable_nat_add_iff 1]
  have h := (summable_geometric_of_lt_one (mul_nonneg (by positivity)
    (levelRatio_pos k).le) (ratio_lt_one hk)).mul_left (weight k 1 * (2:ℝ)^r)
  refine h.congr fun j => ?_
  rw [weight_geometric k j, pow_succ, Real.mul_rpow (by positivity) (by positivity),
    mul_pow, ← Real.rpow_natCast 2 j, ← Real.rpow_mul (by positivity),
    mul_comm (j:ℝ), Real.rpow_mul_natCast (by positivity)]
  ring

theorem weight_summable (hk : 0 < k) : Summable (weight k) := by
  have h : 2 * (0:ℝ) < k := by simpa using hk
  simpa using weighted_summable h

def W (k : ℕ) := ∑' j, weight k j
def Wr (k : ℕ) (r : ℝ) := ∑' j, weight k j * ((2:ℝ)^j)^r

theorem W_lower (hk : 0 < k) : 2 ≤ W k := by
  have := (weight_summable hk).le_tsum 0 (fun j _ => (weight_pos hk j).le)
  simpa [weight, W] using this

theorem W_pos (hk : 0 < k) : 0 < W k :=
  lt_of_lt_of_le (by norm_num) (W_lower hk)

theorem Wr_nonneg (hk : 0 < k) (r : ℝ) : 0 ≤ Wr k r :=
  tsum_nonneg fun j => mul_nonneg (weight_pos hk j).le (by positivity)

def levelProb (k j : ℕ) := weight k j / W k

theorem levelProb_pos (hk : 0 < k) (j : ℕ) : 0 < levelProb k j :=
  div_pos (weight_pos hk j) (W_pos hk)

theorem levelProb_hasSum (hk : 0 < k) : HasSum (levelProb k) 1 := by
  have h := (weight_summable hk).hasSum.div_const (W k)
  rw [show (∑' j, weight k j) / W k = 1 from div_self (W_pos hk).ne'] at h
  exact h

theorem weighted_levelProb_hasSum (hk : 2*r < k) :
    HasSum (fun j => levelProb k j * ((2:ℝ)^j)^r) (Wr k r / W k) := by
  simp only [levelProb, div_mul_eq_mul_div]
  exact (weighted_summable hk).hasSum.div_const _

end GaussianTilts.Allocation
