module

public import GaussianTilts.SignsDraw

@[expose] public section

open Set
noncomputable section
namespace GaussianTilts.Paper.Signs

open scoped BigOperators

variable {m H : ℕ}

theorem scaled_signed (H : ℕ) (d : Vector ℤ m) (σ : Vector Bool m) :
    signedSum (fun i => (d i:ℝ)/H) σ = signedSum (realVec d) σ / H := by
  simp only [signedSum,realVec,Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases h : σ i <;> simp [neg_div]

theorem scaled_weight (hm : 0 < m) (hH : 0 < H) (k : ℕ)
    (d : Vector ℤ m) (σ : Vector Bool m) :
    value ((m:ℤ)^k * (H:ℤ)^(2*k)) 0 d (2*k) σ =
      ((m:ℝ)*H)^(2*k) * weight k (fun i => (d i:ℝ)/H) σ := by
  rw [weight,scaled_signed,mul_add,← mul_pow,show (m:ℝ)*H*(signedSum (realVec d) σ/H/m) =
    signedSum (realVec d) σ by field_simp]
  have ha : (m:ℝ)^(2*k) = (m:ℝ)^k * (m:ℝ)^k := by rw [← pow_add,two_mul]
  rw [value,Int.cast_mul,Int.cast_pow,Int.cast_pow,Int.cast_zero,zero_add,Int.cast_natCast,
    Int.cast_natCast,mul_pow,ha]
  field_simp
  ring

theorem scaled_mean (hm : 0 < m) (hH : 0 < H) (k : ℕ)
    (d : Vector ℤ m) (v : Vector Bool m → ℝ) :
    mean k ((m:ℤ)^k * (H:ℤ)^(2*k)) 0 d v = desired k (fun i => (d i:ℝ)/H) v := by
  rw [mean,total,desired]
  simp only [scaled_weight hm hH k d,mul_assoc,← Finset.mul_expect]
  exact mul_div_mul_left _ _ (by positivity)

/-- A finite-word sign sampler. The raw sums use no rounded probabilities
until the one integer division that chooses the next sign. -/
theorem word_law : WordLaw := by
  intro m k w H hm hH d v hv
  rw [← scaled_mean hm hH]
  exact trial_mean (by positivity) w k 0 d hv

end GaussianTilts.Paper.Signs
