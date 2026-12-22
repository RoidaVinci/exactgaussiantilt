module

public import GaussianTilts.SignsLaw

@[expose] public section

open Set
noncomputable section
namespace GaussianTilts.Paper.Signs

open scoped BigOperators

variable {m k : ℕ} {d x : Vector ℝ m} {A e : ℝ}

theorem average_abs (hm : 0 < m) (hd : ∀ i, |d i| ≤ A) (σ : Vector Bool m) :
    |signedSum d σ / m| ≤ A := by
  rw [abs_div,abs_of_nonneg (Nat.cast_nonneg m : (0:ℝ) ≤ m),div_le_iff₀ (by positivity)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans (b := ∑ _i : Fin m, A) ?_ ?_)
  · refine Finset.sum_le_sum fun i _ => ?_
    cases h : σ i <;> simpa using hd i
  · simp [mul_comm]

theorem average_change (hm : 0 < m) (hd : ∀ i, |d i - x i| ≤ e) (σ : Vector Bool m) :
    |signedSum d σ/m - signedSum x σ/m| ≤ e := by
  rw [← sub_div]
  have h : signedSum d σ - signedSum x σ = signedSum (fun i => d i-x i) σ := by
    rw [signedSum,signedSum,signedSum,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    cases h : σ i <;> simp
    ring
  rw [h]
  exact average_abs hm (d := fun i => d i-x i) hd _

theorem weight_change (hm : 0 < m) (he : 0 ≤ e) (hd : ∀ i, |d i - x i| ≤ e)
    (hx : ∀ i, |x i| ≤ A) (k : ℕ) (σ : Vector Bool m) :
    |weight k d σ - weight k x σ| ≤ e*(2*k:ℕ)*(A+e)^(2*k-1) := by
  have h₁ := average_change hm hd σ
  have h₂ := average_abs hm hx σ
  have h₃ : |signedSum d σ/m| ≤ A+e := by
    rw [abs_le] at h₁ h₂ ⊢
    constructor <;> linarith
  rw [weight,weight,add_sub_add_right_eq_sub]
  refine (abs_pow_sub_pow_le _ _ _).trans ?_
  exact mul_le_mul (mul_le_mul_of_nonneg_right h₁ (by positivity))
    (pow_le_pow_left₀ (le_max_of_le_left (abs_nonneg _))
      (max_le h₃ (h₂.trans (le_add_of_nonneg_right he))) _) (by positivity) (by positivity)

theorem weight_lower (k : ℕ) (d : Vector ℝ m) (σ : Vector Bool m) :
    ((m:ℝ)^k)⁻¹ ≤ weight k d σ :=
  le_add_of_nonneg_left ((even_two_mul k).pow_nonneg _)

theorem weight_mean_lower (k : ℕ) (d : Vector ℝ m) :
    ((m:ℝ)^k)⁻¹ ≤ 𝔼 σ, weight k d σ :=
  (Fintype.expect_const _).symm.trans_le (Finset.expect_le_expect fun _ _ => weight_lower k d _)

theorem desired_range (hm : 0 < m) (k : ℕ) (d : Vector ℝ m)
    {v : Vector Bool m → ℝ} (hv : ∀ σ, v σ ∈ Icc (0:ℝ) 1) :
    desired k d v ∈ Icc (0:ℝ) 1 := by
  have h : 0 < ((m:ℝ)^k)⁻¹ := by positivity
  have h' := h.trans_le (weight_mean_lower k d)
  refine ⟨div_nonneg (Finset.expect_nonneg fun σ _ =>
    mul_nonneg (h.le.trans (weight_lower k d σ)) (hv σ).1) h'.le,(div_le_iff₀ h').mpr ?_⟩
  rw [one_mul]
  exact Finset.expect_le_expect fun σ _ =>
    mul_le_of_le_one_right (h.le.trans (weight_lower k d σ)) (hv σ).2

end GaussianTilts.Paper.Signs
