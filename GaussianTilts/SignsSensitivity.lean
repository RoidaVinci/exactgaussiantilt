module

public import GaussianTilts.SignsStable
public import GaussianTilts.Additional

@[expose] public section

open Set
noncomputable section
namespace GaussianTilts.Paper.Signs

open scoped BigOperators

variable {m k : ℕ} {d x : Vector ℝ m} {A e : ℝ}

theorem desired_identity (hm : 0 < m) (k : ℕ) (x : Vector ℝ m) (v : Vector Bool m → ℝ) :
    (𝔼 σ, weight k x σ * v σ) = (𝔼 σ, weight k x σ)*desired k x v := by
  have h := (show 0 < ((m:ℝ)^k)⁻¹ by positivity).trans_le (weight_mean_lower k x)
  rw [desired,mul_div_cancel₀ _ h.ne']

/-- Centering the test function before changing measure avoids a second
normalization error. -/
theorem desired_change (hm : 0 < m) (hd : ∀ σ, |weight k d σ-weight k x σ| ≤ e)
    {v : Vector Bool m → ℝ} (hv : ∀ σ, v σ ∈ Icc (0:ℝ) 1) :
    |desired k d v - desired k x v| ≤ e*(m:ℝ)^k := by
  let c := desired k x v
  have hc : c ∈ Icc (0:ℝ) 1 := desired_range hm k x hv
  have h₁ (σ) : |v σ - c| ≤ 1 :=
    abs_le.mpr ⟨by linarith [(hv σ).1,hc.2],by linarith [(hv σ).2,hc.1]⟩
  let Z := 𝔼 σ, weight k d σ
  have hZ : ((m:ℝ)^k)⁻¹ ≤ Z := weight_mean_lower k d
  have hp : 0 < Z := lt_of_lt_of_le (by positivity) hZ
  have hid : Z * (desired k d v - desired k x v) =
      𝔼 σ, (weight k d σ-weight k x σ) * (v σ - c) := by
    simp only [sub_mul,mul_sub,Finset.expect_sub_distrib,← Finset.expect_mul]
    rw [desired_identity hm k d v,desired_identity hm k x v]
    unfold Z c
    ring
  have h : |Z * (desired k d v - desired k x v)| ≤ e := by
    rw [hid]
    refine (Finset.abs_expect_le _ _).trans ((Finset.expect_le_expect
      (g := fun _ => e) (fun σ _ => ?_)).trans_eq (Fintype.expect_const _))
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (h₁ σ)).trans (hd σ)
  rw [abs_mul,abs_of_pos hp] at h
  rw [← div_inv_eq_mul,le_div_iff₀ (by positivity),mul_comm]
  exact (mul_le_mul_of_nonneg_right hZ (abs_nonneg _)).trans h

theorem stable_law : StableLaw := by
  intro m k w H hm hH d x A e he hd hx v hv
  exact (abs_sub_le _ (desired k (fun i => (d i:ℝ)/H) v) _).trans
    (add_le_add (word_law m k w H hm hH d v hv)
      (desired_change hm (weight_change hm he (d := fun i => (d i:ℝ)/H) hd hx k) hv))

end GaussianTilts.Paper.Signs
