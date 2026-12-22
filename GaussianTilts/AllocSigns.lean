module

public import GaussianTilts.Basic

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Allocation

/-! Fair sign moments via paired finite differences. The exact double-factorial
constant avoids any appeal to a Gaussian comparison theorem. -/

variable {ι : Type*}

def sign (b : Bool) : ℝ := if b then -1 else 1

def toggle (σ τ : ι → Bool) : ι → Bool := fun i => xor (σ i) (τ i)

theorem toggle_self (σ τ : ι → Bool) : toggle σ (toggle σ τ) = τ := by
  ext i
  simp [toggle]

theorem expect_toggle [Fintype ι] [DecidableEq ι] (σ : ι → Bool) (f : (ι → Bool) → ℝ) :
    (𝔼 τ, f (toggle σ τ)) = 𝔼 τ, f τ :=
  Fintype.expect_bijective _ (Function.Involutive.bijective (toggle_self σ)) _ _ fun _ => rfl

theorem paired_power_le {n i : ℕ} (hn : Even n) (hi : i ≤ n) (x y : ℝ) :
    x^i*y^(n-i) + x^(n-i)*y^i ≤ x^n + y^n := by
  have hc : 0 ≤ (|x|^i - |y|^i) * (|x|^(n-i) - |y|^(n-i)) := by
    rcases le_total |x| |y| with h|h
    · exact mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr (pow_le_pow_left₀ (abs_nonneg _) h _))
        (sub_nonpos.mpr (pow_le_pow_left₀ (abs_nonneg _) h _))
    · exact mul_nonneg
        (sub_nonneg.mpr (pow_le_pow_left₀ (abs_nonneg _) h _))
        (sub_nonneg.mpr (pow_le_pow_left₀ (abs_nonneg _) h _))
  have hp (z : ℝ) : |z|^i * |z|^(n-i) = z^n := by
    rw [← pow_add, Nat.add_sub_of_le hi, hn.pow_abs]
  have hxy := le_abs_self (x^i*y^(n-i))
  have hyx := le_abs_self (x^(n-i)*y^i)
  rw [abs_mul, abs_pow, abs_pow] at hxy hyx
  linarith [hp x, hp y]

theorem secant_bound {n : ℕ} (hn : Even n) (x y : ℝ) :
    2 * (∑ i ∈ Finset.range (n+1), x^i * y^(n-i)) ≤ (n+1:ℝ) * (x^n+y^n) := by
  let f : ℕ → ℝ := fun i => x^i * y^(n-i)
  rw [two_mul]
  change (∑ i ∈ Finset.range (n+1), f i) + (∑ i ∈ Finset.range (n+1), f i) ≤ _
  conv_lhs => rhs; rw [← Finset.sum_range_reflect f (n+1)]
  rw [← Finset.sum_add_distrib]
  refine le_trans (b := ∑ _i ∈ Finset.range (n+1), (x^n+y^n)) ?_ (by simp [mul_add])
  apply Finset.sum_le_sum
  intro i hi
  have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  simp only [f, Nat.add_sub_cancel, Nat.sub_sub_self hin]
  exact paired_power_le hn hin x y

section Signs

variable [Fintype ι] [DecidableEq ι]

def signSum (d : ι → ℝ) (σ : ι → Bool) := ∑ i, sign (σ i) * d i

theorem sign_coordinate_bound {n : ℕ} (hn : Even n) (d : ι → ℝ) (i : ι) :
    (𝔼 σ, sign (σ i)*d i * signSum d σ^(n+1)) ≤
      ((n:ℝ)+1)*d i^2 * (𝔼 σ, signSum d σ^n) := by
  classical
  let η : ι → Bool := fun j => decide (j = i)
  let f : (ι → Bool) → ℝ := fun σ => sign (σ i)*d i * signSum d σ^(n+1)
  let g : (ι → Bool) → ℝ := fun σ => signSum d σ^n
  have hsign (σ : ι → Bool) : sign ((toggle η σ) i) = -sign (σ i) := by
    cases hs : σ i <;> simp [toggle, sign, η,hs]
  have hdiff (σ : ι → Bool) :
      signSum d σ - signSum d (toggle η σ) = 2 * (sign (σ i) * d i) := by
    unfold signSum
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
    · rw [hsign]; ring
    · intro j _ hj
      simp [toggle, η, hj]
    · simp
  have hpt (σ : ι → Bool) :
      f σ + f (toggle η σ) ≤ ((n:ℝ)+1)*d i^2 * (g σ + g (toggle η σ)) := by
    let a := signSum d σ
    let b := signSum d (toggle η σ)
    let t := ∑ k ∈ Finset.range (n+1), a^k*b^(n-k)
    have hd : t * (2 * (sign (σ i) * d i)) = a^(n+1) - b^(n+1) := by
      rw [← hdiff]
      exact geom_sum₂_mul _ _ (n+1)
    have hs : sign (σ i)^2 = 1 := by cases h : σ i <;> norm_num [sign]
    calc
      f σ + f (toggle η σ) = sign (σ i) * d i * (a^(n+1) - b^(n+1)) := by
        simp only [f, hsign, a, b]
        ring
      _ = 2*t * d i^2 := by
        rw [← hd]
        linear_combination 2*t*(d i)^2*hs
      _ ≤ _ := by
        have hh := mul_le_mul_of_nonneg_right (secant_bound hn a b) (sq_nonneg (d i))
        unfold g t
        change _ ≤ _ * (a^n + b^n)
        linarith
  have hp := Finset.expect_le_expect (s := Finset.univ) fun σ _ => hpt σ
  rw [Finset.expect_add_distrib, ← Finset.mul_expect, Finset.expect_add_distrib,
    expect_toggle η f, expect_toggle η g] at hp
  change (𝔼 σ, f σ) ≤ ((n:ℝ)+1)*d i^2 * (𝔼 σ, g σ)
  linarith

theorem signSum_step {n : ℕ} (hn : Even n) (d : ι → ℝ) :
    (𝔼 σ, signSum d σ^(n+2)) ≤
      ((n:ℝ)+1)*(∑ i, d i^2) * (𝔼 σ, signSum d σ^n) := by
  calc
    _ = 𝔼 σ, ∑ i, sign (σ i)*d i * signSum d σ^(n+1) := by
      apply Finset.expect_congr rfl
      intro σ _
      rw [← Finset.sum_mul, pow_succ, mul_comm]
      rfl
    _ = ∑ i, 𝔼 σ, sign (σ i)*d i * signSum d σ^(n+1) := Finset.expect_sum_comm _ _ _
    _ ≤ ∑ i, ((n:ℝ)+1)*d i^2 * (𝔼 σ, signSum d σ^n) :=
      Finset.sum_le_sum fun i _ => sign_coordinate_bound hn d i
    _ = _ := by rw [← Finset.sum_mul, ← Finset.mul_sum]

theorem fair_moment (d : ι → ℝ) (k : ℕ) :
    (𝔼 σ, signSum d σ^(2*k)) ≤
      ((2*k-1).doubleFactorial : ℝ) * (∑ i, d i^2)^k := by
  induction k with
  | zero => simp [Nat.doubleFactorial]
  | succ k ih =>
    have hfac : (2*(k+1)-1).doubleFactorial =
        (2*k+1) * (2*k-1).doubleFactorial := by
      cases k with
      | zero => decide
      | succ k =>
        rw [show 2*(k.succ+1)-1 = (2*k.succ-1)+2 by omega, Nat.doubleFactorial_add_two,
          show 2*k.succ-1+2 = 2*k.succ+1 by omega]
    rw [hfac, show 2*(k+1) = 2*k+2 by omega]
    refine (signSum_step (even_two_mul k) d).trans ?_
    refine le_trans (mul_le_mul_of_nonneg_left ih (by positivity)) ?_
    push_cast
    ring_nf
    exact le_rfl

end Signs

/-- Jensen's inequality in normalized finite-sum notation. -/
theorem expect_pow_le [Fintype ι] [Nonempty ι] {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i)
    (p : ℕ) : (𝔼 i, x i)^p ≤ 𝔼 i, x i^p := by
  have hN : 0 < (Fintype.card ι : ℝ) := by positivity
  have h := Real.pow_arith_mean_le_arith_mean_pow Finset.univ
    (fun _ => (Fintype.card ι : ℝ)⁻¹) x (fun _ _ => by positivity)
    (by simp [hN.ne']) (fun i _ => hx i) p
  simpa only [Fintype.expect_eq_sum_div_card, div_eq_inv_mul, ← Finset.mul_sum] using h

theorem expect_rpow_le [Fintype ι] [Nonempty ι] {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i)
    {p : ℝ} (hp : 1 ≤ p) : (𝔼 i, x i)^p ≤ 𝔼 i, x i^p := by
  have hN : 0 < (Fintype.card ι : ℝ) := by positivity
  have h := Real.rpow_arith_mean_le_arith_mean_rpow Finset.univ
    (fun _ => (Fintype.card ι : ℝ)⁻¹) x (fun _ _ => by positivity)
    (by simp [hN.ne']) (fun i _ => hx i) hp
  simpa only [Fintype.expect_eq_sum_div_card, div_eq_inv_mul, ← Finset.mul_sum] using h

theorem fair_average_moment [Fintype ι] [Nonempty ι] [DecidableEq ι] (d : ι → ℝ) (k : ℕ) :
    (𝔼 σ : ι → Bool, |𝔼 i, sign (σ i) * d i|^(2*k)) ≤
      ((2*k-1).doubleFactorial : ℝ) * ((Fintype.card ι : ℝ)^k)⁻¹ * (𝔼 i, d i^(2*k)) := by
  let m : ℝ := Fintype.card ι
  let D : ℝ := (2*k-1).doubleFactorial
  have hm : 0 < m := by unfold m; positivity
  have hD : 0 ≤ D := by unfold D; positivity
  have hmean := expect_pow_le (x := fun i => d i^2) (fun i => sq_nonneg _) k
  simp only [← pow_mul] at hmean
  calc
    _ = (𝔼 σ, signSum d σ^(2*k)) / m^(2*k) := by
      rw [Finset.expect_div]
      apply Finset.expect_congr rfl
      intro σ _
      rw [(even_two_mul k).pow_abs, Fintype.expect_eq_sum_div_card, div_pow]
      rfl
    _ ≤ D * (∑ i, d i^2)^k / m^(2*k) :=
      div_le_div_of_nonneg_right (fair_moment _ _) (by positivity)
    _ = D * (m^k)⁻¹ * (𝔼 i, d i^2)^k := by
      rw [Fintype.expect_eq_sum_div_card, div_pow, pow_mul, ← pow_mul, mul_comm 2 k, pow_mul]
      change _ = D * (m^k)⁻¹ * ((∑ i, d i^2)^k / m^k)
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hmean (by positivity)

end GaussianTilts.Allocation
