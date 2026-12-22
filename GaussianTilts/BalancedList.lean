module

public import GaussianTilts.BalancedReward

@[expose] public section

/-! Sampling a list of pairs with replacement. Repeated indices are kept
in the product. Exchangeability moves the fixed marked position to a
uniform position without invoking any independence between repeated pairs. -/

open Finset Real
open scoped BigOperators
noncomputable section
namespace GaussianTilts.Paper.Balanced

variable {m k : ℕ}

theorem safe_div {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) :
    ValidTest (x/y) ∧ y*(x/y) = x := by
  rcases eq_or_lt_of_le (hx.trans h) with h₀|h₀
  · have hx₀ := hx.antisymm (h.trans h₀.ge)
    simp [← h₀,← hx₀,ValidTest]
  exact ⟨⟨div_nonneg hx h₀.le, (div_le_one h₀).mpr h⟩,mul_div_cancel₀ _ h₀.ne'⟩

theorem list_amgm (hk : 0 < k) (z : Fin k → ℝ) :
    (∏ j, z j^2) ≤ 𝔼 j, |z j|^(2*k) := by
  have hkr : (k:ℝ) ≠ 0 := by positivity
  have h := geom_mean_le_arith_mean_weighted univ (fun _ => (k:ℝ)⁻¹)
    (fun j => (z j ^ 2)^k) (fun _ _ => by positivity) (by simp [hkr])
    (fun _ _ => by positivity)
  have hc (i : Fin k) : ((z i^2)^k)^((k:ℝ)⁻¹) = z i^2 :=
    Real.pow_rpow_inv_natCast (sq_nonneg _) hk.ne'
  simp only [hc, ← mul_sum] at h
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin, div_eq_inv_mul]
  simpa only [pow_mul, sq_abs] using h

theorem list_identity (hk : 0 < k) (Y : Block m) (L : Fin k → Fin m) :
    ValidTest (listFilter Y L) ∧
    (𝔼 j, |difference Y (L j)|^(2*k)) * listFilter Y L = ∏ j, difference Y (L j)^2 :=
  safe_div (prod_nonneg fun _ _ => sq_nonneg _) (list_amgm hk (fun j => difference Y (L j)))

theorem listFilter_perm (Y : Block m) (L : Fin k → Fin m) (e : Equiv.Perm (Fin k)) :
    listFilter Y (L ∘ e) = listFilter Y L := by
  unfold listFilter
  rw [Fintype.expect_eq_sum_div_card,Fintype.expect_eq_sum_div_card]
  exact congrArg₂ (· / ·) (Equiv.prod_comp e fun j => difference Y (L j)^2)
    (congrArg (· / (Fintype.card (Fin k):ℝ)) (Equiv.sum_comp e fun j => |difference Y (L j)|^(2*k)))

theorem list_exchange (Y : Block m) (f : Fin m → ℝ) (r s : Fin k) :
    (𝔼 L : Fin k → Fin m, f (L r) * listFilter Y L) =
      (𝔼 L : Fin k → Fin m, f (L s) * listFilter Y L) := by
  let e := Equiv.swap r s
  refine Fintype.expect_equiv (e.symm.arrowCongr (Equiv.refl _)) _ _ fun L => ?_
  change f (L r) * listFilter Y L = f ((L ∘ e) s) * listFilter Y (L ∘ e)
  rw [listFilter_perm]
  simp [e]

theorem list_symmetrize (Y : Block m) (f : Fin m → ℝ) (r : Fin k) :
    (𝔼 L : Fin k → Fin m, f (L r) * listFilter Y L) =
      (𝔼 L : Fin k → Fin m, (𝔼 j, f (L j)) * listFilter Y L) := by
  let _ : Nonempty (Fin k) := ⟨r⟩
  simp only [expect_mul]
  rw [expect_comm (univ : Finset (Fin k → Fin m))]
  simp_rw [← list_exchange Y f r, Fintype.expect_const]

theorem list_product (k : ℕ) (f : Fin m → ℝ) :
    (𝔼 L : Fin k → Fin m, ∏ j, f (L j)) = (𝔼 i, f i)^k := by
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card,
    ← Fintype.prod_sum (fun _ : Fin k => f), prod_const, card_univ, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_fin, div_pow, Nat.cast_pow]

theorem list_retained (Y : Block m) (r : Fin k) :
    (𝔼 L : Fin k → Fin m, |difference Y (L r)|^(2*k) * listFilter Y L) =
      (𝔼 i, difference Y i^2)^k := by
  rw [list_symmetrize Y (fun i => |difference Y i|^(2*k)) r, ← list_product]
  exact expect_congr rfl fun L _ => (list_identity r.pos Y L).2

end GaussianTilts.Paper.Balanced
