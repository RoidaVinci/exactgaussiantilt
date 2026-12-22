module

public import GaussianTilts.PoolOriented

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Paper.Balanced.Wrapper

open Finset

namespace Plan
variable {p : Plan} {j : ℕ} {T : ℝ}

theorem ceiling_paired (hp : p.pair (j+1)) (x : p.Scores (j+1)) (T : ℝ) :
    p.ceiling T j x = 𝔼 i, pairBill p.a T (p.left j x i) (p.right j x i) := by
  rw [ceiling,ite_eq_left hp,retainedDensity,pow_one,← mul_assoc,
    show T * (filterConstant p.a (2*1)/2) = T*filterConstant p.a 2/2 by
      rw [Nat.mul_one,mul_div_assoc]]
  rw [mul_expect]
  rfl

namespace Valid

theorem available_pair (hp : p.Valid) (T : ℝ) (h : p.pair (j+1))
    (x : p.Scores (j+1)) :
    hp.available T (j+1) x = x (hp.first (j+1)) *
      pairRate p.a T (x (hp.first (j+1))) (x (hp.partner (j+1))) := by
  simp [available,keep,h]

theorem density_pair (hp : p.Valid) (T : ℝ) (h : p.pair (j+1))
    {x : p.Scores (j+1)} (hx : ∀ i, 0 < x i) (i : p.Slot j) :
    Sym.orbit (fun y => pairBill p.a T (p.left j y i) (p.right j y i)) x =
      hp.density T (j+1) x := by
  let u := p.pairing j (.inl i)
  let v := p.pairing j (.inr i)
  have hu : u ≠ v := (p.pairing j).injective.ne (by simp)
  let w := fun s t => s * pairRate p.a T s t
  have he {a b : p.Slot (j+1)} (hab : a ≠ b) :
      Sym.orbit (fun y => w (y a) (y b)) x = hp.density T (j+1) x := by
    refine (Sym.orbit_pair (hp.distinct j) hab w x).trans ?_
    unfold density
    exact expect_congr rfl (fun _ _ => (hp.available_pair T h _).symm)
  calc
    _ = 𝔼 τ : Equiv.Perm (p.Slot (j+1)),
        (2:ℝ)⁻¹ * (w (x (τ u)) (x (τ v)) + w (x (τ v)) (x (τ u))) := by
      refine expect_congr rfl fun τ _ => ?_
      rw [← div_eq_inv_mul]
      exact (pairRate_average p.a T (hx (τ u)) (hx (τ v))).symm
    _ = (2:ℝ)⁻¹ * (Sym.orbit (fun y => w (y u) (y v)) x +
        Sym.orbit (fun y => w (y v) (y u)) x) := by
      rw [← mul_expect,expect_add_distrib]
      rfl
    _ = _ := by rw [he hu,he hu.symm]; ring

theorem density_full (hp : p.Valid) (T : ℝ) (h : ¬p.pair (j+1))
    (x : p.Scores (j+1)) : hp.density T (j+1) x = 𝔼 i, x i := by
  let : Nonempty (p.Slot (j+1)) := ⟨hp.first _⟩
  have he : hp.available T (j+1) = fun y : p.Scores (j+1) => y (hp.first _) := by
    ext y
    simp [available,keep,h]
  rw [density,he]
  exact Sym.orbit_slot id x _

theorem density_ceiling (hp : p.Valid) (T : ℝ)
    {x : p.Scores (j+1)} (hx : ∀ i, 0 < x i) :
    Sym.orbit (p.ceiling T j) x = hp.density T (j+1) x := by
  by_cases h : p.pair (j+1)
  · let : Nonempty (p.Slot j) := ⟨hp.first j⟩
    unfold Sym.orbit
    simp_rw [ceiling_paired h]
    rw [expect_comm]
    exact (expect_congr rfl fun i _ => hp.density_pair T h hx i).trans (Fintype.expect_const _)
  · rw [hp.density_full T h]
    unfold Sym.orbit
    simp only [ceiling,h,rows_mean]
    exact (expect_congr rfl (fun τ _ => Fintype.expect_equiv τ _ _
      (fun _ => rfl))).trans (Fintype.expect_const _)

theorem density_zero (hp : p.Valid) (T : ℝ) (x : p.Scores 0) :
    hp.density T 0 x = 𝔼 i, x i * markFilter p.a T 0 1 (x i) := by
  let : Nonempty (p.Slot 0) := ⟨hp.first _⟩
  exact Sym.orbit_slot (fun y => y * markFilter p.a T 0 1 y) x (hp.first _)

theorem proposed_zero (hp : p.Valid) (T : ℝ) (x : p.Scores 0) :
    hp.proposed T 0 x = T * p.cut T 0 x := by
  have he (τ : Equiv.Perm (p.Slot 0)) : p.cut T 0 (x ∘ τ) = p.cut T 0 x :=
    congrArg (cap (p.b 0)) (Fintype.expect_equiv τ _ _ fun _ => rfl)
  simp only [proposed,Sym.orbit,gain_zero,he,Fintype.expect_const]

theorem proposed_le (hp : p.Valid) (hT : 0 < T) {x : p.Scores j} (hx : ∀ i, 0 < x i) :
    hp.proposed T j x ≤ p.W j * hp.density T j x := by
  cases j with
  | zero =>
    have h := accepted_initial _ (hp.size_pos 0) _ _ _ _ x hT hp.init hx hp.initPrice
    rw [hp.proposed_zero,hp.density_zero]
    exact h.2.2.2.symm.trans_le (mul_le_of_le_one_right
      (mul_nonneg (hp.pos 0).le (expect_nonneg fun _ _ => mul_nonneg (hx _).le
        (h.1 _).1)) h.2.2.1.2)
  | succ j =>
    rw [← hp.density_ceiling T hx]
    exact proposed_bound hp hT hx

theorem finish_valid (hp : p.Valid) (hT : 0 < T) {x : p.Scores j}
    (hx : ∀ i, 0 < x i) :
    ValidTest (hp.finish T j x) ∧
      p.W j * hp.density T j x * hp.finish T j x = hp.proposed T j x := by
  have hn : 0 ≤ hp.proposed T j x := mul_nonneg hT.le
    (expect_nonneg fun _ _ => (gain_mem hp T _).1)
  exact safe_div hn (hp.proposed_le hT hx)

end Valid
end Plan

end GaussianTilts.Paper.Balanced.Wrapper
