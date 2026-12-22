module

public import GaussianTilts.Additional
public import GaussianTilts.Basic
public import Mathlib.Logic.Equiv.Fintype

@[expose] public section

open Finset
open scoped BigOperators
noncomputable section
namespace GaussianTilts.Paper.Balanced

variable {n : ℕ}

instance word_nonempty : Nonempty (Word n) := by
  obtain ⟨s,hs⟩ := (powersetCard_nonempty (s := (univ : Finset (Fin (2*n)))) (n := n)).mpr
    (by simp; omega)
  exact ⟨s,(mem_powersetCard.mp hs).2⟩

theorem bit_mem (ε : Word n) (i : Fin (2*n)) : bit ε i = 1 ∨ bit ε i = -1 := by
  unfold bit
  split <;> simp

theorem bit_sq (ε : Word n) (i : Fin (2*n)) : bit ε i ^ 2 = 1 := by
  rcases bit_mem ε i with h|h <;> norm_num [h]

theorem bit_abs (ε : Word n) (i : Fin (2*n)) : |bit ε i| = 1 := by
  rcases bit_mem ε i with h|h <;> simp [h]

theorem card_complement (ε : Word n) : (ε.valᶜ).card = n := by
  rw [card_compl, Fintype.card_fin, ε.property]
  omega

theorem sum_bits {M : Type*} [AddCommMonoid M] (ε : Word n) (f : ℝ → M) :
    (∑ i, f (bit ε i)) = n • f 1 + n • f (-1) := by
  rw [← sum_add_sum_compl ε.val, sum_congr rfl (g := fun _ => f 1)
    (fun i hi => by simp [bit,hi]), sum_congr (s₂ := ε.valᶜ) rfl (g := fun _ => f (-1))
    (fun i hi => by simp [bit,mem_compl.mp hi]), sum_const, sum_const, ε.property,
    card_complement]

theorem prod_bits {M : Type*} [CommMonoid M] (ε : Word n) (f : ℝ → M) :
    (∏ i, f (bit ε i)) = (f 1 * f (-1))^n := by
  rw [← prod_mul_prod_compl ε.val, prod_congr rfl (g := fun _ => f 1)
    (fun i hi => by simp [bit,hi]), prod_congr (s₂ := ε.valᶜ) rfl (g := fun _ => f (-1))
    (fun i hi => by simp [bit,mem_compl.mp hi]), prod_const, prod_const, ε.property,
    card_complement, mul_pow]

theorem bit_sum (ε : Word n) : ∑ i, bit ε i = 0 := by
  simpa using sum_bits ε id

/-- Relabeling the positions acts bijectively on the balanced patterns. -/
def permuteWord (σ : Equiv.Perm (Fin (2*n))) : Equiv.Perm (Word n) :=
  σ.finsetCongr.subtypeEquiv (by simp [Equiv.finsetCongr_apply])

theorem bit_permute (σ : Equiv.Perm (Fin (2*n))) (ε : Word n) (i : Fin (2*n)) :
    bit (permuteWord σ ε) (σ i) = bit ε i := by
  change (if σ i ∈ ε.val.map σ.toEmbedding then (1:ℝ) else -1) = _
  simp [bit]

theorem word_transitive (ε δ : Word n) :
    ∃ σ : Equiv.Perm (Fin (2*n)), permuteWord σ ε = δ := by
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_map_finset_eq ε.val δ.val
    (ε.property.trans δ.property.symm)
  exact ⟨σ, Subtype.ext hσ⟩

def opposite (ε : Word n) : Word n := ⟨ε.valᶜ, card_complement ε⟩

theorem bit_opposite (ε : Word n) (i : Fin (2*n)) : bit (opposite ε) i = -bit ε i := by
  by_cases hi : i ∈ ε.val <;> simp [opposite, bit, hi]

/-- Equal-size sets of positions give the same product moment under fair signs. -/
theorem exchangeable_prod {s t : Finset (Fin (2*n))} (h : s.card = t.card) :
    (𝔼 δ : Word n, ∏ i ∈ s, bit δ i) = (𝔼 δ : Word n, ∏ i ∈ t, bit δ i) := by
  obtain ⟨σ,rfl⟩ := Equiv.Perm.exists_map_finset_eq s t h
  refine Fintype.expect_equiv (permuteWord σ) _ _ fun δ => ?_
  simp [prod_map, bit_permute]

end GaussianTilts.Paper.Balanced
