module

public import GaussianTilts.BalancedPartition
public import Mathlib.Combinatorics.SetFamily.FourFunctions
public import Mathlib.Data.Fin.Tuple.Sort

@[expose] public section

/-! Increasing positive-index lists form a distributive lattice.
The sign statistic is modular on this lattice. -/

open Real Finset
open scoped BigOperators
noncomputable section
namespace GaussianTilts.Paper.Balanced

def lattice (n : ℕ) : Sublattice (Fin n → Fin (2*n)) where
  carrier := {f | StrictMono f}
  supClosed' := by
    intro f hf g hg i j hij
    exact max_lt_max (hf hij) (hg hij)
  infClosed' := by
    intro f hf g hg i j hij
    exact lt_min ((min_le_left _ _).trans_lt (hf hij)) ((min_le_right _ _).trans_lt (hg hij))

abbrev Sorted (n : ℕ) := ↥(lattice n)

variable {n : ℕ}

theorem sorted_mono (f : Sorted n) : StrictMono f.val := f.property

def pattern (f : Sorted n) : Word n :=
  ⟨univ.image f.val, by rw [card_image_of_injective _ (sorted_mono f).injective,
    card_univ, Fintype.card_fin]⟩

def label : Sorted n ≃ Word n where
  toFun := pattern
  invFun ε := ⟨ε.val.orderEmbOfFin ε.property, (ε.val.orderEmbOfFin ε.property).strictMono⟩
  left_inv f := Subtype.ext (orderEmbOfFin_unique (pattern f).property
    (fun i => mem_image_of_mem _ (mem_univ i)) (sorted_mono f)).symm
  right_inv ε := Subtype.ext (ε.val.image_orderEmbOfFin_univ ε.property)

instance sorted_finite (n : ℕ) : Fintype (Sorted n) :=
  Fintype.ofEquiv (Word n) label.symm

theorem statistic_set (ε : Word n) (x : E (2*n)) :
    statistic ε x = (2 * (∑ i ∈ ε.val, x i) - ∑ i, x i) / √(↑(2*n:ℕ):ℝ) := by
  have h : (∑ i, if i ∈ ε.val then x i else 0) = ∑ i ∈ ε.val, x i := by
    rw [← sum_filter]
    simp
  rw [statistic, ← h, mul_sum, ← sum_sub_distrib,Finset.sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [weight,bit]
  split <;> ring

theorem statistic_pattern (f : Sorted n) (x : E (2*n)) :
    statistic (label f) x = (2*(∑ j, x (f.val j)) - ∑ i, x i)/√(↑(2*n:ℕ):ℝ) := by
  rw [statistic_set]
  change (2*(∑ i ∈ univ.image f.val, x i) - ∑ i, x i)/_ = _
  rw [sum_image (sorted_mono f).injective.injOn]

theorem statistic_mono {x : E (2*n)} (hx : Monotone x.ofLp) :
    Monotone fun f : Sorted n => statistic (label f) x := by
  intro f g h
  dsimp only
  rw [statistic_pattern,statistic_pattern]
  exact div_le_div_of_nonneg_right
    (sub_le_sub (mul_le_mul_of_nonneg_left
      (sum_le_sum fun j _ => hx (h j)) (by norm_num)) le_rfl) (by positivity)

theorem statistic_modular (x : E (2*n)) (f g : Sorted n) :
    statistic (label f) x + statistic (label g) x =
      statistic (label (f ⊓ g)) x + statistic (label (f ⊔ g)) x := by
  have h : (∑ j, x (f.val j)) + (∑ j, x (g.val j)) =
      (∑ j, x ((f ⊓ g).val j)) + (∑ j, x ((f ⊔ g).val j)) := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    change _ = x (min (f.val j) (g.val j)) + x (max (f.val j) (g.val j))
    rcases le_total (f.val j) (g.val j) with h|h
    · rw [min_eq_left h,max_eq_right h]
    · rw [min_eq_right h,max_eq_left h,add_comm]
  simp only [statistic_pattern, ← add_div]
  exact congrArg (· / √(↑(2*n:ℕ):ℝ)) (by linarith)

end GaussianTilts.Paper.Balanced
