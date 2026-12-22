module

public import GaussianTilts.BalancedWrapper
public import GaussianTilts.BalancedThinning
public import GaussianTilts.AllocArrays

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Paper.Balanced.Wrapper

/-! The dyadic blocks may start at any positive size. Every slot is
a complete independent copy of the forward tape. -/

namespace Plan
variable {p : Plan} {j : ℕ} {U : Type*} {T : ℝ}

abbrev Slot (p : Plan) (j : ℕ) := Fin (p.size j)
abbrev Scores (p : Plan) (j : ℕ) := p.Slot j → ℝ

theorem Valid.size_pos (hp : p.Valid) (j : ℕ) : 0 < p.size j :=
  Nat.mul_pos hp.n (pow_pos (by norm_num) _)

theorem Valid.b_pos (hp : p.Valid) (j : ℕ) : 0 < p.b j :=
  (hp.thresholds j).1.trans_le (hp.thresholds j).2.1

theorem Valid.order_pos (_hp : p.Valid) (j : ℕ) : 0 < p.order j := by
  unfold order
  split <;> norm_num

theorem double (p : Plan) (j : ℕ) : p.size (j+1) = p.size j + p.size j := by
  simp [size,pow_succ,mul_add,mul_two]

def pairing (p : Plan) (j : ℕ) : p.Slot j ⊕ p.Slot j ≃ p.Slot (j+1) :=
  finSumFinEquiv.trans (finCongr (p.double j).symm)

def left (p : Plan) (j : ℕ) (x : p.Slot (j+1) → U) (i : p.Slot j) :=
  x (p.pairing j (.inl i))

def right (p : Plan) (j : ℕ) (x : p.Slot (j+1) → U) (i : p.Slot j) :=
  x (p.pairing j (.inr i))

def rows (p : Plan) (j : ℕ) (x : p.Scores (j+1)) : Block (p.size j) :=
  fun i t => if t then p.right j x i else p.left j x i

theorem split_avg (x : p.Scores (j+1)) (g : ℝ → ℝ) :
    (𝔼 i, g (x i)) = ((𝔼 i, g (p.left j x i)) + (𝔼 i, g (p.right j x i)))/2 := by
  simp only [Fintype.expect_eq_sum_div_card,Slot,Fintype.card_fin]
  rw [← (p.pairing j).sum_comp (fun i => g (x i)),Fintype.sum_sum_type,p.double]
  unfold left right
  push_cast
  rw [← two_mul]
  field_simp

theorem rows_mean (x : p.Scores (j+1)) : mean (p.rows j x) = 𝔼 i, x i :=
  (split_avg x id).symm

def cut (p : Plan) (T : ℝ) (j : ℕ) (x : p.Scores j) :=
  cap (p.b j) (initialReward p.a T x)

def G (p : Plan) (T : ℝ) : (j : ℕ) → p.Scores j → ℝ
  | 0, x => p.cut T 0 x
  | j+1, x => max (p.cut T (j+1) x) ((G p T j (p.left j x)+G p T j (p.right j x))/2)

def prior (p : Plan) (T : ℝ) : (j : ℕ) → p.Scores j → ℝ
  | 0, _ => 0
  | j+1, x => (p.G T j (p.left j x)+p.G T j (p.right j x))/2

def gain (p : Plan) (T : ℝ) (j : ℕ) (x : p.Scores j) := p.G T j x - p.prior T j x

theorem cut_mem (hp : p.Valid) (T : ℝ) (x : p.Scores j) : p.cut T j x ∈ Icc (0:ℝ) 1 :=
  ⟨le_min zero_le_one (div_nonneg (Finset.expect_nonneg fun _ _ => reward_nn _ _ _)
    (hp.b_pos _).le),min_le_left _ _⟩

theorem G_eq (hp : p.Valid) (T : ℝ) (x : p.Scores j) :
    p.G T j x = max (p.cut T j x) (p.prior T j x) := by
  cases j with
  | zero => exact (max_eq_left (cut_mem hp T x).1).symm
  | succ j => rfl

theorem cut_le (hp : p.Valid) (T : ℝ) (x : p.Scores j) :
    p.cut T j x ≤ p.G T j x := by rw [G_eq hp]; exact le_max_left _ _

theorem prior_le (hp : p.Valid) (T : ℝ) (x : p.Scores j) :
    p.prior T j x ≤ p.G T j x := by rw [G_eq hp]; exact le_max_right _ _

theorem G_mem (hp : p.Valid) (T : ℝ) (x : p.Scores j) : p.G T j x ∈ Icc (0:ℝ) 1 := by
  refine ⟨(cut_mem hp T x).1.trans (cut_le hp T x),?_⟩
  induction j with
  | zero => exact (cut_mem hp T x).2
  | succ j ih =>
    rw [G]
    exact max_le (cut_mem hp T x).2 (by linarith [ih (p.left j x),ih (p.right j x)])

theorem prior_mem (hp : p.Valid) (T : ℝ) (x : p.Scores j) : p.prior T j x ∈ Icc (0:ℝ) 1 := by
  refine ⟨?_,(prior_le hp T x).trans (G_mem hp T x).2⟩
  cases j with
  | zero => exact le_rfl
  | succ j =>
    exact div_nonneg (add_nonneg (G_mem hp T _).1 (G_mem hp T _).1) (by norm_num)

theorem gain_mem (hp : p.Valid) (T : ℝ) (x : p.Scores j) : p.gain T j x ∈ Icc (0:ℝ) 1 :=
  ⟨sub_nonneg.mpr (prior_le hp T x),
    (sub_le_self _ (prior_mem hp T x).1).trans (G_mem hp T x).2⟩

@[simp] theorem gain_zero (T : ℝ) (x : p.Scores 0) : p.gain T 0 x = p.cut T 0 x := by
  simp [gain,G,prior]

theorem gain_succ (hp : p.Valid) (T : ℝ) (x : p.Scores (j+1)) :
    p.gain T (j+1) x = increment (p.b j) (p.gap j) (p.prior T (j+1) x)
      (rewards p.a T (p.rows j x)) := by
  rw [gain,G_eq hp,← max_sub_sub_right,sub_self,increment,
    show p.b j + p.gap j = p.b (j+1) by unfold gap; ring,cut,initialReward,
    split_avg]
  rfl

theorem prior_lower (hp : p.Valid) (T : ℝ) (x : p.Scores (j+1)) :
    previous (p.b j) (rewards p.a T (p.rows j x)) ≤ p.prior T (j+1) x :=
  div_le_div_of_nonneg_right (add_le_add (cut_le hp T (p.left j x))
    (cut_le hp T (p.right j x))) (by norm_num)

end Plan

end GaussianTilts.Paper.Balanced.Wrapper
