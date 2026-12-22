module

public import GaussianTilts.AllocPointwise

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Allocation

/-- Slots are numbered from zero. -/
abbrev Slot (j : ℕ) := Fin (2^j)
abbrev Block (j : ℕ) := Slot j → ℝ

variable {j : ℕ} {α : Type*}

def pairing (j : ℕ) : Slot j ⊕ Slot j ≃ Slot (j+1) :=
  finSumFinEquiv.trans (finCongr (by rw [pow_succ, mul_two]))

def leftHalf (x : Slot (j+1) → α) (i : Slot j) := x (pairing j (.inl i))
def rightHalf (x : Slot (j+1) → α) (i : Slot j) := x (pairing j (.inr i))

theorem left_measurable [MeasurableSpace α] :
    Measurable (leftHalf (j := j) (α := α)) :=
  Measurable.of_eval fun _ => measurable_pi_apply _

theorem right_measurable [MeasurableSpace α] :
    Measurable (rightHalf (j := j) (α := α)) :=
  Measurable.of_eval fun _ => measurable_pi_apply _

theorem expect_measurable {ι : Type*} [Fintype ι] [MeasurableSpace α] {f : α → ι → ℝ}
    (hf : ∀ i, Measurable fun x => f x i) : Measurable fun x => 𝔼 i, f x i := by
  simp only [Fintype.expect_eq_sum_div_card]
  exact (Finset.measurable_sum _ fun i _ => hf i).div_const _

theorem split_expect (x : Slot (j+1) → α) (f : α → ℝ) :
    (𝔼 i, f (x i)) = ((𝔼 i, f (leftHalf x i)) + (𝔼 i, f (rightHalf x i)))/2 := by
  simp only [Fintype.expect_eq_sum_div_card, Slot, Fintype.card_fin]
  rw [← (pairing j).sum_comp (fun i => f (x i)), Fintype.sum_sum_type]
  unfold leftHalf rightHalf
  push_cast
  rw [pow_succ]
  field_simp

/-- All inputs in a block are normalized scores. -/
def valid (x : Block j) := ∀ i, 0 < x i

theorem valid.left {x : Block (j+1)} (hx : valid x) : valid (leftHalf x) := fun _ => hx _
theorem valid.right {x : Block (j+1)} (hx : valid x) : valid (rightHalf x) := fun _ => hx _

def avg (x : Block j) := 𝔼 i, x i
def avgY (x : Block j) := 𝔼 i, reward (x i)

theorem avg_pos {x : Block j} (hx : valid x) : 0 < avg x :=
  Finset.expect_pos (fun i _ => hx i) Finset.univ_nonempty

theorem avgY_nonneg (x : Block j) : 0 ≤ avgY x :=
  Finset.expect_nonneg (fun _ _ => reward_nonneg _)

theorem avgY_le {x : Block j} (hx : valid x) : avgY x ≤ avg x :=
  Finset.expect_le_expect fun i _ => reward_le (hx i)

theorem avg_split (x : Block (j+1)) : avg x = (avg (leftHalf x) + avg (rightHalf x))/2 :=
  split_expect x id

theorem avgY_split (x : Block (j+1)) : avgY x = (avgY (leftHalf x) + avgY (rightHalf x))/2 :=
  split_expect x reward

theorem avg_measurable : Measurable (avg (j := j)) :=
  expect_measurable (fun _ => measurable_pi_apply _)

theorem avgY_measurable : Measurable (avgY (j := j)) :=
  expect_measurable (fun _ => reward_measurable.comp (measurable_pi_apply _))

def g (x : Block j) := capped (threshold j) (avgY x)

/-- Accumulated lower bound. The recursion takes the maximum of the fresh
capped average and the mean allocation already made to the two halves. -/
def G : (j : ℕ) → Block j → ℝ
  | 0, x => g x
  | j+1, x => max (g x) ((G j (leftHalf x) + G j (rightHalf x))/2)

def previous : (j : ℕ) → Block j → ℝ
  | 0, _ => 0
  | j+1, x => (G j (leftHalf x) + G j (rightHalf x))/2

def increment (x : Block j) := G j x - previous j x

theorem g_mem (x : Block j) : g x ∈ Set.Icc (0:ℝ) 1 :=
  capped_mem (threshold_pos _) (avgY_nonneg x)

theorem g_measurable : Measurable (g (j := j)) :=
  measurable_const.min (avgY_measurable.div_const _)

theorem G_measurable (j : ℕ) : Measurable (G j) := by
  induction j with
  | zero => exact g_measurable
  | succ j ih =>
    exact g_measurable.max (((ih.comp left_measurable).add
      (ih.comp right_measurable)).div_const _)

theorem previous_measurable (j : ℕ) : Measurable (previous j) := by
  cases j with
  | zero => exact measurable_const
  | succ j =>
    exact (((G_measurable j).comp left_measurable).add
      ((G_measurable j).comp right_measurable)).div_const _

theorem increment_measurable : Measurable (increment (j := j)) :=
  (G_measurable _).sub (previous_measurable _)

theorem G_eq (x : Block j) : G j x = max (g x) (previous j x) := by
  cases j with
  | zero => exact (max_eq_left (g_mem x).1).symm
  | succ => rfl

theorem g_le_G (x : Block j) : g x ≤ G j x := by rw [G_eq]; exact le_max_left _ _

theorem G_mem (x : Block j) : G j x ∈ Set.Icc (0:ℝ) 1 := by
  induction j with
  | zero => exact g_mem x
  | succ j ih =>
    refine ⟨(g_mem _).1.trans (g_le_G x),?_⟩
    rw [G]
    exact max_le (g_mem _).2 (by linarith [(ih (leftHalf x)).2,(ih (rightHalf x)).2])

theorem previous_nonneg (x : Block j) : 0 ≤ previous j x := by
  cases j with
  | zero => exact le_rfl
  | succ j =>
    exact div_nonneg (add_nonneg (G_mem (leftHalf x)).1 (G_mem (rightHalf x)).1) (by norm_num)

theorem increment_mem (x : Block j) : increment x ∈ Set.Icc (0:ℝ) 1 := by
  unfold increment
  refine ⟨sub_nonneg.mpr ?_,(sub_le_self _ (previous_nonneg _)).trans (G_mem x).2⟩
  rw [G_eq]
  exact le_max_right _ _

theorem increment_eq (x : Block j) : increment x = max (g x - previous j x) 0 := by
  rw [increment, G_eq, ← max_sub_sub_right, sub_self]

theorem increment_zero (x : Block 0) : increment x = g x := by
  rw [increment, G, previous, sub_zero]

theorem increment_zero_le {x : Block 0} (hx : valid x) : increment x ≤ 2 * avg x := by
  rw [increment_zero, g, capped, threshold_zero]
  refine (min_le_right _ _).trans ?_
  linarith [avgY_le hx]

def disparity (x : Block (j+1)) := |avgY (leftHalf x) - avgY (rightHalf x)|

theorem disparity_measurable : Measurable (disparity (j := j)) :=
  ((avgY_measurable.comp left_measurable).sub (avgY_measurable.comp right_measurable)).abs

theorem increment_separation {x : Block (j+1)} (hx : valid x) (hi : 0 < increment x) :
    gap j < disparity x ∧ 1/4 < avg x := by
  rw [increment_eq, lt_max_iff] at hi
  have h := lt_of_sub_pos (hi.resolve_right (lt_irrefl _))
  rw [g, avgY_split] at h
  have h₀ : (g (leftHalf x)+g (rightHalf x))/2 ≤ previous (j+1) x :=
    div_le_div_of_nonneg_right (add_le_add (g_le_G _) (g_le_G _)) (by norm_num)
  have hs := separation (avgY_nonneg _) (avgY_nonneg _) h₀ h
  exact ⟨hs.1,hs.2.trans_le ((avgY_split x).symm.trans_le (avgY_le hx))⟩

end GaussianTilts.Allocation
