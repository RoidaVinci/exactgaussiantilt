module

public import GaussianTilts.AllocBlock

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Allocation

/-! Pair swaps form the elementary abelian group of orientations. -/
variable {j : ℕ} {α : Type*}

def flipIndex (σ : Slot j → Bool) : Slot j ⊕ Slot j → Slot j ⊕ Slot j
  | .inl i => if σ i then .inr i else .inl i
  | .inr i => if σ i then .inl i else .inr i

theorem flipIndex_flipIndex (σ τ : Slot j → Bool) (i : Slot j ⊕ Slot j) :
    flipIndex σ (flipIndex τ i) = flipIndex (toggle σ τ) i := by
  cases i with
  | inl i => cases hs : σ i <;> cases ht : τ i <;> simp [flipIndex,toggle,hs,ht]
  | inr i => cases hs : σ i <;> cases ht : τ i <;> simp [flipIndex,toggle,hs,ht]

theorem flipIndex_self (σ : Slot j → Bool) (i : Slot j ⊕ Slot j) :
    flipIndex σ (flipIndex σ i) = i := by
  cases i with
  | inl i => cases hs : σ i <;> simp [flipIndex,hs]
  | inr i => cases hs : σ i <;> simp [flipIndex,hs]

def perm (σ : Slot j → Bool) : Equiv.Perm (Slot (j+1)) :=
  ((pairing j).symm.trans (Equiv.ofBijective (flipIndex σ)
    (Function.Involutive.bijective (flipIndex_self σ)))).trans (pairing j)

theorem perm_apply (σ : Slot j → Bool) (i : Slot (j+1)) :
    perm σ i = pairing j (flipIndex σ ((pairing j).symm i)) := rfl

theorem perm_perm (σ τ : Slot j → Bool) (i : Slot (j+1)) :
    perm σ (perm τ i) = perm (toggle σ τ) i := by
  simp only [perm_apply, Equiv.symm_apply_apply,flipIndex_flipIndex]

theorem perm_self (σ : Slot j → Bool) (i : Slot (j+1)) :
    perm σ (perm σ i) = i := by
  simp only [perm_apply, Equiv.symm_apply_apply,flipIndex_self, Equiv.apply_symm_apply]

abbrev Orientation (j : ℕ) := Slot (j-1) → Bool

/-- The redundant sign at j=0 has no effect. -/
def turnPerm : (j : ℕ) → Orientation j → Equiv.Perm (Slot j)
  | 0, _ => Equiv.refl _
  | j+1, σ => perm (j := j) σ

def turn (σ : Orientation j) (x : Slot j → α) : Slot j → α :=
  fun i => x (turnPerm j σ i)

theorem turn_measurable [MeasurableSpace α] (σ : Orientation j) :
    Measurable (turn (α := α) σ) :=
  Measurable.of_eval fun _ => measurable_pi_apply _

theorem turn_twice (σ τ : Orientation j) (x : Slot j → α) :
    turn τ (turn σ x) = turn (toggle σ τ) x := by
  cases j with
  | zero => rfl
  | succ j =>
    ext i
    exact congrArg x (perm_perm (j := j) σ τ i)

theorem turn_self (σ : Orientation j) (x : Slot j → α) :
    turn σ (turn σ x) = x := by
  cases j with
  | zero => rfl
  | succ j =>
    ext i
    exact congrArg x (perm_self (j := j) σ i)

theorem valid.turn' {x : Block j} (hx : valid x) (σ : Orientation j) :
    valid (turn σ x) := fun _ => hx _

theorem avg_turn (σ : Orientation j) (x : Block j) : avg (turn σ x) = avg x :=
  Fintype.expect_equiv (turnPerm j σ) _ _ fun _ => rfl

theorem left_turn (σ : Orientation (j+1)) (x : Slot (j+1) → α) (i : Slot j) :
    leftHalf (turn σ x) i = if σ i then rightHalf x i else leftHalf x i := by
  cases h : σ i <;> simp [leftHalf, rightHalf, turn,turnPerm,perm_apply,flipIndex,h]

theorem right_turn (σ : Orientation (j+1)) (x : Slot (j+1) → α) (i : Slot j) :
    rightHalf (turn σ x) i = if σ i then leftHalf x i else rightHalf x i := by
  cases h : σ i <;> simp [leftHalf, rightHalf, turn,turnPerm,perm_apply,flipIndex,h]

def differences (x : Block (j+1)) (i : Slot j) :=
  reward (leftHalf x i) - reward (rightHalf x i)

theorem disparity_turn (σ : Orientation (j+1)) (x : Block (j+1)) :
    disparity (turn σ x) = |𝔼 i, sign (σ i) * differences x i| := by
  rw [disparity, avgY, avgY, ← Finset.expect_sub_distrib]
  congr 1
  refine Finset.expect_congr rfl ?_
  intro i _
  rw [left_turn, right_turn]
  cases h : σ i <;> simp [sign,differences]

def regularizer (k j : ℕ) : ℝ := (((2:ℝ)^j)^k)⁻¹

theorem regularizer_pos (k j : ℕ) : 0 < regularizer k j := by
  unfold regularizer
  positivity

def polynomialConstant (k : ℕ) :=
  2 * expFactor (2*k) * ((2*k-1).doubleFactorial : ℝ)

theorem polynomialConstant_pos {k : ℕ} (hk : 0 < k) : 0 < polynomialConstant k := by
  have hd := Nat.doubleFactorial_pos (2*k-1)
  have he := expFactor_pos (by omega : 0 < 2*k)
  unfold polynomialConstant
  positivity

theorem orientation_moment {k : ℕ} (hk : 0 < k) {x : Block (j+1)} (hx : valid x) :
    (𝔼 σ : Orientation (j+1), disparity (turn σ x)^(2*k)) ≤
      polynomialConstant k * regularizer k j * avg x := by
  have h₁ : (𝔼 i, differences x i^(2*k)) ≤ expFactor (2*k) *
      (avg (leftHalf x) + avg (rightHalf x)) := by
    rw [avg,avg,← Finset.expect_add_distrib, Finset.mul_expect]
    apply Finset.expect_le_expect
    intro i _
    rw [← (even_two_mul k).pow_abs]
    exact diff_power (by omega) (hx.left i) (hx.right i)
  simp_rw [disparity_turn]
  refine (fair_average_moment (differences x) k).trans ?_
  refine (mul_le_mul_of_nonneg_left h₁ (by positivity)).trans ?_
  rw [avg_split]
  simp only [polynomialConstant,regularizer,Slot,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat]
  exact le_of_eq (by ring)

end GaussianTilts.Allocation
