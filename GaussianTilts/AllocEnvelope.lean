module

public import GaussianTilts.AllocOrbit

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Allocation

variable {j k : ℕ}

def tiltWeight (k : ℕ) : (j : ℕ) → Block j → ℝ
  | 0, _ => 1
  | j+1, x => disparity x^(2*k) + regularizer k j

def orientationNorm (k : ℕ) (x : Block j) :=
  𝔼 σ : Orientation j, tiltWeight k j (turn σ x)

def rho (k : ℕ) (x : Block j) := tiltWeight k j x / orientationNorm k x

theorem tiltWeight_measurable (k j : ℕ) : Measurable (tiltWeight k j) := by
  cases j with
  | zero => exact measurable_const
  | succ j => exact (disparity_measurable.pow_const _).add_const _

theorem orientationNorm_measurable : Measurable (orientationNorm k (j := j)) :=
  expect_measurable fun σ => (tiltWeight_measurable _ _).comp (turn_measurable σ)

theorem rho_measurable : Measurable (rho k (j := j)) :=
  (tiltWeight_measurable k j).div orientationNorm_measurable

theorem tiltWeight_pos (k j : ℕ) (x : Block j) : 0 < tiltWeight k j x := by
  cases j with
  | zero => exact zero_lt_one
  | succ j =>
    exact add_pos_of_nonneg_of_pos ((even_two_mul k).pow_nonneg _) (regularizer_pos _ _)

theorem orientationNorm_pos (k : ℕ) (x : Block j) : 0 < orientationNorm k x :=
  Finset.expect_pos (fun _ _ => tiltWeight_pos _ _ _) Finset.univ_nonempty

theorem rho_pos (k : ℕ) (x : Block j) : 0 < rho k x :=
  div_pos (tiltWeight_pos _ _ _) (orientationNorm_pos _ _)

theorem orientationNorm_turn (k : ℕ) (σ : Orientation j) (x : Block j) :
    orientationNorm k (turn σ x) = orientationNorm k x := by
  simp only [orientationNorm, turn_twice]
  exact expect_toggle σ (fun τ => tiltWeight k j (turn τ x))

theorem rho_zero (k : ℕ) (x : Block 0) : rho k x = 1 := by
  simp [rho, orientationNorm, tiltWeight]

/-- In each orbit, averaging over fair signs gives a density of mass one.
The calculation uses all the sign labels also when a pair has a tie. -/
theorem rho_mean (k : ℕ) (x : Block j) :
    (𝔼 σ : Orientation j, rho k (turn σ x)) = 1 := by
  simp only [rho, orientationNorm_turn]
  rw [← Finset.expect_div]
  exact div_self (orientationNorm_pos _ _).ne'

theorem rho_preserves_invariant (k : ℕ) (x : Block j) (f : Block j → ℝ)
    (hf : ∀ σ : Orientation j, f (turn σ x) = f x) :
    (𝔼 σ : Orientation j, rho k (turn σ x) * f (turn σ x)) = f x := by
  simp only [hf]
  rw [← Finset.expect_mul, rho_mean, one_mul]

/-- W_0=2. Positive levels use p=2k and m=2^j. -/
def weight (k : ℕ) : ℕ → ℝ
  | 0 => 2
  | j+1 => (4 + polynomialConstant k) * regularizer k j / gap j^(2*k)

theorem weight_pos (hk : 0 < k) (j : ℕ) : 0 < weight k j := by
  cases j with
  | zero => unfold weight; norm_num
  | succ j =>
    exact div_pos (mul_pos (add_pos (by norm_num) (polynomialConstant_pos hk))
      (regularizer_pos _ _)) (pow_pos (gap_pos _) _)

theorem orientationNorm_le (hk : 0 < k) {x : Block (j+1)} (hx : valid x)
    (hi : 0 < increment x) :
    orientationNorm k x ≤ (4 + polynomialConstant k) * regularizer k j * avg x := by
  have ha := (increment_separation hx hi).2
  simp only [orientationNorm, tiltWeight, Finset.expect_add_distrib, Fintype.expect_const]
  linarith [orientation_moment hk hx, mul_le_mul_of_nonneg_left ha.le (regularizer_pos k j).le]

/-- The pointwise envelope yields a genuine acceptance probability. -/
theorem envelope (hk : 0 < k) {x : Block j} (hx : valid x) :
    increment x ≤ weight k j * avg x * rho k x := by
  cases j with
  | zero =>
    rw [rho_zero, mul_one, weight]
    exact increment_zero_le hx
  | succ j =>
    rcases eq_or_lt_of_le (increment_mem x).1 with hi|hi
    · rw [← hi]
      exact (mul_pos (mul_pos (weight_pos hk _) (avg_pos hx)) (rho_pos k x)).le
    have hg := (increment_separation hx hi).1
    have hd : gap j^(2*k) ≤ tiltWeight k (j+1) x :=
      le_add_of_le_of_nonneg (pow_le_pow_left₀ (gap_pos j).le hg.le _)
        (regularizer_pos _ _).le
    apply (increment_mem x).2.trans
    rw [rho, ← mul_div_assoc, le_div_iff₀ (orientationNorm_pos _ _), one_mul]
    refine (orientationNorm_le hk hx hi).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hd
      (mul_pos (weight_pos hk _) (avg_pos hx)).le)
    rw [weight]
    have : 0 < gap j := gap_pos j
    field_simp
    exact le_rfl

def accept (k : ℕ) (x : Block j) :=
  increment x / (weight k j * avg x * rho k x)

theorem accept_measurable : Measurable (accept k (j := j)) :=
  increment_measurable.div ((avg_measurable.const_mul _).mul rho_measurable)

theorem accept_mem (hk : 0 < k) {x : Block j} (hx : valid x) :
    accept k x ∈ Set.Icc (0:ℝ) 1 := by
  have h := mul_pos (mul_pos (weight_pos hk j) (avg_pos hx)) (rho_pos k x)
  exact ⟨div_nonneg (increment_mem x).1 h.le, (div_le_one h).mpr (envelope hk hx)⟩

theorem acceptance_identity (hk : 0 < k) {x : Block j} (hx : valid x) :
    avg x * rho k x * accept k x = increment x / weight k j := by
  unfold accept
  have := weight_pos hk j
  have := avg_pos hx
  have := rho_pos k x
  field_simp

/-- The mark and sign choices need not be exposed. Their finite average
is exactly the conditional acceptance probability given the unmarked array. -/
def acceptOrbit (k : ℕ) (x : Block j) :=
  𝔼 σ : Orientation j, rho k (turn σ x) * accept k (turn σ x)

theorem acceptOrbit_measurable : Measurable (acceptOrbit k (j := j)) :=
  expect_measurable fun σ =>
    (rho_measurable.mul accept_measurable).comp (turn_measurable σ)

theorem acceptOrbit_mem (hk : 0 < k) {x : Block j} (hx : valid x) :
    acceptOrbit k x ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨Finset.expect_nonneg ?_,?_⟩
  · intro σ _
    exact mul_nonneg (rho_pos _ _).le (accept_mem hk (hx.turn' σ)).1
  · unfold acceptOrbit
    rw [← rho_mean k x]
    exact Finset.expect_le_expect fun σ _ =>
      mul_le_of_le_one_right (rho_pos _ _).le (accept_mem hk (hx.turn' σ)).2

theorem orbit_identity (hk : 0 < k) {x : Block j} (hx : valid x) :
    avg x * acceptOrbit k x = (𝔼 σ : Orientation j, increment (turn σ x)) / weight k j := by
  rw [acceptOrbit, Finset.mul_expect, Finset.expect_div]
  apply Finset.expect_congr rfl
  intro σ _
  rw [← mul_assoc, ← avg_turn σ x]
  exact acceptance_identity hk (hx.turn' σ)

end GaussianTilts.Allocation
