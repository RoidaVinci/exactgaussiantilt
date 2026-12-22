module
public import GaussianTilts.BalancedAccountGate

@[expose] public section

/-! The count of probes on a potential route, and its square, are dominated by weighted gate indicators. -/

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal BigOperators
noncomputable section
namespace GaussianTilts.Paper.Balanced.Wrapper

open Arc

variable {d : ℕ} {f : E d → ℝ}

open Classical Finset

def parts (f : E d → ℝ) (x : Scene d) (n : ℕ) : ℕ :=
  ∑ i ∈ range n, if reach f x (i+1) then size fast (i+1) else 0

theorem parts_final (f : E d → ℝ) (x : Scene d) :
    extraFee f x = parts f x (limit (track x)+1) := by
  rw [extraFee,length,show limit (track x)+2 = (limit (track x)+1)+1 from rfl,
    sum_range_succ']
  simp [parts]

theorem parts_le (f : E d → ℝ) (x : Scene d) (n : ℕ) :
    (parts f x n:ℝ) ≤ 180 * 4^n := by
  induction n with
  | zero => simp [parts]
  | succ n ih =>
    rw [parts,sum_range_succ,Nat.cast_add,pow_succ]
    rw [parts] at ih
    split
    · linarith [size_bound n, show 0 ≤ (4:ℝ)^n by positivity]
    · rw [Nat.cast_zero]
      linarith [show 0 ≤ (4:ℝ)^n by positivity]

def splitFactor (k : ℕ) : ℝ≥0∞ := if k = 1 then 1 else 2

def extraCoefficient (k i : ℕ) : ℝ :=
  if k = 1 then 180 * 4^i else 97200 * 16^i

theorem extraCoefficient_pos (k i : ℕ) : 0 < extraCoefficient k i := by
  unfold extraCoefficient
  split <;> positivity

theorem split_cost (a b : ℕ) {k : ℕ} (hk : k = 1 ∨ k = 2) :
    ((a + b : ℕ) : ℝ≥0∞)^k ≤ splitFactor k * ((a:ℝ≥0∞)^k + (b:ℝ≥0∞)^k) := by
  rcases hk with rfl|rfl
  · simp [splitFactor]
  have h : (a+b)^2 ≤ 2*(a^2 + b^2) := by
    have hh : ((a:ℤ)+b)^2 ≤ 2*((a:ℤ)^2+b^2) := by nlinarith [sq_nonneg ((a:ℤ)-b)]
    exact_mod_cast hh
  norm_num only [splitFactor,show (2:ℕ) ≠ 1 by decide,ite_false]
  exact_mod_cast h

theorem parts_step {k n : ℕ} (hk : k = 1 ∨ k = 2) (f : E d → ℝ) (x : Scene d) :
    (parts f x (n+1):ℝ≥0∞)^k ≤ (parts f x n:ℝ≥0∞)^k +
      ENNReal.ofReal (extraCoefficient k n) * gateTest f n x := by
  have he : parts f x (n+1) = parts f x n +
      (if reach f x (n+1) then size fast (n+1) else 0) := sum_range_succ _ _
  rw [he]
  split
  next h =>
    rw [gateTest_eq,ite_eq_left (reach_gate f x _ h),mul_one]
    have ha : ((parts f x n:ℝ)+(size fast (n+1):ℝ))^k ≤
        (parts f x n:ℝ)^k + extraCoefficient k n := by
      rcases hk with rfl|rfl
      · simpa [extraCoefficient] using! (size_bound n)
      have hn := parts_le f x n
      have hs := size_bound n
      have hp := (pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) _) hs 2)
      have hq := mul_le_mul hn hs (Nat.cast_nonneg _) (by positivity)
      simp only [extraCoefficient,show (2:ℕ) ≠ 1 by decide,ite_false,
        show (16:ℝ)^n = ((4:ℝ)^n)^2 by rw [← pow_mul,Nat.mul_comm,pow_mul]; norm_num]
      nlinarith
    have hh := ENNReal.ofReal_mono ha
    rw [ENNReal.ofReal_add (by positivity) (extraCoefficient_pos _ _).le,
      ENNReal.ofReal_pow (by positivity),ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity)] at hh
    simpa using hh
  next =>
    rw [add_zero]
    exact le_self_add

def bill (f : E d → ℝ) (k i : ℕ) (x : Scene d) :=
  ENNReal.ofReal (extraCoefficient k i) * gateTest f i x

theorem bill_meas (hf : Measurable f) (k i : ℕ) : Measurable (bill f k i) :=
  measurable_const.mul (gateTest_meas hf i)

theorem extra_le_sum (f : E d → ℝ) (x : Scene d) {k : ℕ} (hk : k = 1 ∨ k = 2) :
    (extraFee f x:ℝ≥0∞)^k ≤ ∑' i, bill f k i x := by
  have ha (n) : (parts f x n:ℝ≥0∞)^k ≤ ∑ i ∈ range n, bill f k i x := by
    induction n with
    | zero => rcases hk with rfl|rfl <;> simp [parts]
    | succ n ih =>
      rw [sum_range_succ]
      exact (parts_step hk f x).trans (add_le_add ih le_rfl)
  rw [parts_final]
  exact (ha _).trans (sum_le_tsum _)

end GaussianTilts.Paper.Balanced.Wrapper
