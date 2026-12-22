module

public import GaussianTilts.BalancedThreshold

@[expose] public section

/-! The geometric continuation retains the preceding threshold. -/

open Finset Real
open scoped BigOperators
noncomputable section
namespace GaussianTilts.Paper.Balanced.Scheme

theorem price_mono {m k : ℕ} {a b c Δ : ℝ} (hm : 0 < m) (hk : 0 < k)
    (hΔ : 0 < Δ) (hb : 0 < b) (hbc : b ≤ c) :
    price a c Δ m k ≤ price a b Δ m k := by
  have hr : (1:ℝ) < (↑(2*k:ℕ):ℝ) := by exact_mod_cast (by omega : 1 < 2*k)
  dsimp only [price]
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  gcongr

theorem ratio_identity : (2:ℝ)^4 * ratio^7 * ratio^13 = 1 := by
  rw [mul_assoc, ← pow_add, show 7+13 = 5*4 by decide, pow_mul, ratio_fifth]
  norm_num

theorem ratio_thirteen : ratio^13 = (2:ℝ)^(-(13:ℝ)/5) := by
  rw [ratio,← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
  norm_num

theorem price_step (a b Δ : ℝ) (m : ℕ) :
    price a b (Δ*ratio) (m*2) 4 = ratio^13 * price a b Δ m 4 := by
  have hi : ((2:ℝ)^4 * ratio^7)⁻¹ = ratio^13 := inv_eq_of_mul_eq_one_right ratio_identity
  have he : 2*b*((m:ℝ)*2)^4*(2*(Δ*ratio))^7 =
      (2*b*(m:ℝ)^4*(2*Δ)^7)*(2^4*ratio^7) := by ring
  dsimp only [price]
  rw [Nat.cast_mul m 2,Nat.cast_ofNat, show 2*4-1 = 7 by decide,
    he, ← div_div, div_eq_mul_inv _ ((2:ℝ)^4 * ratio^7), hi, mul_comm]

variable (s : Scheme)

theorem order_pos (j : ℕ) : 0 < s.order j := by
  cases s <;> simp only [order] <;> split_ifs <;> norm_num

theorem size_pos (j : ℕ) : 0 < s.size j := by
  cases s <;> simp only [size,initial] <;> positivity

theorem size_succ (j : ℕ) : s.size (j+1) = s.size j * 2 := by
  rw [size,size,pow_succ,mul_assoc]

theorem cutoff_ge : 14 ≤ s.cutoff := by cases s <;> decide

theorem order_tail {j : ℕ} (hj : s.cutoff ≤ j) : s.order j = 4 := by
  cases s <;> simp only [cutoff,order] at * <;> split_ifs <;> omega

theorem mass_pos (j : ℕ) : 0 < s.mass j := by
  cases j with
  | zero => exact initialPrice_pos _ s.start_pos
  | succ j => exact price_pos (s.size_pos j) (s.order_pos _) _ (s.threshold_pos _) (s.gap_bounds j).1

theorem mass_dom (j : ℕ) :
    price s.shift (s.threshold j) (s.gap j) (s.size j) (s.order (j+1)) ≤ s.mass (j+1) :=
  price_mono (s.size_pos _) (s.order_pos _) (s.gap_bounds _).1 (s.threshold_pos _)
    (s.threshold_strict.monotone (min_le_left _ _))

theorem mass_tail (j : ℕ) (hj : s.cutoff ≤ j) :
    s.mass (j+1) = ratio^13 * s.mass j := by
  have hv := s.cutoff_ge
  cases j with
  | zero => omega
  | succ j =>
    rw [mass, mass, min_eq_right (by omega : s.cutoff-1 ≤ j.succ),
      min_eq_right (by omega : s.cutoff-1 ≤ j), order_tail s (by omega),
      order_tail s hj, size_succ, gap_tail _ j (by omega), price_step]

def term (r j : ℕ) := (s.size j:ℝ)^r * s.mass j

def multiplier (r : ℕ) := (2:ℝ)^r * ratio^13

theorem multiplier_pos (r : ℕ) : 0 < multiplier r :=
  mul_pos (by positivity) (pow_pos ratio_pos _)

theorem multiplier_lt {r : ℕ} (hr : r ≤ 2) : multiplier r < 1 := by
  calc
    _ ≤ (2:ℝ)^2 * (0.87056:ℝ)^13 := mul_le_mul
      (pow_le_pow_right₀ (by norm_num) hr)
      (pow_le_pow_left₀ ratio_pos.le ratio_upper.le _) (pow_pos ratio_pos _).le (by positivity)
    _ < _ := by norm_num

theorem term_tail (r n : ℕ) :
    s.term r (n+s.cutoff) = s.term r s.cutoff * multiplier r ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show n.succ + s.cutoff = n+s.cutoff+1 by omega, pow_succ, ← mul_assoc, ← ih]
    unfold term multiplier
    rw [s.size_succ, Nat.cast_mul, Nat.cast_ofNat, s.mass_tail _ (by omega),mul_pow]
    ring

theorem term_summable {r : ℕ} (hr : r ≤ 2) : Summable (s.term r) := by
  rw [← summable_nat_add_iff s.cutoff]
  simp only [term_tail]
  exact (summable_geometric_of_lt_one (multiplier_pos r).le (multiplier_lt hr)).mul_left _

theorem term_tail_sum {r : ℕ} (hr : r ≤ 2) :
    (∑' n, s.term r (n+s.cutoff)) = s.term r s.cutoff / (1 - multiplier r) := by
  simp only [term_tail, tsum_mul_left, tsum_geometric_of_lt_one
    (multiplier_pos r).le (multiplier_lt hr), div_eq_mul_inv]

theorem term_total {r : ℕ} (hr : r ≤ 2) :
    (∑' j, s.term r j) =
      (∑ j ∈ range s.cutoff, s.term r j) + s.term r s.cutoff / (1 - multiplier r) := by
  rw [← (s.term_summable hr).sum_add_tsum_nat_add s.cutoff,term_tail_sum _ hr]

theorem valid : s.Valid := by
  refine ⟨⟨s.limit,s.limit_lt,s.threshold_limit⟩,fun j =>
    ⟨(s.gap_bounds j).1,s.gap_lt j,s.threshold_lt j⟩, s.mass_pos,fun j =>
    ⟨s.order_pos j,s.size_pos j⟩,s.mass_dom,fun j hj => ?_,?_,?_,s.term_summable le_rfl⟩
  · rw [s.mass_tail _ hj,ratio_thirteen]
  · simpa [funext (show ∀ j, s.term 0 j = s.mass j by intro j; simp [term]),
      funext (show ∀ j, s.term 1 j = (s.size j:ℝ)*s.mass j by intro j; simp [term])] using s.term_summable (show 0 ≤ 2 by decide)
  · simpa [funext (show ∀ j, s.term 0 j = s.mass j by intro j; simp [term]),
      funext (show ∀ j, s.term 1 j = (s.size j:ℝ)*s.mass j by intro j; simp [term])] using s.term_summable (show 1 ≤ 2 by decide)

end GaussianTilts.Paper.Balanced.Scheme
