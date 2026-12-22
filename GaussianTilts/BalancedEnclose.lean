module

public import GaussianTilts.BalancedPrice

@[expose] public section

/-! Rational enclosures for every factor in the finite prefix of the
weight series. The only transcendental bounds are short Taylor sums. -/

open Finset Real
noncomputable section
namespace GaussianTilts.Paper.Balanced.Scheme

def upperExp : Scheme → ℝ
  | base => 1.410579
  | fast => 1.540336

def lowEuler : ℝ := 2.718281

theorem euler_lower : lowEuler ≤ exp 1 := by
  have h := (abs_le.mp (Real.exp_bound (x := 1) (by norm_num)
    (show 0 < 12 by decide))).1
  norm_num [sum_range_succ, Nat.factorial] at h
  unfold lowEuler
  linarith

theorem lowEuler_pos : 0 < lowEuler := by norm_num [lowEuler]

variable (s : Scheme)

theorem exp_shift : exp (s.shift-1) ≤ s.upperExp := by
  apply (Real.exp_bound' (by cases s <;> norm_num [shift])
    (by cases s <;> norm_num [shift]) (show 0 < 10 by decide)).trans
  cases s <;> norm_num [shift,upperExp,sum_range_succ,Nat.factorial]

theorem exp_price {p : ℕ} (hp : 0 < p) :
    exp (s.shift-p) ≤ s.upperExp / lowEuler^(p-1) := by
  have h : s.shift-p = s.shift-1-((p-1:ℕ):ℝ) := by
    rw [Nat.cast_sub hp, Nat.cast_one]
    ring
  rw [h,exp_sub,show exp ((p-1:ℕ):ℝ) = exp 1 ^ (p-1) by simp]
  have he := lowEuler_pos
  have hu := (exp_pos _).trans_le s.exp_shift
  gcongr
  · exact s.exp_shift
  · exact euler_lower

def lowerGap (j : ℕ) :=
  ((s.entries[min j 12]?.getD 0 : ℕ) : ℝ) / 1000 * (0.87055:ℝ)^(j-12)

theorem lowerGap_pos (j : ℕ) : 0 < s.lowerGap j := by
  have h := (s.entry_bounds (min j 12) (min_le_right _ _)).1
  have hl : (0:ℝ) < (s.entries[min j 12]?.getD 0 : ℕ) := by exact_mod_cast h
  unfold lowerGap
  positivity

theorem lowerGap_le (j : ℕ) : s.lowerGap j ≤ s.gap j := by
  unfold lowerGap gap
  gcongr
  exact ratio_lower.le

def upperMass : ℕ → ℝ
  | 0 => s.upperExp / s.start
  | j+1 =>
    let k := s.order (j+1)
    let p := 2*k
    (s.upperExp / lowEuler^(p-1)) * ((p:ℝ)-1)^(p-1) * (p-1).doubleFactorial /
      (2*s.threshold (min j 13) * (s.size j:ℝ)^k * (2*s.lowerGap j)^(p-1))

theorem mass_le_upper (j : ℕ) : s.mass j ≤ s.upperMass j := by
  cases j with
  | zero => exact div_le_div_of_nonneg_right s.exp_shift s.start_pos.le
  | succ j =>
    have hm := s.size_pos j
    have hk := s.order_pos (j+1)
    have hp : (1:ℝ) < (↑(2*s.order (j+1):ℕ):ℝ) :=
      by exact_mod_cast (by omega : 1 < 2*s.order (j+1))
    have hcut := s.cutoff_ge
    have hth := s.threshold_pos (min j 13)
    have hth' := s.threshold_pos (min j (s.cutoff-1))
    have hgap := s.lowerGap_pos j
    have hU := (exp_pos _).trans_le s.exp_shift
    have he := lowEuler_pos
    dsimp only [mass,upperMass,price]
    gcongr
    · exact s.exp_price (by omega)
    · exact s.threshold_strict.monotone (by omega)
    · exact s.lowerGap_le _

def upperTerm (r j : ℕ) := (s.size j:ℝ)^r * s.upperMass j

theorem term_le_upper (r j : ℕ) : s.term r j ≤ s.upperTerm r j :=
  mul_le_mul_of_nonneg_left (s.mass_le_upper j) (by positivity)

theorem multiplier_bound (r : ℕ) : multiplier r ≤ (2:ℝ)^r * 0.165 := by
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (pow_le_pow_left₀ ratio_pos.le ratio_upper.le 13).trans (by norm_num)

def upperTail (r : ℕ) := s.upperTerm r s.cutoff / (1 - 2^r * 0.165)

theorem tail_upper {r : ℕ} (hr : r ≤ 2) :
    (∑' j, s.term r (j+s.cutoff)) ≤ s.upperTail r := by
  have hp : 0 < 1 - (2:ℝ)^r * 0.165 := by interval_cases r <;> norm_num
  have hs : 0 ≤ s.term r s.cutoff := mul_nonneg (by positivity) (s.mass_pos _).le
  have hu := hs.trans (s.term_le_upper _ _)
  rw [term_tail_sum _ hr,upperTail]
  gcongr
  · exact s.term_le_upper _ _
  · exact multiplier_bound _

def upperTotal (r : ℕ) := (∑ j ∈ range s.cutoff, s.upperTerm r j) + s.upperTail r

theorem total_upper {r : ℕ} (hr : r ≤ 2) :
    (∑' j, s.term r j) ≤ s.upperTotal r := by
  rw [← (s.term_summable hr).sum_add_tsum_nat_add s.cutoff]
  exact add_le_add (sum_le_sum fun _ _ => s.term_le_upper _ _) (s.tail_upper hr)

end GaussianTilts.Paper.Balanced.Scheme
