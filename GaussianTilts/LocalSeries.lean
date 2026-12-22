module

public import GaussianTilts.LocalRhoOrder
public import GaussianTilts.LocalTree

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Local

/-! Dimension-free summability of the loss, score and work envelopes.
The work estimate deliberately charges all ancestor tests in either direction. -/

def workCap (i : ℕ) : ℕ := 4 + 4*(i+1)*rows i

theorem amp_ge_index (i : ℕ) : (i:ℝ)+1 ≤ (amp i)^2 := by
  have hn : (i:ℝ)+1 ≤ (2:ℝ)^i := by exact_mod_cast (Nat.lt_two_pow_self (n := i))
  have h : (i:ℝ)+1 ≤ amp i := by unfold amp; linarith
  nlinarith [amp_ge i]

theorem workCap_pos (i : ℕ) : 0 < workCap i := by unfold workCap; positivity

theorem workCap_le (i : ℕ) : (workCap i:ℝ) ≤ 16*((amp i)^2)^2 := by
  have ha := amp_ge_index i
  have hb : (1:ℝ) ≤ (amp i)^2 := by linarith [Nat.cast_nonneg (α := ℝ) i]
  unfold workCap
  push_cast
  rw [rows_real]
  have hp := mul_le_mul ha (show 1+2*(amp i)^2 ≤ 3*(amp i)^2 by linarith)
    (by positivity) (by positivity)
  nlinarith

theorem exp_amp_summable {c : ℝ} (hc : 0 < c) :
    Summable (fun i => Real.exp (-c*(amp i)^2)) := by
  refine (summable_geometric_of_lt_one (Real.exp_pos (-c)).le
    (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hc))).of_nonneg_of_le
      (fun i => (Real.exp_pos _).le) (fun i => ?_)
  rw [← Real.exp_natCast_mul, Real.exp_le_exp, mul_comm (i:ℝ)]
  exact mul_le_mul_of_nonpos_left (by linarith [amp_ge_index i]) (by linarith)

theorem power_exp_aux {x q c : ℝ} (hx : 0 < x) (hq : 0 < q) (hc : 0 < c) :
    x^q * Real.exp (-c*x) ≤ (2*q/c)^q * Real.exp (-(c/2)*x) := by
  let B := 2*q/c
  have hB : 0 < B := by unfold B; positivity
  have h := Real.log_le_sub_one_of_pos (div_pos hx hB)
  rw [Real.log_div hx.ne' hB.ne'] at h
  have haux : q * (x / B) = c*x/2 := by unfold B; field_simp
  rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_mul (by positivity)
    (Real.exp_pos _).ne', Real.log_mul (by positivity) (Real.exp_pos _).ne',
    Real.log_rpow hx, Real.log_rpow hB, Real.log_exp, Real.log_exp]
  linarith [mul_le_mul_of_nonneg_left h hq.le]

theorem power_exp_summable {q c : ℝ} (hq : 0 < q) (hc : 0 < c) :
    Summable (fun i => ((amp i)^2)^q * Real.exp (-c*(amp i)^2)) := by
  refine ((exp_amp_summable (show 0 < c/2 by positivity)).mul_left
    ((2*q/c)^q)).of_nonneg_of_le (fun i => by positivity) (fun i => ?_)
  exact power_exp_aux (pow_pos (amp_pos i) _) hq hc

theorem work_exp_summable {q c : ℝ} (hq : 0 < q) (hc : 0 < c) :
    Summable (fun i => (workCap i:ℝ)^q * Real.exp (-c*(amp i)^2)) := by
  refine ((power_exp_summable (show 0 < 2*q by positivity) hc).mul_left
    ((16:ℝ)^q)).of_nonneg_of_le (fun i => by positivity) (fun i => ?_)
  rw [← mul_assoc, Real.rpow_mul (sq_nonneg _), Real.rpow_two,
    ← Real.mul_rpow (by norm_num) (by positivity)]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity) (workCap_le i) hq.le)
    (Real.exp_pos _).le

theorem loss_summable : Summable loss := by
  have ht := ((exp_amp_summable (by norm_num : (0:ℝ) < 1/100)).add
    (power_exp_summable zero_lt_one (by norm_num : (0:ℝ) < 1/100))).mul_left 2
  refine ht.congr fun i => ?_
  rw [loss, Real.rpow_one]
  ring_nf

theorem coeff_summable : Summable coeff := by
  refine (exp_amp_summable (by norm_num : (0:ℝ) < 1/125)).congr (fun i => ?_)
  rw [coeff]
  ring_nf

theorem scoreEnvelope_summable : Summable scoreEnvelope :=
  (exp_amp_summable (by norm_num : (0:ℝ) < 0.004)).mul_left _

theorem work_coeff_summable {q : ℝ} (hq : 0 < q) :
    Summable (fun i => coeff i * (workCap i:ℝ)^q) := by
  refine (work_exp_summable hq (by norm_num : (0:ℝ) < 1/125)).congr fun i => ?_
  rw [coeff]
  ring_nf

def logCost := 1 + 0.02*(amp 0)^2 + ∑' i, loss i
def interiorCost := Real.exp 2 * ∑' i, scoreEnvelope i
def reverseCap := 1 + 2*Real.exp 2 * ∑' i, coeff i

theorem logCost_pos : 0 < logCost := by
  have h : 0 ≤ ∑' i, loss i := tsum_nonneg (fun i => (loss_pos i).le)
  unfold logCost
  positivity

theorem sum_loss_le (d : ℕ) :
    (∑ i ∈ Finset.range (lastLevel d+1), loss i) ≤ ∑' i, loss i :=
  loss_summable.sum_le_tsum _ fun _ _ => (loss_pos _).le

end GaussianTilts.Local
