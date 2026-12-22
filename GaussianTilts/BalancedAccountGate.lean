module
public import GaussianTilts.BalancedAccount

@[expose] public section

/-! Charges under the enlarged density of any same-tape or independently randomized gate event. -/

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal BigOperators
noncomputable section
namespace GaussianTilts.Paper.Balanced.Wrapper

open Arc

variable {d : ℕ} {f : E d → ℝ}

set_option maxHeartbeats 700000

theorem enn_ite (f : ℕ → ℝ≥0∞) (k : ℕ) :
    (∑' i, if k ≤ i then f i else 0) = ∑' i, f (i+k) := by
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
    rw [enn_split (fun i => if k+1 ≤ i then f i else 0)]
    simpa only [Nat.succ_le_succ_iff,ite_eq_right (Nat.not_succ_le_zero _),zero_add,
      Nat.succ_eq_add_one,Nat.add_assoc] using ih (fun i => f (i+1))

theorem pairprice_later {G : Scene d → ℝ≥0∞} (hd : 0 < d) (hf : Measurable f)
    (h : ∀ x, G x ≤ 1) (k : ℕ) :
    (∑' i, pairPrice f (i+k+1) G) ≤ ENNReal.ofReal (0.00502 * 0.00155^k) := by
  apply (tsum_le_tsum (g := fun i => branchMass (i+k+1))
    (fun i => pairprice_unit hd hf _ h)).trans
  simp only [branchMass,amplitude,tsum_add]
  refine (add_le_add (later_bound k) (later_bound k)).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_mono (by linarith)

def gatePrice : ℕ → ℝ
  | 0 => 0.0024
  | j+1 => 0.0000105 * 0.00155^j

theorem gatePrice_pos (i : ℕ) : 0 < gatePrice i := by
  cases i <;> rw [gatePrice] <;> positivity

structure Tested (G : Scene d → ℝ≥0∞) (i : ℕ) : Prop where
  meas : Measurable G
  le : ∀ x, G x ≤ 1
  cap : (∫⁻ x, G x ∂sceneLaw d) ≤ ENNReal.ofReal (survival (quantile i))

variable {G : Scene d → ℝ≥0∞}

theorem gateTest_tested (rearrange : Ehrhard) (hd : 0 < d) (hl : Lip 1 f) (i : ℕ) :
    Tested (gateTest f i) i :=
  ⟨gateTest_meas (lip_one hl).continuous.measurable i,gateTest_unit _ _,
    gate_reference rearrange hd hl _ (quantile_valid i)⟩

theorem first_account (rearrange : Ehrhard) (contract : Caffarelli) (ls : Gross)
    (hd : 0 < d) (hl : Lip 1 f) (hg : Tested G 0) :
    account f G ≤ ENNReal.ofReal (gatePrice 0) := by
  have hf := (lip_one hl).continuous.measurable
  have hw (i b) := weighted_rare rearrange contract ls hd hl i b hg.meas hg.le hg.cap
  have h₁ := (hw 0 false).trans (ENNReal.ofReal_mono first_price₁)
  have h₂ := (hw 0 true).trans (ENNReal.ofReal_mono first_price₂)
  have h₃ := pairprice_le f 1 fun b => (hw 1 b).trans (ENNReal.ofReal_mono (first_price₃ b))
  have h₄ := pairprice_later hd hf hg.le 1
  have h₀ := hg.cap.trans (ENNReal.ofReal_mono first_reference)
  rw [account_decompose hf hg.meas,enn_split (fun i => pairPrice f i G),
    enn_split (fun i => pairPrice f (i+1) G)]
  unfold pairPrice priced at *
  refine (add_le_add (mul_le_mul_right h₀ _) (add_le_add
    (add_le_add (mul_le_mul_right h₁ _) (mul_le_mul_right h₂ _))
    (add_le_add h₃ h₄))).trans ?_
  simp only [branchMass,amplitude,Arc.mass,fast,gatePrice]
  simp (disch := positivity) only [← ENNReal.ofReal_add,← ENNReal.ofReal_mul]
  exact ENNReal.ofReal_mono (by norm_num)

theorem relative_drift (j i : ℕ) (hi : i ≤ j+1) (b : Bool) :
    drift (halfCount fast i) (tilt i b) ≤ 5.415 * 2^j := by
  have h : (1:ℝ) ≤ 2^j := one_le_pow₀ (by norm_num)
  cases i with
  | zero =>
    cases b
    · linarith [first_drift]
    · linarith [second_drift]
  | succ i =>
    refine (drift_at_most (halfCount_pos fast _) (tilt_nonneg _ _)).trans ?_
    have hh := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.le_of_succ_le_succ hi)
    cases b <;> simp only [tilt,s,fast] <;> linarith

theorem rest_account (rearrange : Ehrhard) (contract : Caffarelli) (ls : Gross)
    (hd : 0 < d) (hl : Lip 1 f) (j : ℕ) (hg : Tested G (j+1)) :
    account f G ≤ ENNReal.ofReal (gatePrice (j+1)) := by
  have hf := (lip_one hl).continuous.measurable
  have hw (i b) := weighted_rare rearrange contract ls hd hl i b hg.meas hg.le hg.cap
  let U := ENNReal.ofReal (0.0000029 * 0.00155^j)
  have hsum (i) : pairPrice f i G ≤ branchMass i * U +
      (if j+2 ≤ i then pairPrice f i G else 0) := by
    split
    next => exact le_add_self
    next h =>
      rw [add_zero]
      exact pairprice_le f i fun b => (hw i b).trans (ENNReal.ofReal_mono
        (later_price j (relative_drift j i (by omega) b)))
  have ha := tsum_le_tsum hsum
  rw [tsum_add,ENNReal.tsum_mul_right,enn_ite] at ha
  have hb := ha.trans (add_le_add (mul_le_mul_left mass_sum U)
    (pairprice_later hd hf hg.le (j+1)))
  have hc : survival (quantile (j+1)) ≤ 0.00000001 * 0.00155^j :=
    (later_reference j).trans (mul_le_mul (by norm_num)
      (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (by positivity) (by norm_num))
  rw [account_decompose hf hg.meas]
  refine (add_le_add (mul_le_mul_right (hg.cap.trans (ENNReal.ofReal_mono hc)) _) hb).trans ?_
  unfold U
  rw [gatePrice]
  simp (disch := positivity) only [← ENNReal.ofReal_add,← ENNReal.ofReal_mul]
  exact ENNReal.ofReal_mono (by rw [pow_succ]; linarith [show 0 ≤ (0.00155:ℝ)^j by positivity])

theorem gate_account (rearrange : Ehrhard) (contract : Caffarelli) (ls : Gross)
    (hd : 0 < d) (hl : Lip 1 f) {i : ℕ} (hg : Tested G i) :
    account f G ≤ ENNReal.ofReal (gatePrice i) := by
  cases i with
  | zero => exact first_account rearrange contract ls hd hl hg
  | succ j => exact rest_account rearrange contract ls hd hl j hg

end GaussianTilts.Paper.Balanced.Wrapper
