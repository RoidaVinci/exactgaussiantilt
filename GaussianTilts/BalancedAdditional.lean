module
public import GaussianTilts.BalancedFresh

@[expose] public section

/-! Applying a nonnegative pool density to one fresh record and summing its weighted potential gate probabilities. -/

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal BigOperators
noncomputable section
namespace GaussianTilts.Paper.Balanced.Wrapper

open Arc

variable {d : ℕ} {f : E d → ℝ}

open Classical
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 520000

theorem additional_le (hd : 0 < d) (hf : Measurable f) {L : Pool d → ℝ≥0∞}
    (hL : Measurable L) {k : ℕ} (hk : k = 1 ∨ k = 2) :
    (values hf).additional f (forwardLaw d) L k ≤
      splitFactor k * ((48:ℝ≥0∞)^k * core f L (fun _ => 1) +
        ∑' i, ENNReal.ofReal (extraCoefficient k i) * core f L (gateChance f i)) := by
  let := forward_probability hd
  have hj : splitFactor k ≠ ⊤ := by unfold splitFactor; split <;> simp
  let A := fun z => (48:ℝ≥0∞)^k * (selectedWeight f L z * 1)
  let B := fun i z => ENNReal.ofReal (extraCoefficient k i) *
      (selectedWeight f L z * gateChance f i z)
  have ha : Measurable A := measurable_const.mul ((selectedWeight_meas hf hL).mul measurable_const)
  have hb (i) : Measurable (B i) :=
    measurable_const.mul ((selectedWeight_meas hf hL).mul (gateChance_meas hd hf _))
  have he : (∫⁻ z, splitFactor k * (A z + ∑' i, B i z) ∂poolLaw d) =
      splitFactor k * ((48:ℝ≥0∞)^k * core f L (fun _ => 1) +
        ∑' i, ENNReal.ofReal (extraCoefficient k i) * core f L (gateChance f i)) := by
    rw [lintegral_const_mul' _ _ hj,lintegral_add_left ha,
      lintegral_tsum (fun i => (hb i).aemeasurable)]
    congr 1
    refine congrArg₂ (· + ·) (lintegral_const_mul' _ _
      (ENNReal.pow_ne_top (by simp : (48:ℝ≥0∞) ≠ ⊤))) ?_
    exact tsum_congr fun _ => lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  rw [← he]
  refine lintegral_mono fun z => ?_
  by_cases hz : high f z
  · rw [ite_eq_left hz]
    refine (mul_le_mul_right (fresh_total hd hf hk z) _).trans_eq ?_
    simp only [A,B,selectedWeight,hz,ite_true,mul_one,mul_left_comm (L z) (splitFactor k),
      mul_add (L z),← ENNReal.tsum_mul_left]
    simp_rw [mul_comm (L z) ((48:ℝ≥0∞)^k),mul_left_comm (L z) (ENNReal.ofReal _)]
  rw [ite_eq_right hz]
  exact bot_le

theorem full_bound (rearrange : Ehrhard) (contract : Caffarelli) (ls : Gross)
    (hd : 0 < d) (hl : Lip 1 f) {k : ℕ} (hk : k = 1 ∨ k = 2) :
    let M := values (lip_one hl).continuous.measurable
    M.additional f (forwardLaw d) (M.L₈ (forwardLaw d)) k ≤
      splitFactor k * ((48:ℝ≥0∞)^k * ENNReal.ofReal 0.0455 + ENNReal.ofReal (reserve k)) := by
  have hf := (lip_one hl).continuous.measurable
  exact (additional_le hd hf (scoreMean_meas hd hf) hk).trans
    (mul_le_mul_right (add_le_add (mul_le_mul_right
      (score_ordinary rearrange contract ls hd hl) _)
      (reserve_sum k (score_gate rearrange contract ls hd hl))) _)

theorem full_mean (rearrange : Ehrhard) (contract : Caffarelli) (ls : Gross)
    (hd : 0 < d) (hl : Lip 1 f) :
    let M := values (lip_one hl).continuous.measurable
    M.additional f (forwardLaw d) (M.L₈ (forwardLaw d)) 1 ≤ ENNReal.ofReal 2.624 := by
  refine (full_bound rearrange contract ls hd hl (Or.inl rfl)).trans ?_
  rw [splitFactor,ite_eq_left rfl,one_mul,reserve,ite_eq_left rfl,pow_one,
    ← ENNReal.ofReal_ofNat (n := 48)]
  simp (disch := positivity) only [← ENNReal.ofReal_add,← ENNReal.ofReal_mul]
  exact ENNReal.ofReal_mono (by norm_num)

theorem full_second (rearrange : Ehrhard) (contract : Caffarelli) (ls : Gross)
    (hd : 0 < d) (hl : Lip 1 f) :
    let M := values (lip_one hl).continuous.measurable
    M.additional f (forwardLaw d) (M.L₈ (forwardLaw d)) 2 ≤ ENNReal.ofReal 12000 := by
  refine (full_bound rearrange contract ls hd hl (Or.inr rfl)).trans ?_
  have h : (2:ℕ) ≠ 1 := by decide
  simp only [splitFactor,reserve,ite_eq_right h,
    ← ENNReal.ofReal_ofNat (n := 48),← ENNReal.ofReal_ofNat (n := 2)]
  simp (disch := positivity) only [← ENNReal.ofReal_add,← ENNReal.ofReal_mul,
    ← ENNReal.ofReal_pow]
  exact ENNReal.ofReal_mono (by norm_num)

end GaussianTilts.Paper.Balanced.Wrapper
