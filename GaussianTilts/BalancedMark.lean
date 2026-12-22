module
public import GaussianTilts.BalancedDirect

@[expose] public section

/-! Decomposing the query moments on the marked and plain branches. A marked reverse trial pays even if the proposed record is discarded. -/

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal BigOperators
noncomputable section
namespace GaussianTilts.Paper.Balanced.Wrapper

open Arc

variable {d : ℕ} {f : E d → ℝ}

open Classical
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 600000

theorem measurable_bill {X : Type} [MeasurableSpace X] {a : X → ℕ} (ha : Measurable a)
    (k : ℕ) : Measurable (fun x => (a x : ℝ≥0∞)^k) :=
  (measurable_of_countable (fun n : ℕ => (n:ℝ≥0∞)^k)).comp ha

theorem direct_meas (hf : Measurable f) (i : ℕ) : Measurable (direct f i) :=
  ((screenFee_meas hf).const_add (size fast i)).add_const _

theorem split_priced (hf : Measurable f) (i : ℕ) (b : Bool) {k : ℕ}
    (hk : k = 1 ∨ k = 2) :
    priced f i b (fun x => (cost f i x:ℝ≥0∞)^k) ≤
      splitFactor k * (priced f i b (fun x => (direct f i x:ℝ≥0∞)^k) +
        priced f i b (fun x => (extraFee f x:ℝ≥0∞)^k)) := by
  have hm : Measurable (fun x => potential f i b x * (direct f i x:ℝ≥0∞)^k) :=
    (potential_meas hf i b).mul (measurable_bill (direct_meas hf i) k)
  have hj : splitFactor k ≠ ⊤ := by unfold splitFactor; split <;> simp
  rw [priced_integral,priced_integral,priced_integral,← lintegral_add_left hm,
    ← lintegral_const_mul' _ _ hj]
  refine lintegral_mono fun x => ?_
  rw [← mul_add,mul_left_comm (splitFactor k)]
  exact mul_le_mul_right (split_cost _ _ hk) _

theorem collected (hd : 0 < d) (hf : Measurable f) (i : ℕ) (b : Bool) (k : ℕ) :
    weighted (fun u => (pay f u:ℝ≥0∞)^k) i b =
      priced f i b (fun x => (cost f i x:ℝ≥0∞)^k) := by
  have he (p : Branch d i) : pay f (put i b p) = cost f i (promote f i b p) :=
    unfold_put _ _ i b p
  simp only [weighted,he,priced,weightedTest]
  exact congrArg (ENNReal.ofReal (amplitude i b) * ·)
    (promote_density hd hf i b (measurable_bill (cost_meas hf i) k))

theorem marked_total (hd : 0 < d) (hf : Measurable f) {k : ℕ} (hk : k = 1 ∨ k = 2) :
    (∫⁻ u, (pay f u:ℝ≥0∞)^k ∂reverseLaw d) ≤
      splitFactor k * (directSum f k +
        ∑' i, pairPrice f i (fun x => (extraFee f x:ℝ≥0∞)^k)) := by
  have he : (pay f (.inl ()):ℝ≥0∞)^k = 0 := by
    change ((0:ℕ):ℝ≥0∞)^k = 0
    rcases hk with rfl|rfl <;> simp
  rw [reverse_integral (measurable_bill (pay_meas hf) k),he,mul_zero,zero_add,directSum,
    ← tsum_add,← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun i => ?_
  rw [collected hd hf,collected hd hf]
  refine (add_le_add (split_priced hf i false hk) (split_priced hf i true hk)).trans_eq ?_
  rw [← mul_add]
  exact congrArg (splitFactor k * ·) (add_add_add_comm _ _ _ _)

def onHighMoment (f : E d → ℝ) (k : ℕ) :=
  ∫⁻ z, if high f z then ∫⁻ u, (fee f (z,u):ℝ≥0∞)^k ∂forwardLaw d else 0 ∂poolLaw d

theorem onHigh_formula (hd : 0 < d) (hf : Measurable f) (k : ℕ) :
    onHighMoment f k = ∫⁻ x, highTest f x * (fee f x:ℝ≥0∞)^k ∂sceneLaw d := by
  let := forward_probability hd
  have hm : Measurable (fun x => highTest f x * (fee f x:ℝ≥0∞)^k) :=
    (highTest_meas hf).mul (measurable_bill (fee_meas hf) k)
  rw [lintegral_prod _ hm.aemeasurable]
  refine lintegral_congr fun z => ?_
  by_cases h : high f z <;> simp only [highTest,h,ite_true,ite_false,
    one_mul,zero_mul,lintegral_zero]

theorem onHigh_bound (hd : 0 < d) (hf : Measurable f) (h : Checks f) {k : ℕ}
    (hk : k = 1 ∨ k = 2) :
    onHighMoment f k ≤ splitFactor k *
      (ENNReal.ofReal 0.000025 * (48:ℝ≥0∞)^k + ∫⁻ x, (extraFee f x:ℝ≥0∞)^k ∂sceneLaw d) := by
  have hj : splitFactor k ≠ ⊤ := by unfold splitFactor; split <;> simp
  refine le_trans ?_ (mul_le_mul_right (add_le_add
    (mul_le_mul_left h.ordinary _) le_rfl) _)
  have hm : Measurable (fun x => highTest f x * (48:ℝ≥0∞)^k) :=
    (highTest_meas hf).mul measurable_const
  rw [onHigh_formula hd hf,← lintegral_mul_const _ (highTest_meas hf),
    ← lintegral_add_left hm,← lintegral_const_mul' _ _ hj]
  refine lintegral_mono fun x => ?_
  rw [fee_split]
  refine (mul_le_mul_right (split_cost _ _ hk) _).trans ?_
  rw [mul_left_comm (highTest f x),mul_add (highTest f x),Nat.cast_ofNat]
  exact mul_le_mul_right (add_le_add le_rfl
    ((mul_le_mul_left (highTest_le f x) _).trans_eq (one_mul _))) _

theorem mark_bound (rearrange : Ehrhard) (contract : Caffarelli) (ls : Gross)
    (hd : 0 < d) (hl : Lip 1 f) (h : Checks f) {k : ℕ} (hk : k = 1 ∨ k = 2) :
    (values (lip_one hl).continuous.measurable).markCharge f (forwardLaw d) (reverseLaw d) k ≤
      splitFactor k * (ENNReal.ofReal (directBudget k) + ENNReal.ofReal 4.65 *
        (ENNReal.ofReal 0.000025 * (48:ℝ≥0∞)^k) + ENNReal.ofReal (reserve k)) := by
  have hf := (lip_one hl).continuous.measurable
  have hm := extra_account rearrange contract ls hd hl hk
  rw [account_decompose hf (measurable_bill (extraFee_meas hf) _)] at hm
  refine (add_le_add (marked_total hd hf hk)
    (mul_le_mul_right (onHigh_bound hd hf h hk) _)).trans ?_
  refine le_trans ?_ (mul_le_mul_right (add_le_add
    (add_le_add (direct_sum hd hf h hk) le_rfl) hm) _)
  apply le_of_eq
  ring

end GaussianTilts.Paper.Balanced.Wrapper
