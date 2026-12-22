module
public import GaussianTilts.BalancedScreenTotal
public import GaussianTilts.BalancedScreenSmall
public import GaussianTilts.BalancedScreenLarge
public import GaussianTilts.BalancedScreenHigh

@[expose] public section

/-! Expected screening cost under the first mark and the two weighted high-event estimates. -/

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal BigOperators
noncomputable section
namespace GaussianTilts.Paper.Balanced.Wrapper

open Arc

variable {d : ℕ} {f : E d → ℝ}

open Finset Classical
set_option maxHeartbeats 500000

def screenPart (f : E d → ℝ) (n : ℕ) (x : Scene d) := 1 + ∑ i ∈ range n, checkTest f i x

theorem screenPart_meas (hf : Measurable f) (n : ℕ) : Measurable (screenPart f n) :=
  (Finset.measurable_sum _ (fun i _ => checkTest_meas hf i)).const_add _

theorem screenPart_eq (f : E d → ℝ) (x : Scene d) :
    (screenFee f x:ℝ≥0∞) = screenPart f 16 x := by
  have hi (n) : ((if examine f x n then 1 else 0:ℕ):ℝ≥0∞) = checkTest f n x := by
    unfold checkTest
    split <;> simp
  rw [screenFee,Nat.cast_add,Nat.cast_one,Nat.cast_sum]
  simp only [hi,screenPart]

theorem screenPart_le (f : E d → ℝ) (m n : ℕ) (x : Scene d) :
    screenPart f (m+n) x ≤ screenPart f m x + n * checkTest f m x := by
  rw [screenPart,sum_range_add,← add_assoc]
  refine add_le_add le_rfl ?_
  have he : (∑ _i ∈ range n, checkTest f m x) = n * checkTest f m x := by
    rw [sum_const,card_range,nsmul_eq_mul]
  rw [← he]
  refine sum_le_sum fun i _ => ?_
  unfold checkTest
  split
  next h => rw [ite_eq_left (examine_decreasing f x (Nat.le_add_right _ _) h)]
  exact bot_le

theorem weighted_scale (f : E d → ℝ) (i : ℕ) (b : Bool)
    (G : Scene d → ℝ≥0∞) {a : ℝ≥0∞} (ha : a ≠ ⊤) :
    weightedTest f i b (fun x => a * G x) = a * weightedTest f i b G := by
  unfold weightedTest
  simp_rw [mul_left_comm _ a]
  rw [lintegral_const_mul' _ _ ha]

theorem screenPart_base (hd : 0 < d) (hf : Measurable f) :
    weightedTest f 0 false (screenPart f 2) ≤ ENNReal.ofReal 3 := by
  refine weighted_bound hd hf _ _ fun x => ?_
  have h (i) : checkTest f i x ≤ 1 := by unfold checkTest; split <;> simp
  rw [screenPart]
  refine (add_le_add le_rfl (sum_le_sum (s := range 2) (fun i _ => h i))).trans ?_
  norm_num

theorem screenPart_next (comp : Comparison) (hd : 0 < d) (hl : Lip 1 f) {m : ℕ} (n : ℕ)
    (hm : 0 < m) (hm' : m ≤ 16) {A B : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hA : weightedTest f 0 false (screenPart f m) ≤ ENNReal.ofReal A)
    (hB : angular false m ≤ B) :
    weightedTest f 0 false (screenPart f (m+n)) ≤ ENNReal.ofReal (A+n*B) := by
  have hf := (lip_one hl).continuous.measurable
  refine (weighted_mono f 0 false (J := fun x => screenPart f m x + n * checkTest f m x)
    (screenPart_le f m n)).trans ?_
  rw [weighted_add hf _ _ (screenPart_meas hf m),weighted_scale _ _ _ _ (ENNReal.natCast_ne_top _),
    ENNReal.ofReal_add ha (by positivity),ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ n),
    ENNReal.ofReal_natCast]
  exact add_le_add hA (mul_le_mul_right
    ((weighted_check comp hd hl false hm hm').trans (ENNReal.ofReal_mono hB)) _)

theorem screening_bound (comp : Comparison) (hd : 0 < d) (hl : Lip 1 f) :
    weightedTest f 0 false (fun x => (screenFee f x:ℝ≥0∞)) ≤ ENNReal.ofReal 6.55 := by
  have h₂ := screenPart_base hd (lip_one hl).continuous.measurable
  have h₄ := screenPart_next comp hd hl (m := 2) 2 (by decide) (by decide)
    (A := 3) (B := 0.714) (by norm_num) (by norm_num) h₂ angular2
  have h₆ := screenPart_next comp hd hl (m := 4) 2 (by decide) (by decide)
    (B := 0.48) (by norm_num) (by norm_num) h₄ angular4
  have h₈ := screenPart_next comp hd hl (m := 6) 2 (by decide) (by decide)
    (B := 0.188) (by norm_num) (by norm_num) h₆ angular6
  have h₁₂ := screenPart_next comp hd hl (m := 8) 4 (by decide) (by decide)
    (B := 0.114) (by norm_num) (by norm_num) h₈ angular8
  have h₁₆ := screenPart_next comp hd hl (m := 12) 4 (by decide) (by decide)
    (B := 0.053) (by norm_num) (by norm_num) h₁₂ angular12
  simp_rw [screenPart_eq]
  exact h₁₆.trans (ENNReal.ofReal_mono (by norm_num))

theorem checks (rearrange : Ehrhard) (contract : Caffarelli) (ls : Gross)
    (hd : 0 < d) (hl : Lip 1 f) : Checks f := by
  have comp := theorem21 rearrange contract ls
  refine ⟨ordinary_high rearrange hd hl,?_,?_,screening_bound comp hd hl⟩
  · rw [← checkTest_last]
    exact (weighted_check comp hd hl false (by decide) le_rfl).trans (ENNReal.ofReal_mono angular16)
  · rw [← checkTest_last]
    exact (weighted_check comp hd hl true (by decide) le_rfl).trans (ENNReal.ofReal_mono
      (angularHeavy.trans (by norm_num)))

end GaussianTilts.Paper.Balanced.Wrapper
