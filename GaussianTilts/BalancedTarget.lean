module
public import GaussianTilts.BalancedAdditional
public import GaussianTilts.PoolResidual

@[expose] public section

/-! Prices of the residual on pool events, including the much rarer fresh-tape gates. -/

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal BigOperators
noncomputable section
namespace GaussianTilts.Paper.Balanced.Wrapper

open Arc

variable {d : ℕ} {f : E d → ℝ}

open Classical
set_option maxHeartbeats 450000

theorem residual_le_contrast (f : E d → ℝ) (z : Pool d) :
    residual f z ≤ exp (contrastPool f 0 16 z) :=
  max_le ((sub_le_self _ (exp_pos _).le).trans (exp_le_exp.mpr (H_contrast f z 0)))
    (exp_pos _).le

theorem target_ordinary (rearrange : Ehrhard) (hl : Lip 1 f) :
    core f (targetMass f) (fun _ => 1) ≤ ENNReal.ofReal 0.000079 := by
  refine le_trans ?_ (residual_mass rearrange hl)
  refine lintegral_mono (fun z => ?_)
  rw [mul_one]
  unfold selectedWeight
  split
  · exact le_rfl
  exact bot_le

theorem target_moment (hl : Lip 1 f) (k : ℕ) :
    (∫⁻ z, targetMass f z ^ k ∂poolLaw d) ≤ ENNReal.ofReal (exp (17/16*(k:ℝ)^2/2)) := by
  let G := contrastPool f 0 16
  let u := unpack (d := d)
  have hm : Measurable G := contrast_meas (lip_one hl).continuous.measurable _ _
  have hL : LipschitzWith (diameter 16) (fun x => G (u x)) := contrast_lip hl 0 (by decide) le_rfl
  have h₀ : (∫ x, G (u x) ∂stdGaussian (E (poolDim d))) = 0 :=
    (integral_mp (unpack_law (d := d)) hm).trans (contrast_mean hl _ (by decide) le_rfl)
  let Z := fun z => ENNReal.ofReal (exp (k * G z))
  have hz : Measurable Z := (measurable_const.mul hm).exp.ennreal_ofReal
  have hh (z) : targetMass f z ^ k ≤ Z z := by
    rw [targetMass,← ENNReal.ofReal_pow (show 0 ≤ residual f z from le_max_right _ _)]
    unfold Z
    rw [exp_natCast_mul]
    exact ENNReal.ofReal_mono (pow_le_pow_left₀ (le_max_right _ _) (residual_le_contrast f z) _)
  refine (lintegral_mono hh).trans ?_
  rw [← (unpack_law (d := d)).lintegral_comp hz]
  have hi := lipschitz_exp_integrable hL k
  have he := lipschitz_exp_bound hL k
  have hd : (diameter 16:ℝ)^2 = 17/16 := by
    rw [diameter_val,sq_sqrt (by positivity)]
    norm_num
  rw [h₀,hd,mul_zero,zero_add] at he
  exact (ofReal_integral_eq_lintegral_ofReal hi
    (Eventually.of_forall fun _ => (exp_pos _).le)).symm.trans_le (ENNReal.ofReal_mono he)

theorem linear_target (hd : 0 < d) (rearrange : Ehrhard) (hl : Lip 1 f) (i k : ℕ)
    {A B a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ x : ℝ, 0 ≤ x → x ≤ a+b*x^k)
    (hA : survival (quantile i) ≤ A) (hB : exp (17/16*(k:ℝ)^2/2) ≤ B) :
    core f (targetMass f) (gateChance f i) ≤
      ENNReal.ofReal a * ENNReal.ofReal A + ENNReal.ofReal b * ENNReal.ofReal B := by
  have hf := (lip_one hl).continuous.measurable
  have hu : (∫⁻ z, gateChance f i z ∂poolLaw d) ≤ ENNReal.ofReal A := by
    rw [chance_mean hd hf]
    exact (gateTest_tested rearrange hd hl i).cap.trans (ENNReal.ofReal_mono hA)
  have ht := (target_moment hl k).trans (ENNReal.ofReal_mono hB)
  have hm : Measurable (fun z => ENNReal.ofReal a * gateChance f i z) :=
    measurable_const.mul (gateChance_meas hd hf i)
  refine le_trans ?_ (add_le_add (mul_le_mul_right hu _) (mul_le_mul_right ht _))
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,← lintegral_add_left hm]
  refine lintegral_mono (fun z => ?_)
  have hn : 0 ≤ residual f z := le_max_right _ _
  have he := ENNReal.ofReal_mono (h (residual f z) hn)
  rw [ENNReal.ofReal_add ha (by positivity),ENNReal.ofReal_mul hb,ENNReal.ofReal_pow hn] at he
  unfold selectedWeight
  split
  · refine (mul_le_mul_left he _).trans ?_
    rw [add_mul]
    exact add_le_add le_rfl ((mul_le_mul_right (gateChance_unit hd f i z) _).trans_eq (mul_one _))
  rw [zero_mul]
  exact bot_le

def targetPrice : ℕ → ℝ
  | 0 => 0.000000045
  | j+1 => 0.00000000001 * 0.00000001^j

theorem targetPrice_pos (i : ℕ) : 0 < targetPrice i := by
  cases i <;> rw [targetPrice] <;> positivity

theorem target_gate (hd : 0 < d) (rearrange : Ehrhard) (hl : Lip 1 f) (i : ℕ) :
    core f (targetMass f) (gateChance f i) ≤ ENNReal.ofReal (targetPrice i) := by
  cases i with
  | zero =>
    have he : exp (17/16*((6:ℕ):ℝ)^2/2) ≤ 220000000 := by
      rw [show (17/16*((6:ℕ):ℝ)^2/2) = 9.5625 + 9.5625 by norm_num,exp_add,← sq]
      refine (pow_le_pow_left₀ (exp_pos _).le
        (show exp 9.5625 ≤ 14800 from ?_) 2).trans (by norm_num)
      apply exp_reduce (y := 1.82) <;> norm_num [polynomial,Finset.sum_range_succ,Nat.factorial]
    have hh (x : ℝ) (hx : 0 ≤ x) :
        x ≤ 5/6*1400 + 1/(6*1400^5)*x^6 := by
      have h := one_add_mul_le_pow (show -2 ≤ x/1400-1 by linarith) 6
      rw [show 1 + (x/1400-1) = x/1400 by ring] at h
      push_cast at h
      linarith
    refine (linear_target hd rearrange hl 0 6 (by positivity) (by positivity)
      hh first_reference he).trans ?_
    simp (disch := positivity) only [← ENNReal.ofReal_add,← ENNReal.ofReal_mul]
    exact ENNReal.ofReal_mono (by norm_num [targetPrice])
  | succ j =>
    have he : exp (17/16*((2:ℕ):ℝ)^2/2) ≤ 9 := by
      apply exp_reduce (y := 1.144) <;> norm_num [polynomial,Finset.sum_range_succ,Nat.factorial]
    let a := 500000000000 * (100000000:ℝ)^j
    let b := 0.0000000000005 * (0.00000001:ℝ)^j
    have ha : 0 < a := by unfold a; positivity
    have hb : 0 < b := by unfold b; positivity
    have h₁ : a*b = 1/4 := by
      unfold a b
      rw [mul_mul_mul_comm,← mul_pow]
      norm_num
    have hh (x : ℝ) (_hx : 0 ≤ x) : x ≤ a + b*x^2 := by
      apply le_of_mul_le_mul_left _ hb
      nlinarith [sq_nonneg (b*x-1/2)]
    refine (linear_target hd rearrange hl (j+1) 2 ha.le hb.le hh (later_reference j) he).trans ?_
    simp (disch := positivity) only [← ENNReal.ofReal_add,← ENNReal.ofReal_mul]
    apply ENNReal.ofReal_mono
    unfold a b
    rw [targetPrice,mul_mul_mul_comm,← mul_pow,
      show (100000000:ℝ)*0.0000000000000001 = 0.00000001 by norm_num]
    linarith [show 0 ≤ (0.00000001:ℝ)^j by positivity]

end GaussianTilts.Paper.Balanced.Wrapper
