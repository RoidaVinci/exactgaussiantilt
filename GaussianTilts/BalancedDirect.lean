module
public import GaussianTilts.BalancedReserve

@[expose] public section

/-! The cost charged to a marked branch before the remaining levels are examined. -/

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal BigOperators
noncomputable section
namespace GaussianTilts.Paper.Balanced.Wrapper

open Arc

variable {d : ℕ} {f : E d → ℝ}

open Classical
set_option maxHeartbeats 290000

def highTest (f : E d → ℝ) (x : Scene d) : ℝ≥0∞ := if high f x.1 then 1 else 0

theorem highTest_meas (hf : Measurable f) : Measurable (highTest f) :=
  Measurable.ite (measurable_fst (high_meas hf)) measurable_const measurable_const

theorem highTest_le (f : E d → ℝ) (x : Scene d) : highTest f x ≤ 1 := by
  unfold highTest
  split <;> simp

structure Checks (f : E d → ℝ) : Prop where
  ordinary : (∫⁻ x, highTest f x ∂sceneLaw d) ≤ ENNReal.ofReal 0.000025
  first : weightedTest f 0 false (highTest f) ≤ ENNReal.ofReal 0.034
  second : weightedTest f 0 true (highTest f) ≤ ENNReal.ofReal 0.68
  screen : weightedTest f 0 false (fun x => (screenFee f x:ℝ≥0∞)) ≤ ENNReal.ofReal 6.55

theorem high_account (hd : 0 < d) (hf : Measurable f) (h : Checks f) :
    account f (highTest f) ≤ ENNReal.ofReal 0.0455 := by
  rw [account_decompose hf (highTest_meas hf),enn_split]
  have hm := pairprice_later hd hf (highTest_le f) 0
  simp only [Nat.add_zero] at hm
  refine (add_le_add (mul_le_mul_right h.ordinary _)
    (add_le_add (add_le_add (mul_le_mul_right h.first _) (mul_le_mul_right h.second _))
      hm)).trans ?_
  simp only [amplitude]
  simp (disch := positivity) only [← ENNReal.ofReal_add,← ENNReal.ofReal_mul]
  exact ENNReal.ofReal_mono (by norm_num)

theorem weighted_add (hf : Measurable f) (i : ℕ) (b : Bool)
    {G : Scene d → ℝ≥0∞} (hG : Measurable G) (J : Scene d → ℝ≥0∞) :
    weightedTest f i b (fun x => G x + J x) = weightedTest f i b G + weightedTest f i b J := by
  unfold weightedTest
  simp_rw [mul_add]
  exact lintegral_add_left ((weightAt_meas hf i b).ennreal_ofReal.mul hG) _

theorem weighted_const (hd : 0 < d) (hf : Measurable f) (i : ℕ) (b : Bool) (c : ℝ≥0∞) :
    weightedTest f i b (fun _ => c) = c := by
  rw [weightedTest,lintegral_mul_const _ (weightAt_meas hf i b).ennreal_ofReal,
    weight_mass hd hf,one_mul]

theorem weighted_bound (hd : 0 < d) (hf : Measurable f) (i : ℕ) (b : Bool)
    {G : Scene d → ℝ≥0∞} {c : ℝ≥0∞} (h : ∀ x, G x ≤ c) : weightedTest f i b G ≤ c :=
  (weighted_mono f i b (J := fun _ => c) h).trans_eq (weighted_const hd hf _ _ _)

theorem direct_zero (f : E d → ℝ) (x : Scene d) : direct f 0 x = 48 + screenFee f x := by
  rw [direct,ite_eq_left rfl,Nat.add_zero,show size fast 0 = 48 by decide]

theorem direct_first (hd : 0 < d) (hf : Measurable f) (h : Checks f) :
    weightedTest f 0 false (fun x => (direct f 0 x:ℝ≥0∞)) ≤ ENNReal.ofReal 54.55 := by
  have he (x) : (direct f 0 x:ℝ≥0∞) = ENNReal.ofReal 48 + (screenFee f x:ℝ≥0∞) := by
    rw [direct_zero,Nat.cast_add,Nat.cast_ofNat,ENNReal.ofReal_ofNat]
  simp_rw [he]
  rw [weighted_add hf _ _ (G := fun _ => ENNReal.ofReal 48) measurable_const,
    weighted_const hd hf]
  refine (add_le_add le_rfl h.screen).trans ?_
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  exact ENNReal.ofReal_mono (by norm_num)

theorem direct_head (hd : 0 < d) (hf : Measurable f) (k : ℕ) (b : Bool) :
    weightedTest f 0 b (fun x => (direct f 0 x:ℝ≥0∞)^k) ≤ ENNReal.ofReal (65^k) := by
  refine weighted_bound hd hf _ _ fun x => ?_
  rw [ENNReal.ofReal_pow (by norm_num)]
  apply pow_le_pow_left
  have hh : direct f 0 x ≤ 65 := by
    have h := screenFee_hi f x
    rw [direct_zero]
    exact Nat.add_le_add_left h 48
  rw [ENNReal.ofReal_ofNat]
  exact Nat.cast_le.mpr hh

theorem direct_tail (hd : 0 < d) (hf : Measurable f) (k j : ℕ) (b : Bool) :
    weightedTest f (j+1) b (fun x => (direct f (j+1) x:ℝ≥0∞)^k) ≤
      ENNReal.ofReal ((245*4^j)^k) := by
  refine weighted_bound hd hf _ _ fun x => ?_
  rw [ENNReal.ofReal_pow (by positivity)]
  apply pow_le_pow_left
  have hh : (direct f (j+1) x:ℝ) ≤ 245*4^j := by
    have h : (screenFee f x:ℝ) ≤ 17 := by exact_mod_cast screenFee_hi f x
    simp only [direct,ite_eq_right (Nat.succ_ne_zero j),Nat.cast_add,Nat.cast_ofNat]
    linarith [size_bound j,one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := j),
      one_le_pow₀ (by norm_num : (1:ℝ) ≤ 4) (n := j)]
  simpa using ENNReal.ofReal_mono hh

def directSum (f : E d → ℝ) (k : ℕ) :=
  ∑' i, pairPrice f i (fun x => (direct f i x:ℝ≥0∞)^k)

theorem direct_series (hd : 0 < d) (hf : Measurable f) (k : ℕ)
    {B : ℝ} (hr : 0.00155*4^k < (1:ℝ)) (hb : 0.005*245^k/(1-0.00155*4^k) ≤ B) :
    (∑' j, pairPrice f (j+1) (fun x => (direct f (j+1) x:ℝ≥0∞)^k)) ≤ ENNReal.ofReal B := by
  refine geom_enn (A := 0.005*245^k) (by positivity) (by positivity) hr (fun j => ?_) hb
  refine (pairprice_le f (j+1) (direct_tail hd hf k j)).trans ?_
  simp only [branchMass,amplitude]
  refine (mul_le_mul_left (add_le_add (ENNReal.ofReal_mono (mass_bound j))
    (ENNReal.ofReal_mono (mass_bound j))) _).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_mono
  rw [mul_pow,mul_pow,← pow_mul,← pow_mul,Nat.mul_comm j k]
  exact le_of_eq (by ring)

def directBudget (k : ℕ) : ℝ := if k = 1 then 50.14 else 5000

theorem direct_sum (hd : 0 < d) (hf : Measurable f) (h : Checks f) {k : ℕ}
    (hk : k = 1 ∨ k = 2) : directSum f k ≤ ENNReal.ofReal (directBudget k) := by
  rw [directSum,enn_split]
  rcases hk with rfl|rfl
  · have h₀ : weightedTest f 0 false (fun x => (direct f 0 x:ℝ≥0∞)^1) ≤
        ENNReal.ofReal 54.55 := by simp only [pow_one]; exact direct_first hd hf h
    refine (add_le_add (add_le_add (mul_le_mul_right h₀ _)
      (mul_le_mul_right (direct_head hd hf 1 true) _))
      (direct_series hd hf 1 (B := 1.24) (by norm_num) (by norm_num))).trans ?_
    simp only [amplitude]
    simp (disch := positivity) only [← ENNReal.ofReal_add,← ENNReal.ofReal_mul]
    exact ENNReal.ofReal_mono (by norm_num [directBudget])
  · refine (add_le_add (pairprice_le f 0 (direct_head hd hf 2))
      (direct_series hd hf 2 (B := 310) (by norm_num) (by norm_num))).trans ?_
    simp only [branchMass,amplitude]
    simp (disch := positivity) only [← ENNReal.ofReal_add,← ENNReal.ofReal_mul]
    exact ENNReal.ofReal_mono (by norm_num [directBudget])

end GaussianTilts.Paper.Balanced.Wrapper
