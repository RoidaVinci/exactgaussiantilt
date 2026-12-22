module
public import GaussianTilts.BalancedGateTail

@[expose] public section

/-! An upper density for simultaneous forward and marked costs. Dropping the stopping indicators majorizes both laws. -/

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal BigOperators
noncomputable section
namespace GaussianTilts.Paper.Balanced.Wrapper

open Arc

variable {d : ℕ} {f : E d → ℝ}

set_option maxHeartbeats 700000

def potential (f : E d → ℝ) (i : ℕ) (b : Bool) (x : Scene d) :=
  ENNReal.ofReal (amplitude i b) * ENNReal.ofReal (weightAt f x i b)

def inflator (f : E d → ℝ) (x : Scene d) :=
  ENNReal.ofReal 4.65 + ∑' i, (potential f i false x + potential f i true x)

def priced (f : E d → ℝ) (i : ℕ) (b : Bool) (G : Scene d → ℝ≥0∞) :=
  ENNReal.ofReal (amplitude i b) * weightedTest f i b G

def pairPrice (f : E d → ℝ) (i : ℕ) (G : Scene d → ℝ≥0∞) :=
  priced f i false G + priced f i true G

def account (f : E d → ℝ) (G : Scene d → ℝ≥0∞) :=
  ∫⁻ x, inflator f x * G x ∂sceneLaw d

theorem potential_meas (hf : Measurable f) (i : ℕ) (b : Bool) :
    Measurable (potential f i b) :=
  measurable_const.mul (weightAt_meas hf i b).ennreal_ofReal

theorem inflator_meas (hf : Measurable f) : Measurable (inflator f) :=
  measurable_const.add (Measurable.tsum (fun i =>
    (potential_meas hf i false).add (potential_meas hf i true)))

theorem output_inflator (f : E d → ℝ) (x : Scene d) :
    ENNReal.ofReal (output f x) ≤ inflator f x := by
  have hb (i b) : ENNReal.ofReal (piece f x i b) ≤ potential f i b x := by
    unfold piece potential
    split
    · rw [ENNReal.ofReal_mul (amplitude_pos i b).le]
    simp
  have he : ENNReal.ofReal (output f x) =
      ENNReal.ofReal 4.65 + ENNReal.ofReal (output f x - 4.65) := by
    rw [← ENNReal.ofReal_add (by norm_num) (sub_nonneg.mpr (output_floor _ _)),add_sub_cancel]
  rw [he,total_pieces]
  exact add_le_add le_rfl (tsum_le_tsum fun i => add_le_add (hb i false) (hb i true))

variable {G J : Scene d → ℝ≥0∞}

theorem priced_integral (f : E d → ℝ) (i : ℕ) (b : Bool) (G : Scene d → ℝ≥0∞) :
    priced f i b G = ∫⁻ x, potential f i b x * G x ∂sceneLaw d := by
  unfold priced weightedTest potential
  simp_rw [mul_assoc]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

theorem account_decompose (hf : Measurable f) (hG : Measurable G) :
    account f G = ENNReal.ofReal 4.65 * (∫⁻ x, G x ∂sceneLaw d) +
      ∑' i, pairPrice f i G := by
  have h (i b) : Measurable (fun x => potential f i b x * G x) :=
    (potential_meas hf i b).mul hG
  have hj (i) : Measurable (fun x => potential f i false x * G x + potential f i true x * G x) :=
    (h i false).add (h i true)
  have hk : Measurable (fun x => ENNReal.ofReal 4.65 * G x) := measurable_const.mul hG
  simp only [account,inflator,add_mul,← ENNReal.tsum_mul_right]
  rw [lintegral_add_left hk,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_tsum (fun i => (hj i).aemeasurable)]
  simp only [pairPrice,priced_integral,lintegral_add_left (h _ false)]

theorem account_mono (f : E d → ℝ) (h : ∀ x, G x ≤ J x) : account f G ≤ account f J :=
  lintegral_mono (fun x => mul_le_mul_right (h x) _)

theorem account_add (hf : Measurable f) (hG : Measurable G) (J : Scene d → ℝ≥0∞) :
    account f (fun x => G x + J x) = account f G + account f J := by
  unfold account
  simp_rw [mul_add]
  exact lintegral_add_left ((inflator_meas hf).mul hG) _

theorem account_scale (f : E d → ℝ) (G : Scene d → ℝ≥0∞) {a : ℝ≥0∞} (ha : a ≠ ⊤) :
    account f (fun x => a * G x) = a * account f G := by
  unfold account
  simp_rw [mul_left_comm _ a]
  rw [lintegral_const_mul' _ _ ha]

theorem account_sum (hf : Measurable f) {F : ℕ → Scene d → ℝ≥0∞} (hF : ∀ i, Measurable (F i)) :
    account f (fun x => ∑' i, F i x) = ∑' i, account f (F i) := by
  unfold account
  simp_rw [← ENNReal.tsum_mul_left]
  exact lintegral_tsum fun i => ((inflator_meas hf).mul (hF i)).aemeasurable

theorem weighted_mono (f : E d → ℝ) (i : ℕ) (b : Bool)
    (h : ∀ x, G x ≤ J x) : weightedTest f i b G ≤ weightedTest f i b J :=
  lintegral_mono fun x => mul_le_mul_right (h x) _

theorem weighted_unit (hd : 0 < d) (hf : Measurable f) (i : ℕ) (b : Bool)
    (h : ∀ x, G x ≤ 1) : weightedTest f i b G ≤ 1 := by
  refine le_trans (weighted_mono f i b (J := fun _ => 1) h) ?_
  simp only [weightedTest,mul_one,weight_mass hd hf,le_refl]

theorem pairprice_le (f : E d → ℝ) (i : ℕ) {k : ℝ≥0∞}
    (h : ∀ b, weightedTest f i b G ≤ k) : pairPrice f i G ≤ branchMass i * k := by
  rw [branchMass,add_mul]
  exact add_le_add (mul_le_mul_right (h false) _) (mul_le_mul_right (h true) _)

theorem pairprice_unit (hd : 0 < d) (hf : Measurable f) (i : ℕ) (h : ∀ x, G x ≤ 1) :
    pairPrice f i G ≤ branchMass i := by
  simpa using pairprice_le f i (fun b => weighted_unit hd hf i b h)

end GaussianTilts.Paper.Balanced.Wrapper
