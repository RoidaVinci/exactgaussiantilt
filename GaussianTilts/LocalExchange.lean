module

public import GaussianTilts.Radial

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Local

/-! Latent normalizers, the exchange coin, and integration of that coin.
β is arbitrary. Specializing β to a singleton covers the case without a latent draw. -/

variable {β : Type*} [MeasurableSpace β] {ν : Measure β} [IsProbabilityMeasure ν]
  {p q : β → ℝ} {b : ℝ}

def partition (ν : Measure β) (p : β → ℝ) := ∫ v, Real.exp (p v) ∂ν
def energy (ν : Measure β) (p : β → ℝ) := Real.log (partition ν p)
def normalized (ν : Measure β) (p : β → ℝ) (v : β) :=
  Real.exp (p v) / partition ν p

theorem partition_pos (hp : Integrable (fun v => Real.exp (p v)) ν) :
    0 < partition ν p := integral_exp_pos hp

theorem exp_energy (hp : Integrable (fun v => Real.exp (p v)) ν) :
    Real.exp (energy ν p) = partition ν p := Real.exp_log (partition_pos hp)

theorem normalized_pos (hp : Integrable (fun v => Real.exp (p v)) ν) (v : β) :
    0 < normalized ν p v := div_pos (Real.exp_pos _) (partition_pos hp)

theorem energy_sub_le (hp : Integrable (fun v => Real.exp (p v)) ν)
    (hq : Integrable (fun v => Real.exp (q v)) ν) (h : ∀ v, p v - q v ≤ b) :
    energy ν p - energy ν q ≤ b := by
  rw [sub_le_iff_le_add, ← Real.exp_le_exp, exp_energy hp, Real.exp_add, exp_energy hq]
  simpa only [partition, setIntegral_univ] using exp_integral_le hp hq h Set.univ

theorem energy_close (hp : Integrable (fun v => Real.exp (p v)) ν)
    (hq : Integrable (fun v => Real.exp (q v)) ν) (h : ∀ v, |p v - q v| ≤ b) :
    |energy ν p - energy ν q| ≤ b := by
  refine abs_le.mpr ⟨?_, energy_sub_le hp hq (fun v => (abs_le.mp (h v)).2)⟩
  have h' := energy_sub_le hq hp (b := b) (fun v => by linarith [(abs_le.mp (h v)).1])
  linarith

omit [IsProbabilityMeasure ν] in
theorem exp_integrable_of_close (hp : Integrable (fun v => Real.exp (p v)) ν)
    (hm : Measurable q) (h : ∀ v, q v - p v ≤ b) :
    Integrable (fun v => Real.exp (q v)) ν := by
  refine (hp.const_mul (Real.exp b)).mono' hm.exp.aestronglyMeasurable
    (Eventually.of_forall fun v => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add, Real.exp_le_exp]
  linarith [h v]

theorem normalized_le (hp : Integrable (fun v => Real.exp (p v)) ν)
    (hq : Integrable (fun v => Real.exp (q v)) ν) (h : ∀ v, |p v - q v| ≤ b)
    (v : β) : normalized ν p v ≤ Real.exp (2*b) * normalized ν q v := by
  have h' := energy_close hp hq h
  rw [normalized, normalized, ← exp_energy hp, ← exp_energy hq, ← Real.exp_sub,
    ← Real.exp_sub, ← Real.exp_add, Real.exp_le_exp]
  linarith [(abs_le.mp (h v)).2, (abs_le.mp h').1]

theorem normalized_integral (hp : Integrable (fun v => Real.exp (p v)) ν) :
    (∫ v, normalized ν p v ∂ν) = 1 := by
  unfold normalized
  rw [integral_div]
  exact div_self (partition_pos hp).ne'

theorem tilt_change (_hp : Integrable (fun v => Real.exp (p v)) ν)
    (hq : Integrable (fun v => Real.exp (q v)) ν) (f : β → ℝ≥0∞) :
    (∫⁻ v, ENNReal.ofReal (normalized ν p v / normalized ν q v) * f v ∂ν.tilted q) =
    ∫⁻ v, f v ∂ν.tilted p := by
  rw [lintegral_tilted, lintegral_tilted]
  apply lintegral_congr_ae
  refine Eventually.of_forall fun v => ?_
  change ENNReal.ofReal (normalized ν q v) *
    (ENNReal.ofReal (normalized ν p v / normalized ν q v) * f v) =
      ENNReal.ofReal (normalized ν p v) * f v
  rw [← mul_assoc, ← ENNReal.ofReal_mul (normalized_pos hq _).le,
    mul_div_cancel₀ _ (normalized_pos hq _).ne']

theorem tilt_compare (hp : Integrable (fun v => Real.exp (p v)) ν)
    (hq : Integrable (fun v => Real.exp (q v)) ν) (h : ∀ v, |p v - q v| ≤ b)
    (f : β → ℝ≥0∞) :
    (∫⁻ v, f v ∂ν.tilted p) ≤
      ENNReal.ofReal (Real.exp (2*b)) * ∫⁻ v, f v ∂ν.tilted q := by
  rw [lintegral_tilted, lintegral_tilted,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro v
  dsimp only
  rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  exact mul_le_mul_left (ENNReal.ofReal_mono (normalized_le hp hq h v)) _

theorem tilt_partition_diff (ν : Measure β) (p q : β → ℝ) :
    (∫ v, Real.exp (q v - p v) ∂ν.tilted p) = partition ν q / partition ν p := by
  rw [integral_exp_tilted, show (p + fun v => q v - p v) = q from by
    ext v
    simp]
  rfl

theorem log_tilt_partition_diff (hp : Integrable (fun v => Real.exp (p v)) ν)
    (hq : Integrable (fun v => Real.exp (q v)) ν) :
    Real.log (∫ v, Real.exp (q v - p v) ∂ν.tilted p) = energy ν q - energy ν p := by
  rw [tilt_partition_diff, Real.log_div (partition_pos hq).ne' (partition_pos hp).ne']
  rfl

/-- No normalizer is used by the exchange coin. -/
def exchangeCoin (p q : β → ℝ) (v w : β) : ℝ :=
  Real.exp (p v - q v + q w - p w - 2)

omit [MeasurableSpace β] in
theorem exchange_valid (h : ∀ v, |p v - q v| ≤ 1) (v w : β) :
    exchangeCoin p q v w ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr ?_⟩
  linarith [(abs_le.mp (h v)).2, (abs_le.mp (h w)).1]

omit [MeasurableSpace β] in
theorem exchange_no_latent (p : β → ℝ) (v w : β) :
    exchangeCoin p p v w = Real.exp (-2) := by simp [exchangeCoin]

omit [IsProbabilityMeasure ν] in
theorem exchange_integrable (hp : Integrable (fun v => Real.exp (p v)) ν)
    (hq : Integrable (fun v => Real.exp (q v)) ν) (v : β) :
    Integrable (exchangeCoin p q v) (ν.tilted p) := by
  rw [integrable_tilted_iff hp]
  have he : (fun w => Real.exp (p w) • exchangeCoin p q v w) =
      fun w => Real.exp (p v - q v - 2) * Real.exp (q w) := by
    ext w
    rw [exchangeCoin, smul_eq_mul, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  rw [he]
  exact hq.const_mul _

/-- The exchange identity from Appendix D.3, evaluated conditionally on the reconstructed data and v. -/
theorem exchange_mean (hp : Integrable (fun v => Real.exp (p v)) ν)
    (hq : Integrable (fun v => Real.exp (q v)) ν) (v : β) :
    (∫ w, exchangeCoin p q v w ∂ν.tilted p) =
      Real.exp (-2) * (normalized ν p v / normalized ν q v) := by
  have he : exchangeCoin p q v =
      fun w => (Real.exp (-2) * (Real.exp (p v) / Real.exp (q v))) *
        Real.exp (q w - p w) := by
    ext w
    rw [exchangeCoin, ← Real.exp_sub, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  rw [he, integral_const_mul, tilt_partition_diff, normalized, normalized]
  have hZ := partition_pos hp
  have hZ' := partition_pos hq
  field_simp

/-- Integrating out the exchange point changes the joint law for every nonnegative test.
The test may include any dependence on the retained variable v. -/
theorem exchange_joint (hp : Integrable (fun v => Real.exp (p v)) ν)
    (hq : Integrable (fun v => Real.exp (q v)) ν) (f : β → ℝ≥0∞) :
    (∫⁻ v, (∫⁻ w, ENNReal.ofReal (exchangeCoin p q v w) ∂ν.tilted p) * f v ∂ν.tilted q) =
      ENNReal.ofReal (Real.exp (-2)) * ∫⁻ v, f v ∂ν.tilted p := by
  rw [← tilt_change hp hq, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr_ae (Eventually.of_forall fun v => ?_)
  dsimp only
  rw [← ofReal_integral_eq_lintegral_ofReal (exchange_integrable hp hq v)
      (Eventually.of_forall (fun _ => (Real.exp_pos _).le)),
    exchange_mean hp hq, ENNReal.ofReal_mul (Real.exp_pos _).le, mul_assoc]

end GaussianTilts.Local
