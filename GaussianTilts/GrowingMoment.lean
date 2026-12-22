module

public import GaussianTilts.GrowingTail

@[expose] public section

open MeasureTheory Real Set
open scoped ENNReal
noncomputable section
namespace GaussianTilts.Paper

private theorem scale_ratio {L r k : ℝ} (hL : 4 ≤ L) (hk : 1 ≤ k)
    (hkr : k ≤ r) (hrk : r ≤ 2*k) (hu : r ≤ exp (L^2/2)) :
    growingScale L r ≤ 2*growingScale L k := by
  have hkp : 0 < k := by linarith
  have hr : 0 < r := by linarith
  have hLp : 0 < L := by linarith
  have h₁ := log_le_log hkp hkr
  have h₂ := log_le_log hr hrk
  rw [log_mul (by norm_num) hkp.ne'] at h₂
  have h₃ := log_le_log hr hu
  rw [log_exp] at h₃
  have hs : (log r)^2 - (log k)^2 ≤ log 2 * L^2 := by
    rw [sq_sub_sq, mul_comm (log r + log k)]
    exact mul_le_mul (by linarith) (by linarith) (by linarith [log_nonneg hk])
      (by positivity)
  have hsq : (log r)^2/(2*L^2) ≤ (log k)^2/(2*L^2) + log 2/2 := by
    field_simp
    nlinarith
  have he : √r * exp ((log r)^2/(2*L^2)) ≤ 2*(√k * exp ((log k)^2/(2*L^2))) := by
    rw [← exp_log (by positivity : 0 < √r),← exp_log (by positivity : 0 < √k),
      log_sqrt hr.le,log_sqrt hkp.le,← exp_add, ← exp_add]
    calc
      _ ≤ exp (log 2 + (log k / 2 + (log k)^2/(2*L^2))) := exp_le_exp.mpr (by linarith)
      _ = _ := by rw [exp_add,exp_log (by norm_num : (0:ℝ) < 2)]
  unfold growingScale
  linarith only [mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (1+L)*exp (L^2/8))]

private theorem work_from_tail {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {N : Ω → ℕ} {a r : ℝ} {k : ℕ}
    (ha : 0 < a) (hr : 1 ≤ r) (hk : (k:ℝ) ≤ r) (hN : Measurable N)
    (ht : exp (-(15*log 2)*k) < μ.real {t | a < (N t:ℝ)}) :
    ENNReal.ofReal (a * (1/(2:ℝ)^15)) ≤ work μ N r := by
  have hrp : 0 < r := by linarith
  let s := {t | a < (N t:ℝ)}
  have hcast : Measurable (fun t => (N t:ℝ)) :=
    (measurable_of_countable (fun n : ℕ => (n:ℝ))).comp hN
  have hs : MeasurableSet s := measurableSet_lt measurable_const hcast
  have he : (1/(2:ℝ)^15)^r ≤ μ.real s := by
    rw [Real.rpow_def_of_pos (by positivity),log_div one_ne_zero (by positivity),
      log_one,zero_sub,log_pow]
    push_cast
    exact le_trans (exp_le_exp.mpr (mul_le_mul_of_nonpos_left hk (by
      have := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)
      linarith))) ht.le
  have hμ : ENNReal.ofReal ((1/(2:ℝ)^15)^r) ≤ μ s := by
    simpa only [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ s)] using
      ENNReal.ofReal_le_ofReal he
  have hi : ENNReal.ofReal (a^r) * μ s ≤ ∫⁻ t, (N t:ℝ≥0∞)^r ∂μ := by
    rw [← lintegral_indicator_const hs]
    apply lintegral_mono
    intro t
    by_cases hx : t ∈ s
    · rw [indicator_of_mem hx,← ENNReal.ofReal_rpow_of_nonneg ha.le hrp.le]
      apply ENNReal.rpow_le_rpow _ hrp.le
      simpa using ENNReal.ofReal_le_ofReal (show a ≤ (N t:ℝ) from le_of_lt hx)
    · rw [indicator_of_notMem hx]
      exact bot_le
  apply (ENNReal.rpow_le_rpow_iff hrp).mp
  rw [work,← ENNReal.rpow_mul,one_div r,inv_mul_cancel₀ hrp.ne',ENNReal.rpow_one,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) hrp.le,
    Real.mul_rpow ha.le (by positivity),ENNReal.ofReal_mul (by positivity)]
  exact le_trans (mul_le_mul_of_nonneg_left hμ (by positivity)) hi

/-- The hard dimension for the tail at floor r also witnesses the
minimax lower bound at the real order r. -/
theorem growingMoment : GrowingMomentClaim := by
  intro L r hL hr hu
  let k := ⌊r⌋₊
  have hrp : 0 < r := by linarith
  have hk : 1 ≤ k := Nat.le_floor (by simpa using hr)
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hkr : (k:ℝ) ≤ r := Nat.floor_le hrp.le
  have hrk : r ≤ 2*(k:ℝ) := by linarith [show r < k+1 by exact Nat.lt_floor_add_one r]
  obtain ⟨d,hd,h⟩ := growingTail L k hL hk (hkr.trans hu)
  refine le_iSup_of_le d (le_iSup_of_le hd ?_)
  apply le_sInf
  rintro b ⟨A,hA⟩
  have hex : ∀ f, Lip L f → A.Solves f 1 ⊤ (Exact f) := by
    intro f hf
    obtain ⟨y,N,hy,hN,he,htv,_⟩ := hA f hf
    exact ⟨y,N,hy,hN,he,fun s hs => sub_eq_zero.mp (abs_nonpos_iff.mp (htv s hs)),le_top⟩
  obtain ⟨f,hf,ht⟩ := h A hex
  obtain ⟨y,N,hy,hN,he,_,hc⟩ := hA f hf
  have hp := growingScale_pos hL hk'
  refine le_trans ?_ ((work_from_tail (by positivity) hr hkr hN (ht y N hy hN he)).trans hc)
  apply ENNReal.ofReal_le_ofReal
  linarith only [scale_ratio hL hk' hkr hrk hu]

end GaussianTilts.Paper
