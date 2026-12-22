module

public import GaussianTilts.Additional
public import GaussianTilts.CappedProof

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Set Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Miss.Word

open Paper

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {N : Ω → ℕ} {D C r ε : ℝ} {B : ℕ}

def maxCalls (C ε r : ℝ) := ⌈C*(4/ε)^(1/r)⌉₊

theorem work_power (hr : 0 < r) (hC : 0 ≤ C) (hc : work μ N r ≤ ENNReal.ofReal C) :
    (∫⁻ t, (N t : ℝ≥0∞)^r ∂μ) ≤ ENNReal.ofReal (C^r) := by
  have h := ENNReal.rpow_le_rpow hc hr.le
  rw [work,← ENNReal.rpow_mul,one_div,inv_mul_cancel₀ hr.ne',ENNReal.rpow_one,
    ENNReal.ofReal_rpow_of_nonneg hC hr.le] at h
  exact h

theorem markov_work (hr : 0 < r) (hC : 0 < C) (he : 0 < ε)
    (hm : Measurable N) (hc : work μ N r ≤ ENNReal.ofReal C) :
    μ.real {t | maxCalls C ε r < N t} ≤ ε/4 := by
  let s := {t | maxCalls C ε r < N t}
  have hs : MeasurableSet s := measurableSet_lt measurable_const hm
  let a := C*(4/ε)^(1/r)
  have ha : 0 < a := by unfold a; positivity
  have h₁ : ENNReal.ofReal (a^r) * μ s ≤ ENNReal.ofReal (C^r) := by
    rw [← lintegral_indicator_const hs]
    refine le_trans (lintegral_mono ?_) (work_power hr hC.le hc)
    intro t
    by_cases ht : t ∈ s
    · have hle : a ≤ (N t:ℝ) :=
        (Nat.le_ceil a).trans (Nat.cast_le.mpr (Nat.le_of_lt ht))
      rw [indicator_of_mem ht,← ENNReal.ofReal_rpow_of_nonneg ha.le hr.le]
      exact ENNReal.rpow_le_rpow (by simpa using ENNReal.ofReal_le_ofReal hle) hr.le
    · rw [indicator_of_notMem ht]
      exact bot_le
  have h₂ := ENNReal.toReal_mono ENNReal.ofReal_ne_top h₁
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by positivity),show a = _ from rfl,
    Real.mul_rpow hC.le (by positivity),← Real.rpow_mul (by positivity),
    one_div,inv_mul_cancel₀ hr.ne',Real.rpow_one,mul_assoc] at h₂
  have h₃ := le_of_mul_le_mul_left (h₂.trans (le_of_eq (mul_one (C^r)).symm))
    (Real.rpow_pos_of_pos hC _)
  change (4/ε)*μ.real s ≤ 1 at h₃
  change μ.real s ≤ ε/4
  field_simp at h₃ ⊢
  linarith

theorem scale_one (B : ℕ) : 1 ≤ wordScale B :=
  one_le_mul_of_one_le_of_one_le (by simp) (Real.one_le_exp (by positivity))

theorem calls_bound (hr : 1 ≤ r) (hD : 0 < D) (he : 0 < ε) (hu : ε ≤ 1/2) (B : ℕ) :
    (maxCalls (D * wordScale B) ε r : ℝ) ≤
      (4*D+1) * wordScale B * (1/ε)^(1/r) := by
  have hs := scale_one B
  have hp : 0 < wordScale B := by linarith
  have h₁ : 4^((1/r):ℝ) ≤ (4:ℝ) := by
    have he' : 1/r ≤ 1 := (div_le_one (by linarith)).mpr hr
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 4) he'
  have h₂ : 1 ≤ (1/ε)^(1/r) :=
    Real.one_le_rpow ((one_le_div he).mpr (by linarith)) (by positivity)
  refine le_trans (Nat.ceil_lt_add_one (by positivity :
    0 ≤ D*wordScale B*(4/ε)^(1/r))).le ?_
  rw [show 4/ε = 4*(1/ε) by ring,Real.mul_rpow (by norm_num) (by positivity)]
  have h₃ := mul_le_mul_of_nonneg_left h₁
    (by positivity : 0 ≤ D * wordScale B * (1/ε)^(1/r))
  linarith [one_le_mul_of_one_le_of_one_le hs h₂]

end GaussianTilts.Miss.Word
