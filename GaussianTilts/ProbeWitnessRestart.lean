module

public import GaussianTilts.ProbeWitnessLaw

@[expose] public section

/-! Conditioning on the first nonempty trial. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal GaussianTilts.Program
noncomputable section
namespace GaussianTilts.Paper.Balanced.Wrapper.First

open Arc Allocation.Restart

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 700000

variable {p : Plan} {d : ℕ}

theorem zero_off_live (i : ℕ) (φ : Panel d i → ℝ≥0∞) (t : Trial p d) (ht : t ∉ live p d) :
    observeLevel i φ t.1 = 0 := by
  rcases t with ⟨v|(_|v),u⟩
  · exact (ht rfl).elim
  · unfold observeLevel
    exact ite_eq_right (by change (none : Option ℕ) ≠ some i; simp)
  · exact (ht rfl).elim

variable [IsProbabilityMeasure (forwardLaw d)]

abbrev attempt (hp : p.Valid) (d : ℕ) [IsProbabilityMeasure (forwardLaw d)] :=
  Try.law d hp (forwardLaw d) (reverseLaw d)

def price (p : Plan) (i : ℕ) := (ENNReal.ofReal (Start.mass p))⁻¹ *
    (ENNReal.ofReal p.total * branchMass i)

theorem price_pos (hp : p.Valid) (i : ℕ) : 0 < price p i := by
  exact ENNReal.mul_pos (ENNReal.inv_pos.mpr ENNReal.ofReal_ne_top).ne'
    (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hp.total_pos).ne'
      ((ENNReal.ofReal_pos.mpr (amplitude_pos i false)).trans_le
        (le_add_right le_rfl)).ne').ne'

theorem attempt_integral (hp : p.Valid) (hd : 0 < d) (i : ℕ)
    {φ : Panel d i → ℝ≥0∞} (hφ : Measurable φ) :
    (∫⁻ t in live p d, observeLevel i φ t.1 ∂attempt hp d) =
      price p i * ∫⁻ w, φ w ∂panelLaw d i := by
  rw [← lintegral_indicator (live_m p d)]
  have e : (live p d).indicator (fun t => observeLevel i φ t.1) =
      (fun t : Trial p d => observeLevel i φ t.1) := by
    funext t
    by_cases ht : t ∈ live p d
    · exact indicator_of_mem ht _
    · exact (indicator_of_notMem ht _).trans (zero_off_live i φ t ht).symm
  rw [e,attempt,Try.law,lintegral_smul_measure,smul_eq_mul,Try.raw,
    measurePreserving_fst.lintegral_comp (observe_m i hφ),entry_integral hd p i hφ]
  simp only [price,mul_assoc]

theorem live_ne (hp : p.Valid) (hd : 0 < d) : attempt hp d (live p d) ≠ 0 := by
  let := centre_probability hd 0
  have h := attempt_integral hp hd 0 (φ := fun _ => 1) measurable_const
  intro he
  rw [Measure.restrict_eq_zero.mpr he,lintegral_zero_measure,lintegral_const,
    one_mul,measure_univ,mul_one] at h
  exact (price_pos hp 0).ne h

variable [IsProbabilityMeasure (reverseLaw d)]

theorem first_integral (hp : p.Valid) (hd : 0 < d) (i : ℕ)
    {φ : Panel d i → ℝ≥0∞} (hφ : Measurable φ) :
    (∫⁻ t, observeLevel i φ (first t) ∂stream (attempt hp d)) =
      ((attempt hp d (live p d))⁻¹ * price p i) * ∫⁻ w, φ w ∂panelLaw d i := by
  rw [← lintegral_map (observe_m i hφ) (first_m p d)]
  unfold first
  rw [report_law _ (live_m p d) (live_ne hp hd) measurable_fst,
    lintegral_smul_measure,smul_eq_mul,lintegral_map (observe_m i hφ) measurable_fst,
    attempt_integral hp hd i hφ,mul_assoc]

end GaussianTilts.Paper.Balanced.Wrapper.First
