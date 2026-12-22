module

public import GaussianTilts.LatencySlice

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Latency

open scoped Classical in
/-- Indicator on an arbitrary proposition for nonnegative integrals. -/
def flag (P : Prop) : ℝ≥0∞ := if P then 1 else 0

theorem flag_yes {P : Prop} (h : P) : flag P = 1 := by simp [flag,h]
theorem flag_no {P : Prop} (h : ¬ P) : flag P = 0 := by simp [flag,h]
theorem flag_and (P Q : Prop) : flag (P ∧ Q) = flag P * flag Q := by
  by_cases h : P <;> by_cases k : Q <;> simp [flag,h,k]
theorem flag_le (P : Prop) : flag P ≤ 1 := by unfold flag; split <;> simp

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {P : Ω → Prop}

theorem flag_m (h : MeasurableSet {x | P x}) : Measurable (fun x => flag (P x)) := by
  classical
  exact Measurable.ite h measurable_const measurable_const

theorem flag_integral (h : MeasurableSet {x | P x}) :
    (∫⁻ x, flag (P x) ∂μ) = μ {x | P x} := by
  rw [← lintegral_indicator_one h]
  refine lintegral_congr fun x => ?_
  by_cases hx : P x <;> simp [flag,indicator,hx]

theorem flag_bound [IsProbabilityMeasure μ] :
    (∫⁻ x, flag (P x) ∂μ) ≤ 1 := by
  simpa using lintegral_mono (μ:=μ) (g:=fun _ => (1:ℝ≥0∞))
    (fun x => flag_le (P x))

theorem flag_mul_integral {f : Ω → ℝ≥0∞} (Q : Prop) :
    (∫⁻ x, flag Q * f x ∂μ) = flag Q * ∫⁻ x, f x ∂μ := by
  by_cases h : Q <;> simp [flag,h]

theorem integral_sum {ι : Type*} [Fintype ι] {f : ι → Ω → ℝ≥0∞}
    (hf : ∀ i, Measurable (f i)) :
    (∫⁻ x, ∑ i, f i x ∂μ) = ∑ i, ∫⁻ x, f i x ∂μ :=
  lintegral_finsetSum _ (fun i _ => hf i)

end GaussianTilts.Latency
