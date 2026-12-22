module

public import GaussianTilts.LocalReach
public import GaussianTilts.LocalInterface

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Local

/-! Every fixed positive moment of the forward work, excluding the single
latent draw, is bounded uniformly in dimension. -/

variable {d i : ℕ} {β : Type*} [MeasurableSpace β] {ν : Measure β} [IsProbabilityMeasure ν]
  {l l₀ : Space d → β → ℝ} {δ ξ q : ℝ}

def workMoment (q : ℝ) := (workCap 0:ℝ)^q + Real.exp 2 *
    ∑' i, (workCap i:ℝ)^q * Real.exp (-0.07*(amp i)^2)

def workEnvelope (q : ℝ) (i : ℕ) :=
  (if 0 = i then (workCap 0:ℝ)^q else 0) +
    Real.exp 2 * ((workCap i:ℝ)^q * Real.exp (-0.07*(amp i)^2))

theorem workMoment_nonneg (q : ℝ) : 0 ≤ workMoment q :=
  add_nonneg (by positivity) (mul_nonneg (Real.exp_pos _).le
    (tsum_nonneg fun _ => by positivity))

theorem workEnvelope_nonneg (q : ℝ) (i : ℕ) : 0 ≤ workEnvelope q i := by
  unfold workEnvelope
  split <;> positivity

theorem workEnvelope_sum (hq : 0 < q) (d : ℕ) :
    (∑ i ∈ Finset.range (lastLevel d+1), workEnvelope q i) ≤ workMoment q := by
  have ht := (work_exp_summable hq (by norm_num : (0:ℝ) < 0.07)).sum_le_tsum
    (Finset.range (lastLevel d+1)) (fun i _ => by positivity)
  simp only [workMoment, workEnvelope, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_ite_eq, Finset.mem_range, Nat.zero_lt_succ, ite_true]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left ht (Real.exp_pos _).le)

theorem levelForward_constant (ν : Measure β) (l : Space d → β → ℝ)
    (δ : ℝ) (i j : ℕ) (c : ℝ) :
    levelForward ν l δ i j (fun _ => ENNReal.ofReal c) =
      ENNReal.ofReal c * ∫⁻ p, ∫⁻ v, ENNReal.ofReal (stopMass l δ p i j v)
        ∂latent ν l p i j ∂innerPairs d := by
  rw [← levelForward_formula]
  simp only [stageAverage, stageWeight, freshAverage, lintegral_const, measure_univ,
    mul_one, mul_comm _ (ENNReal.ofReal c), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

namespace Regular
variable (H : Regular ν l l₀ δ ξ)
include H

theorem stopMass_initial (j : ℕ) :
    (∫⁻ p, ∫⁻ v, ENNReal.ofReal (stopMass l δ p 0 j v) ∂latent ν l p 0 j ∂innerPairs d) ≤ 1 := by
  refine le_trans (setLIntegral_le_lintegral _ _) (lintegral_uniform fun p => ?_)
  have := H.latent_probability p 0 j
  exact lintegral_uniform (fun v => ENNReal.ofReal_le_one.mpr (stopMass_le_one _ _ _ _ _ _))

theorem levelForward_work (hd : 0 < d) (hξ : ξ ≤ tol d δ) (hi : i ≤ lastLevel d) (j : ℕ)
    (q : ℝ) :
    levelForward ν l δ i j (fun _ => ENNReal.ofReal ((workCap i:ℝ)^q)) ≤
      ENNReal.ofReal (workEnvelope q i) := by
  rw [levelForward_constant]
  cases i with
  | zero =>
    refine le_trans (mul_le_of_le_one_right (bot_le) (H.stopMass_initial j)) (ENNReal.ofReal_mono ?_)
    rw [workEnvelope, ite_eq_left rfl]
    exact le_add_of_nonneg_right (by positivity)
  | succ i =>
    rw [workEnvelope, ite_eq_right (Nat.zero_ne_add_one _), zero_add, ENNReal.ofReal_mul (Real.exp_pos _).le,
      ENNReal.ofReal_mul (Real.rpow_nonneg (Nat.cast_nonneg _) _), mul_left_comm]
    refine mul_le_mul_right (le_trans ?_ (H.reach_unconditional hd hξ (by omega : i ≤ lastLevel d) j)) _
    exact lintegral_mono fun p => lintegral_mono fun v => ENNReal.ofReal_mono
      (stopMass_le_reach _ _ _ _ _ _)

end Regular

namespace Source
variable {T : Type*} [MeasurableSpace T] {μ : Measure T} [IsProbabilityMeasure μ]
  {D : Source d β T}

theorem interior_work_moment (hd : 0 < d) (H : Regular ν l l₀ δ ξ) (hξ : ξ ≤ tol d δ)
    (hD : D.Exact ν μ l) (hq : 0 < q) :
    (∫⁻ p, ∫⁻ x, (workCap (D.interiorLevel l δ p x) : ℝ≥0∞)^q
      ∂interiorLaw d μ ∂innerPairs d) ≤ ENNReal.ofReal (workMoment q) := by
  have he (n : ℕ) : (n:ℝ≥0∞)^q = ENNReal.ofReal ((n:ℝ)^q) := by
    rw [← ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg n) hq.le, ENNReal.ofReal_natCast]
  simp_rw [he]
  rw [inner_pairs_formula (f := fun i _ => ENNReal.ofReal ((workCap i:ℝ)^q)) hD
    H.measurable δ (fun _ => measurable_const)]
  refine le_trans ?_ (ENNReal.ofReal_mono (workEnvelope_sum hq d))
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => workEnvelope_nonneg _ _)]
  exact Finset.sum_le_sum (fun i hi => lintegral_uniform
    (fun j => H.levelForward_work hd hξ (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) j q))

end Source
end GaussianTilts.Local
