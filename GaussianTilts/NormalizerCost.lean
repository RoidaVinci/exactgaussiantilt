module

public import GaussianTilts.NormalizerFees

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Normalizer

/-! Uniform work estimates. Every pilot is charged on its actual seed,
regardless of whether its accuracy event holds. -/

open Allocation

variable {ι X : Type*} [Fintype ι] [MeasurableSpace X] {r : ℝ}

theorem cost_sum_pi (μ : Measure X) [IsProbabilityMeasure μ]
    (hr : 1 ≤ r) {c : ι → X → ℕ} (hc : ∀ i, Measurable (c i))
    {b : ι → ℝ} (hb : ∀ i, 0 ≤ b i)
    (h : ∀ i, queryCost μ (c i) r ≤ ENNReal.ofReal (b i)) :
    queryCost (Measure.pi (fun _ : ι => μ)) (fun t => ∑ i, c i (t i)) r ≤
      ENNReal.ofReal (∑ i, b i) := by
  let w := fun i : ι => fun t : ι → X => c i (t i)
  let ν := Measure.pi (fun _ : ι => μ)
  have hm (i : ι) : Measurable (w i) := (hc i).comp (measurable_pi_apply i)
  have hq : queryCost ν (fun t => ∑ i, c i (t i)) r ≤
      ∑ i, queryCost ν (w i) r := queryCost_sum ν hm hr
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => hb i)]
  exact hq.trans (Finset.sum_le_sum fun i _ =>
    (queryCost_comp (measurePreserving_eval (fun _ : ι => μ) i) (hc i) r).trans_le (h i))

variable {d : ℕ} {U : Sampler d} {f : Space d → ℝ} {B D ξ : ℝ}

namespace Assumptions

theorem charge_bound (h : Assumptions U B ξ r D f) (i : Cell B) (a : Arm) :
    queryCost seedLaw (charge U B f (index i) a) r ≤ ENNReal.ofReal (fee D B (index i)) := by
  rw [queryCost_eq _ (charge_measurable U B h.observed.1 (index i) a) (zero_lt_one.trans_le h.moment)]
  exact (h.pilot_spec _ _).2.2.trans (ENNReal.ofReal_mono (pilot_fee h.cost i a))

theorem entry_bound (h : Assumptions U B ξ r D f) (i : Cell B) :
    queryCost seedsLaw (entryWork U B f (index i)) r ≤ ENNReal.ofReal (4 * fee D B (index i)) := by
  rw [← four]
  exact cost_sum_pi seedLaw h.moment (charge_measurable U B h.observed.1 (index i))
    (fun _ => (fee_pos h.cost _ _).le) (h.charge_bound i)

theorem pair_bound (h : Assumptions U B ξ r D f) (i : Cell B) :
    queryCost pairLaw (pairWork U B f (index i)) r ≤ ENNReal.ofReal (8 * fee D B (index i)) := by
  have h1 : MeasurePreserving (fun t => t.1.1) pairLaw seedsLaw :=
    measurePreserving_fst.comp measurePreserving_fst
  have h2 : MeasurePreserving (fun t => t.1.2) pairLaw seedsLaw :=
    measurePreserving_snd.comp measurePreserving_fst
  have hm := entryWork_measurable U B h.observed.1 (index i)
  have hp := fee_pos h.cost B (index i)
  rw [show 8 * fee D B (index i) = 4 * fee D B (index i) + 4 * fee D B (index i) by ring,
    ENNReal.ofReal_add (by positivity) (by positivity)]
  exact (queryCost_add pairLaw (hm.comp h1.measurable) (hm.comp h2.measurable) h.moment).trans
    (add_le_add ((queryCost_comp h1 hm r).trans_le (h.entry_bound i))
      ((queryCost_comp h2 hm r).trans_le (h.entry_bound i)))

theorem fwd_bound (h : Assumptions U B ξ r D f) :
    queryCost (forwardLaw B) (fwdWork U B f) r ≤
      ENNReal.ofReal (costConstant D * scale B) := by
  refine le_trans ?_ (ENNReal.ofReal_mono (sum_fee h.cost B))
  exact cost_sum_pi seedsLaw h.moment
    (fun i : Cell B => entryWork_measurable U B h.observed.1 (index i))
    (fun i => mul_nonneg (by norm_num) (fee_pos h.cost _ _).le)
    (fun i => (h.entry_bound i).trans (ENNReal.ofReal_mono
      (mul_le_mul_of_nonneg_right (by norm_num) (fee_pos h.cost _ _).le)))

/-- The forward work has this Lʳ bound uniformly over the entire state
space, including arbitrary fixed values of the stored table. -/
theorem forward_cost (h : Assumptions U B ξ r D f) (ℓ : ℝ) (a : Table B) :
    queryCost (forwardLaw B) ((ops U B h.observed.1 ℓ).forwardWork a) r ≤
      ENNReal.ofReal (costConstant D * scale B) :=
  h.fwd_bound

theorem reverse_cost (h : Assumptions U B ξ r D f) (ℓ : ℝ) :
    queryCost (reverseLaw B) (ops U B h.observed.1 ℓ).reverseWork r ≤
      ENNReal.ofReal (costConstant D * scale B) := by
  refine le_trans ?_ (ENNReal.ofReal_mono (sum_fee h.cost B))
  exact cost_sum_pi pairLaw h.moment
    (fun i : Cell B => pairWork_measurable U B h.observed.1 (index i))
    (fun i => mul_nonneg (by norm_num) (fee_pos h.cost _ _).le) h.pair_bound

theorem replay_cost (h : Assumptions U B ξ r D f) (ℓ : ℝ) :
    (ops U B h.observed.1 ℓ).replayCost (reverseLaw B) (forwardLaw B) r ≤
      ENNReal.ofReal (costConstant D * scale B) := by
  have he : (ops U B h.observed.1 ℓ).replayWork =
      (fwdWork U B f) ∘ Prod.snd := by
    funext v
    exact (ops U B h.observed.1 ℓ).replayWork_ok (Set.mem_univ v.1) v.2
  rw [Operations.replayCost,he,queryCost_comp measurePreserving_snd
    (fwdWork_measurable U B h.observed.1)]
  exact h.fwd_bound

end Assumptions

end GaussianTilts.Normalizer
