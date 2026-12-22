module

public import GaussianTilts.AllocRestart

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Allocation

/-- The L^r cost allows the value infinity. -/
def queryCost {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (c : Ω → ℕ) (r : ℝ) :=
  (∫⁻ x, (c x : ℝ≥0∞)^r ∂μ)^(1/r)

theorem queryCost_eq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {c : Ω → ℕ} {r : ℝ} (hc : Measurable c) (hr : 0 < r) :
    queryCost μ c r = eLpNorm (fun x => (c x : ℝ)) (ENNReal.ofReal r) μ := by
  have hm : Measurable (fun x => (c x : ℝ)) :=
    (measurable_of_countable (fun n : ℕ => (n:ℝ))).comp hc
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hr).ne'
    ENNReal.ofReal_ne_top hm.aestronglyMeasurable,ENNReal.toReal_ofReal hr.le]
  simp only [Real.eNorm_natCast,queryCost]

namespace Restart
variable {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {E : Set Ω} {c : Ω → ℕ} {r p : ℝ}

def paid (E : Set Ω) (c : Ω → ℕ) (i : ℕ) : (ℕ → Ω) → ℝ :=
  (reach E i).indicator (fun t => (c (t i) : ℝ))

theorem paid_measurable (hE : MeasurableSet E) (hc : Measurable c) (i : ℕ) :
    Measurable (paid E c i) :=
  (((measurable_of_countable (fun n : ℕ => (n:ℝ))).comp hc).comp
    (measurable_pi_apply i)).indicator (reach_measurable hE i)

theorem paid_norm (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hE : MeasurableSet E) (hc : Measurable c) (hr : 0 < r) (i : ℕ) :
    eLpNorm (paid E c i) (ENNReal.ofReal r) (stream μ) =
      ((μ Eᶜ)^(1/r))^i * queryCost μ c r := by
  have hm : Measurable (fun x => (c x : ℝ)) :=
    (measurable_of_countable (fun n : ℕ => (n:ℝ))).comp hc
  have hev : Measurable (fun t : ℕ → Ω => t i) := measurable_pi_apply _
  rw [paid, eLpNorm_indicator_eq_eLpNorm_restrict (reach_measurable hE i).nullMeasurableSet]
  change eLpNorm ((fun x => (c x:ℝ)) ∘ (fun t : ℕ → Ω => t i)) _ _ = _
  rw [← eLpNorm_map_measure hm.aestronglyMeasurable hev.aemeasurable,
    fresh_map μ hE i,eLpNorm_smul_measure_of_ne_top ENNReal.ofReal_ne_top _ _ hm.aestronglyMeasurable,
    smul_eq_mul, one_div, ENNReal.toReal_inv, ENNReal.toReal_ofReal hr.le,
    ← ENNReal.rpow_natCast_mul,mul_comm (i:ℝ),ENNReal.rpow_mul_natCast]
  simp [queryCost_eq μ hc hr,one_div]

omit [MeasurableSpace Ω] in
theorem paid_sum_stable {t : ℕ → Ω} (ht : t ∈ stops E) (c : Ω → ℕ)
    {n : ℕ} (hn : index E t + 1 ≤ n) :
    (∑ i ∈ Finset.range n, paid E c i) t = (count E c t : ℝ) := by
  rw [Finset.sum_apply, count, Nat.cast_sum]
  refine (Finset.sum_subset (Finset.range_mono hn) (f := fun i => paid E c i t) ?_).symm.trans ?_
  · intro i _ hi
    have hi' : index E t < i := by
      rw [Finset.mem_range] at hi
      omega
    exact Set.indicator_of_notMem
      (show t ∉ reach E i from fun h => h _ hi' (hit_index ht).2) _
  · refine Finset.sum_congr rfl ?_
    intro i hi
    have hle : i ≤ index E t := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    have hmem : t ∈ reach E i := fun l hl => (hit_index ht).1 l (hl.trans_le hle)
    exact Set.indicator_of_mem hmem (fun t : ℕ → Ω => (c (t i):ℝ))

theorem norm_geometric (hE : MeasurableSet E) (hc : Measurable c)
    (hp : μ E ≠ 0) (hr : 1 ≤ r) :
    queryCost (stream μ) (count E c) r ≤
      (1 - (μ Eᶜ)^(1/r))⁻¹ * queryCost μ c r := by
  let partialPaid := fun n : ℕ => ∑ i ∈ Finset.range n, paid E c i
  have hr' : 0 < r := by linarith
  have hbound (n : ℕ) :
      eLpNorm (partialPaid n) (ENNReal.ofReal r) (stream μ) ≤
        (1 - (μ Eᶜ)^(1/r))⁻¹ * queryCost μ c r := by
    refine (eLpNorm_sum_le (f := paid E c) (s := Finset.range n)
      ((ENNReal.ofReal_one.symm).trans_le (ENNReal.ofReal_mono hr))).trans ?_
    simp_rw [paid_norm μ hE hc hr']
    rw [← Finset.sum_mul, ← ENNReal.tsum_geometric]
    exact mul_le_mul_left (sum_le_tsum _) _
  rw [queryCost_eq _ (count_measurable hE hc) hr']
  refine Lp.eLpNorm_le_of_ae_tendsto (u := atTop)
    (Eventually.of_forall hbound) (fun n => ?_)
    ((measurable_of_countable (fun n : ℕ => (n:ℝ))).comp
      (count_measurable hE hc)).aestronglyMeasurable ?_
  · unfold partialPaid
    simp only [Finset.sum_fn]
    exact (Finset.measurable_sum (Finset.range n) fun i _ => paid_measurable hE hc i).aestronglyMeasurable
  · filter_upwards [stops_ae μ hE hp] with t ht
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (index E t + 1)] with n hn
    exact (paid_sum_stable ht c hn).symm

theorem geometric_le (hr : 1 ≤ r) (hp : 0 < p) (hp' : p ≤ 1) :
    (1 - ENNReal.ofReal (1-p)^(1/r))⁻¹ ≤ ENNReal.ofReal (r/p) := by
  have hr' : 0 < r := by linarith
  have h0 : 0 ≤ 1/r := by positivity
  have h1 : 1/r ≤ 1 := (div_le_one hr').mpr hr
  have h := rpow_one_add_le_one_add_mul_self (s := -p) (by linarith) h0 h1
  rw [← sub_eq_add_neg] at h
  have hle : p/r ≤ 1 - (1-p)^(1/r) := by
    rw [show p/r = 1/r * p by ring]
    linarith
  rw [ENNReal.ofReal_rpow_of_nonneg (sub_nonneg.mpr hp') h0,← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub 1 (Real.rpow_nonneg (sub_nonneg.mpr hp') _),
    ← ENNReal.ofReal_inv_of_pos ((div_pos hp hr').trans_le hle)]
  have hi := one_div_le_one_div_of_le (div_pos hp hr') hle
  rw [one_div (p/r),inv_div,one_div] at hi
  exact ENNReal.ofReal_mono hi

/-- Minkowski with fresh costs. No independence between a trial's success
and that same trial's cost is required. -/
theorem cost_bound (hE : MeasurableSet E) (hc : Measurable c)
    (hp : 0 < p) (he : μ E = ENNReal.ofReal p) (hr : 1 ≤ r) :
    queryCost (stream μ) (count E c) r ≤
      ENNReal.ofReal (r/p) * queryCost μ c r := by
  have hp' : p ≤ 1 := by
    have h := measureReal_le_one (μ := μ) (s := E)
    rwa [measureReal_def,he, ENNReal.toReal_ofReal hp.le] at h
  refine (norm_geometric hE hc (he.trans_ne (ENNReal.ofReal_ne_zero_iff.mpr hp)) hr).trans ?_
  rw [prob_compl_eq_one_sub hE, he, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 hp.le, ENNReal.ofReal_one]
  exact mul_le_mul_left (geometric_le hr hp hp') _

end Restart

end GaussianTilts.Allocation
