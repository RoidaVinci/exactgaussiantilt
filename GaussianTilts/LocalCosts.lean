module

public import GaussianTilts.LocalForwardMoment

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Local

/-! Conditional costs on product tapes. The mixed norm estimate below is
applied to the nonlatent work only. The supplied latent sampler is never
required to have a higher moment than r. -/

open Allocation
variable {U V : Type*} [MeasurableSpace U] [MeasurableSpace V]
  {P : Measure U} {μ : Measure V} {r q : ℝ}

theorem measurable_cost [SFinite μ] {c : U × V → ℕ} (hc : Measurable c) (hr : 0 < r) :
    Measurable (fun u => queryCost μ (fun v => c (u,v)) r) := by
  simp_rw [queryCost_moment _ _ hr, queryMoment]
  have hm : Measurable (fun x => (c x:ℝ≥0∞)^r) :=
    (measurable_of_countable (fun n : ℕ => (n:ℝ≥0∞)^r)).comp hc
  exact hm.lintegral_prod_right'.pow_const _

theorem product_cost [IsProbabilityMeasure P] [SFinite μ]
    {c : U × V → ℕ} (hc : Measurable c) (hr : 0 < r) {B : ℝ≥0∞}
    (h : ∀ u, queryCost μ (fun v => c (u,v)) r ≤ B) :
    queryCost (P.prod μ) c r ≤ B := by
  have hm : Measurable (fun x => (c x:ℝ≥0∞)^r) :=
    (measurable_of_countable (fun n : ℕ => (n:ℝ≥0∞)^r)).comp hc
  rw [← ENNReal.rpow_le_rpow_iff hr, queryCost_pow _ _ hr, queryMoment,
    lintegral_prod _ hm.aemeasurable]
  refine lintegral_uniform fun u => ?_
  have hs := ENNReal.rpow_le_rpow (h u) hr.le
  rw [queryCost_pow _ _ hr] at hs
  exact hs

theorem tower_cost [SFinite μ] {c : U × V → ℕ} (hc : Measurable c) (hr : 0 < r) :
    eLpNorm (fun u => queryCost μ (fun v => c (u,v)) r) (ENNReal.ofReal r) P =
      queryCost (P.prod μ) c r := by
  have hm : Measurable (fun x => (c x:ℝ≥0∞)^r) :=
    (measurable_of_countable (fun n : ℕ => (n:ℝ≥0∞)^r)).comp hc
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hr).ne'
    ENNReal.ofReal_ne_top (measurable_cost (μ := μ) hc hr).aestronglyMeasurable,
    ENNReal.toReal_ofReal hr.le, queryCost_moment (P.prod μ) _ hr]
  simp only [eNorm_eq_self, queryCost_pow _ _ hr, queryMoment]
  rw [lintegral_prod _ hm.aemeasurable]

theorem mixed_cost [IsProbabilityMeasure P] [IsProbabilityMeasure μ]
    {c : U × V → ℕ} (hc : Measurable c) (hr : 1 ≤ r) (hq : 1 ≤ q) :
    eLpNorm (fun u => queryCost μ (fun v => c (u,v)) r) (ENNReal.ofReal q) P ≤
      queryCost (P.prod μ) c (r*q) := by
  have hr' : 0 < r := by linarith
  have hq' : 0 < q := by linarith
  refine (eLpNorm_le_eLpNorm_of_exponent_le
    (ENNReal.ofReal_mono (le_mul_of_one_le_left hq'.le hr))).trans ?_
  rw [← tower_cost hc (mul_pos hr' hq')]
  refine eLpNorm_mono_eNorm (measurable_cost (μ := μ) hc hr').aestronglyMeasurable fun u => ?_
  rw [eNorm_eq_self, eNorm_eq_self]
  have hm : Measurable (fun v => c (u,v)) :=
    hc.comp (measurable_const.prodMk measurable_id)
  rw [queryCost_eq μ hm hr', queryCost_eq μ hm (mul_pos hr' hq')]
  exact eLpNorm_le_eLpNorm_of_exponent_le
    (ENNReal.ofReal_mono (le_mul_of_one_le_right hr'.le hq))

theorem split_cost [IsProbabilityMeasure P]
    {a b : U → ℝ≥0∞} (hm : Measurable a) {B D : ℝ}
    (hB : 0 ≤ B) (hD : 0 ≤ D) (hq : 1 ≤ q) (ha : ∀ u, a u ≤ ENNReal.ofReal B + b u)
    (h : eLpNorm b (ENNReal.ofReal q) P ≤ ENNReal.ofReal D) :
    eLpNorm a (ENNReal.ofReal q) P ≤ ENNReal.ofReal (B+D) := by
  let k := fun _ : U => ENNReal.ofReal B
  have hq' : 1 ≤ ENNReal.ofReal q := ENNReal.ofReal_one.symm.trans_le (ENNReal.ofReal_mono hq)
  have hk : eLpNorm k (ENNReal.ofReal q) P = ENNReal.ofReal B := by
    rw [eLpNorm_const _ (by exact ne_of_gt (zero_lt_one.trans_le hq')) (NeZero.ne _)]
    simp
  have h₁ := eLpNorm_add_le (μ := P) (f := k) (g := b) hq'
  rw [ENNReal.ofReal_add hB hD, ← hk]
  refine le_trans (eLpNorm_mono_eNorm hm.aestronglyMeasurable ?_) (h₁.trans (add_le_add le_rfl h))
  intro u
  rw [eNorm_eq_self, eNorm_eq_self]
  exact ha u

end GaussianTilts.Local
