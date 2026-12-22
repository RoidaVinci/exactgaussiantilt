module

public import GaussianTilts.LocalCosts

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Local

/-! The conditional bound B+P*(x), with one P* for all outer moments. -/

open Allocation
variable {d : ℕ} {β T : Type*} [MeasurableSpace β] [MeasurableSpace T]
  {ν : Measure β} {μ : Measure T} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
  {l l₀ : Space d → β → ℝ} {δ ξ r q B : ℝ}

theorem curried_cost_measurable {U V : Type*} [MeasurableSpace U] [MeasurableSpace V]
    {ρ : Measure V} [SFinite ρ] {c : U → V → ℕ}
    (hc : Measurable (Function.uncurry c)) (hr : 0 < r) :
    Measurable (fun u => queryCost ρ (c u) r) :=
  by
    simp_rw [queryCost_moment _ _ hr, queryMoment]
    have hm : Measurable (fun x : U × V => (c x.1 x.2:ℝ≥0∞)^r) :=
      (measurable_of_countable (fun n : ℕ => (n:ℝ≥0∞)^r)).comp hc
    exact hm.lintegral_prod_right'.pow_const _

theorem curried_mixed_cost {U V : Type*} [MeasurableSpace U] [MeasurableSpace V]
    {P : Measure U} {ρ : Measure V} [IsProbabilityMeasure P] [IsProbabilityMeasure ρ]
    {c : U → V → ℕ} (hc : Measurable (Function.uncurry c)) (hr : 1 ≤ r) (hq : 1 ≤ q) :
    eLpNorm (fun u => queryCost ρ (c u) r) (ENNReal.ofReal q) P ≤
      (∫⁻ z, (c z.1 z.2 : ℝ≥0∞)^(r*q) ∂P.prod ρ)^(1/(r*q)) := by
  exact (mixed_cost (μ := ρ) (P := P) hc hr hq).trans_eq
    (queryCost_moment _ _ (mul_pos (zero_lt_one.trans_le hr) (zero_lt_one.trans_le hq)))

namespace Source
variable (D : Source d β T)

def extra (μ : Measure T) (l : Space d → β → ℝ) (δ r : ℝ) (w : Space d) :=
  queryCost (forwardLaw d μ) (D.forwardOtherWork l δ w) r

theorem extra_measurable (hl : Measurable (Function.uncurry l)) (δ : ℝ) (hr : 0 < r) :
    Measurable (D.extra μ l δ r) :=
  curried_cost_measurable (ρ := forwardLaw d μ) (D.forwardOtherWork_measurable hl δ) hr

theorem forward_latent_cost (hr : 0 < r)
    (hC : ∀ u, queryCost μ (D.work u) r ≤ ENNReal.ofReal B) (w : Space d) :
    queryCost (forwardLaw d μ) (D.forwardLatentWork w) r ≤ ENNReal.ofReal B := by
  have hm : Measurable (D.forwardLatentWork w) :=
    D.forwardLatentWork_measurable.comp (f := fun t => (w,t))
      (measurable_const.prodMk measurable_id)
  refine product_cost hm hr fun y => ?_
  have hj : Measurable (fun x : InteriorTape d T => D.forwardLatentWork w (y,x)) :=
    hm.comp (f := fun x => (y,x)) (measurable_const.prodMk measurable_id)
  refine product_cost hj hr (fun j => ?_)
  let u := initialCenter (w,y) (lastLevel d) j
  let rest := (testsLaw d).prod (sheetsLaw d)
  have hp : MeasurePreserving Prod.fst (μ.prod rest) μ := measurePreserving_fst
  have hu : Measurable (D.work u) := D.work_measurable measurable_const measurable_id
  refine le_trans (queryCost_mono _ ?_ r) ((queryCost_comp hp hu r).trans_le (hC u))
  intro t
  simp only [forwardLatentWork, pointWork, Function.comp_apply]
  split
  · exact le_rfl
  · exact Nat.zero_le _

theorem forward_cost_point (hl : Measurable (Function.uncurry l)) (δ : ℝ) (hr : 1 ≤ r)
    (hC : ∀ u, queryCost μ (D.work u) r ≤ ENNReal.ofReal B) (w : Space d) :
    queryCost (forwardLaw d μ) (D.forwardWork l δ w) r ≤
      ENNReal.ofReal B + D.extra μ l δ r w := by
  have h₁ : Measurable (D.forwardLatentWork w) :=
    D.forwardLatentWork_measurable.comp (f := fun t => (w,t))
      (measurable_const.prodMk measurable_id)
  have h₂ : Measurable (D.forwardOtherWork l δ w) :=
    (D.forwardOtherWork_measurable hl δ).comp (f := fun t => (w,t))
      (measurable_const.prodMk measurable_id)
  exact (queryCost_add _ h₁ h₂ hr).trans (add_le_add
    (D.forward_latent_cost (zero_lt_one.trans_le hr) hC w) le_rfl)

variable {D}

theorem extra_bound (hd : 0 < d) (H : Regular ν l l₀ δ ξ) (hξ : ξ ≤ tol d δ)
    (hD : D.Exact ν μ l) (hr : 1 ≤ r) (hq : 1 ≤ q) :
    eLpNorm (D.extra μ l δ r) (ENNReal.ofReal q) (gaussian d) ≤
      ENNReal.ofReal (forwardFactor r q) := by
  have hrq := mul_pos (zero_lt_one.trans_le hr) (zero_lt_one.trans_le hq)
  refine le_trans (curried_mixed_cost (ρ := forwardLaw d μ) (P := gaussian d) (D.forwardOtherWork_measurable H.measurable δ) hr hq) ?_
  refine le_trans (ENNReal.rpow_le_rpow (forward_other_moment hd H hξ hD hrq)
      (by positivity : 0 ≤ 1/(r*q))) ?_
  rw [ENNReal.ofReal_rpow_of_nonneg (workMoment_nonneg _) (by positivity)]
  exact le_rfl

theorem forward_cost (hd : 0 < d) (H : Regular ν l l₀ δ ξ) (hξ : ξ ≤ tol d δ)
    (hD : D.Exact ν μ l) (hr : 1 ≤ r) (hB : 0 ≤ B)
    (hC : ∀ u, queryCost μ (D.work u) r ≤ ENNReal.ofReal B) (hq : 1 ≤ q) :
    eLpNorm (fun w => queryCost (forwardLaw d μ) (D.forwardWork l δ w) r)
      (ENNReal.ofReal q) (gaussian d) ≤ ENNReal.ofReal (B+forwardFactor r q) :=
  split_cost (P := gaussian d) (curried_cost_measurable (ρ := forwardLaw d μ)
    (D.forwardWork_measurable H.measurable δ) (zero_lt_one.trans_le hr))
    hB (forwardFactor_nonneg _ _) hq (D.forward_cost_point H.measurable δ hr hC)
    (extra_bound hd H hξ hD hr hq)

end Source
end GaussianTilts.Local
