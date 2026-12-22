module

public import GaussianTilts.Precision

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section

namespace GaussianTilts.Grid

/-! Mixing over shifts preserves the same TV bound. This also works for
a public measurable rounding into an arbitrary measurable output space. -/

variable {U T Y : Type*} [MeasurableSpace U] [MeasurableSpace T] [MeasurableSpace Y]
  {μ : Measure U} {ν : Measure T} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {g : U × T → Y} {θ : Measure Y} {ε : ℝ}

theorem map_real {m : Measure T} {p : T → Y} (hp : Measurable p) {s : Set Y}
    (hs : MeasurableSet s) :
    (m.map p).real s = ∫ t, s.indicator (1 : Y → ℝ) (p t) ∂m := by
  rw [← integral_indicator_one hs]
  exact integral_map hp.aemeasurable
    ((measurable_const (a := (1:ℝ))).indicator hs).aestronglyMeasurable

theorem mixed_tv (hg : Measurable g)
    (htv : ∀ u, TVLe (ν.map (fun t => g (u,t))) θ ε) :
    TVLe ((μ.prod ν).map g) θ ε := by
  intro s hs
  let v : U × T → ℝ := fun t => s.indicator 1 (g t)
  have hv : Integrable v (μ.prod ν) := by
    have hm : Measurable (s.indicator (1 : Y → ℝ)) := measurable_const.indicator hs
    refine Integrable.of_bound (hm.comp hg).aestronglyMeasurable 1
      (Eventually.of_forall fun t => ?_)
    by_cases h : g t ∈ s <;> simp [v,h]
  have h₀ : ∀ u, |(∫ t, v (u,t) ∂ν) - θ.real s| ≤ ε := by
    intro u
    have hu := htv u s hs
    rw [map_real (p := fun t => g (u,t)) (hg.comp (measurable_const.prodMk measurable_id)) hs] at hu
    exact hu
  rw [map_real hg hs,integral_prod v hv]
  have h := norm_integral_le_of_norm_le_const (μ := μ)
    (f := fun u => (∫ t, v (u,t) ∂ν) - θ.real s)
    (Eventually.of_forall fun u => (Real.norm_eq_abs _).trans_le (h₀ u))
  rw [integral_sub hv.integral_prod_left (integrable_const _),integral_const,
    probReal_univ,one_smul,mul_one,Real.norm_eq_abs] at h
  exact h

end GaussianTilts.Grid
