module

public import GaussianTilts.BalancedExcess

@[expose] public section

/-! Quantiles of Lipschitz functions, including those with atoms.
Enlargement follows from rearranging the distance to a sublevel set. -/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped NNReal
noncomputable section
namespace GaussianTilts.Paper.Balanced

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [BorelSpace X]

structure Quantile (F : X → ℝ) (K : ℝ≥0) where
  q : ℝ → ℝ
  mono : Monotone q
  lip : LipschitzWith K q
  law : seedLaw.map q = (stdGaussian X).map F
  regular : LipschitzWith K F

variable {F : X → ℝ} {K : ℝ≥0} {t s a : ℝ}

theorem quantile_exists (rearrange : Ehrhard) (hF : LipschitzWith K F) :
    Nonempty (Quantile F K) := by
  obtain ⟨q,h,h',hlaw,_⟩ := rearrange _ _ _ hF
  exact ⟨⟨q,h,h',hlaw,hF⟩⟩

namespace Quantile

variable (Q : Quantile F K)

theorem sublevel_eq (a : ℝ) :
    seedLaw.real {z | Q.q z ≤ a} = (stdGaussian X).real {x | F x ≤ a} := by
  have h := congrArg (fun μ : Measure ℝ => μ (Iic a)) Q.law
  rw [Measure.map_apply Q.lip.continuous.measurable measurableSet_Iic,
    Measure.map_apply Q.regular.continuous.measurable measurableSet_Iic] at h
  exact congrArg ENNReal.toReal h

theorem sublevel_iff :
    Phi t ≤ (stdGaussian X).real {x | F x ≤ a} ↔ Q.q t ≤ a := by
  rw [← Q.sublevel_eq]
  refine ⟨fun ht => ?_, fun h => measureReal_mono (fun u hu => (Q.mono hu).trans h)⟩
  by_contra! h
  have he : ∀ᶠ u in 𝓝[<] t, a < Q.q u ∧ u < t := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (Q.lip.continuous.continuousAt.eventually (lt_mem_nhds h))] with u hu hk
    exact ⟨hk,hu⟩
  obtain ⟨u,hu,hut⟩ := he.exists
  have hb : seedLaw.real {z | Q.q z ≤ a} ≤ Phi u := by
    refine measureReal_mono ?_
    exact fun z hz => le_of_not_gt (fun hzu => (hu.trans_le (Q.mono hzu.le)).not_ge hz)
  exact (phi_strict hut).not_ge (ht.trans hb)

theorem sublevel (t : ℝ) : Phi t ≤ (stdGaussian X).real {x | F x ≤ Q.q t} :=
  Q.sublevel_iff.mpr le_rfl

theorem level_nonempty (t : ℝ) : {x | F x ≤ Q.q t}.Nonempty := by
  by_contra! h
  have hzero := Q.sublevel t
  rw [h,measureReal_empty] at hzero
  exact (Phi_pos _).not_ge hzero

theorem integral_eq {g : ℝ → ℝ} (hg : Measurable g) :
    (∫ z, g (Q.q z) ∂seedLaw) = ∫ x, g (F x) ∂stdGaussian X := by
  rw [← integral_map Q.lip.continuous.aemeasurable hg.aestronglyMeasurable,Q.law,
    integral_map Q.regular.continuous.aemeasurable hg.aestronglyMeasurable]

end Quantile

theorem enlargement (rearrange : Ehrhard) (S : Set X)
    (h : Phi t ≤ (stdGaussian X).real S) (ht : t ≤ s) :
    Phi s ≤ (stdGaussian X).real {x | Metric.infDist x S ≤ s-t} := by
  obtain ⟨Q⟩ := quantile_exists rearrange (Metric.lipschitz_infDist_pt S)
  have hq : Q.q t ≤ 0 := by
    refine Q.sublevel_iff.mp (h.trans (measureReal_mono (fun x hx => ?_)))
    exact (Metric.infDist_zero_of_mem hx).le
  have he := Q.lip.dist_le_mul s t
  rw [Real.dist_eq,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr ht),
    abs_of_nonneg (sub_nonneg.mpr (Q.mono ht)),NNReal.coe_one,one_mul] at he
  exact Q.sublevel_iff.mpr (by linarith)

end GaussianTilts.Paper.Balanced
