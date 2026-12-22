module

public import GaussianTilts.ChainPair

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts

open Allocation
namespace Chain
variable {A X Z F R : Type} [MeasurableSpace A] [MeasurableSpace X]
  [MeasurableSpace Z] [MeasurableSpace F] [MeasurableSpace R]
  {P : Measure Z} {μ : Measure F} {ν : Measure R} {r : ℝ}
variable {Y W G T : Type} [MeasurableSpace Y] [MeasurableSpace W] [MeasurableSpace G] [MeasurableSpace T]
  {Q : Measure W} {μG : Measure G} {νT : Measure T}

def shuffle (a : (Z × F) × (W × G)) : (Z × W) × (F × G) :=
  ((a.1.1,a.2.1), a.1.2,a.2.2)

theorem shuffle_meas : Measurable (shuffle (Z:=Z) (W:=W) (F:=F) (G:=G)) :=
  (measurable_fst.fst.prodMk measurable_snd.fst).prodMk
    (measurable_fst.snd.prodMk measurable_snd.snd)

theorem shuffle_law (P : Measure Z) (μ : Measure F) (Q : Measure W) (μG : Measure G)
    [SFinite P] [SFinite μ] [SFinite Q] [SFinite μG] :
    MeasurePreserving shuffle ((P.prod μ).prod (Q.prod μG))
      ((P.prod Q).prod (μ.prod μG)) := by
  have h₁ := measurePreserving_prodAssoc P μ (Q.prod μG)
  have h₂ := (measurePreserving_prodAssoc μ Q μG).symm
  have h₃ := (Measure.measurePreserving_swap (μ:=μ) (ν:=Q)).prod (MeasurePreserving.id μG)
  have h₄ := measurePreserving_prodAssoc Q μ μG
  have h₅ := (measurePreserving_prodAssoc P Q (μ.prod μG)).symm
  exact h₅.comp (((MeasurePreserving.id P).prod (h₄.comp (h₃.comp h₂))).comp h₁)

theorem shuffle_integral (P : Measure Z) (μ : Measure F) (Q : Measure W) (μG : Measure G)
    [SFinite P] [SFinite μ] [SFinite Q] [SFinite μG]
    {H : (Z × W) × (F × G) → ℝ≥0∞} (hH : Measurable H) :
    (∫⁻ t, ∫⁻ u, H (t,u) ∂μ.prod μG ∂P.prod Q) =
      ∫⁻ z, ∫⁻ a, ∫⁻ w, ∫⁻ b, H ((z,w),a,b) ∂μG ∂Q ∂μ ∂P := by
  rw [← lintegral_prod _ hH.aemeasurable,← (shuffle_law P μ Q μG).lintegral_comp hH]
  have hm : Measurable (fun p : (Z × F) × (W × G) => H (shuffle p)) := hH.comp shuffle_meas
  have hn : Measurable (fun p : Z × F => ∫⁻ q, H (shuffle (p,q)) ∂Q.prod μG) :=
    hm.lintegral_prod_right'
  rw [lintegral_prod _ hm.aemeasurable,lintegral_prod _ hn.aemeasurable]
  refine lintegral_congr fun z => lintegral_congr fun a => ?_
  have hi : Measurable (fun q : W × G => H (shuffle ((z,a),q))) :=
    hm.comp (measurable_const.prodMk measurable_id)
  exact lintegral_prod _ hi.aemeasurable

theorem conditional_cost [IsProbabilityMeasure P] [SFinite μ]
    {c : Z × F → ℕ} {D : ℝ≥0∞} (hc : Measurable c) (hr : 0 < r)
    (h : ∀ z, queryCost μ (fun u => c (z,u)) r ≤ D) :
    queryCost (P.prod μ) c r ≤ D := by
  rw [← ENNReal.rpow_le_rpow_iff hr, queryCost_pow _ _ hr, queryMoment]
  have hm : Measurable fun z => (c z:ℝ≥0∞)^r :=
    (measurable_of_countable (fun n : ℕ => (n:ℝ≥0∞)^r)).comp hc
  rw [lintegral_prod _ hm.aemeasurable]
  refine (lintegral_mono (g := fun _ => D^r) fun z => ?_).trans_eq (by simp)
  have hs := ENNReal.rpow_le_rpow (h z) hr.le
  rw [queryCost_pow _ _ hr] at hs
  exact hs

end Chain
end GaussianTilts
