module

public import GaussianTilts.ChainProgram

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

variable [Inhabited Z] [Nonempty A] {M : Model X Z F R} {N : Model Y W G T}
    {D : Code A X Z F R} {E : Code A Y W G T} {f : A → ℝ} {b : X × Z → Y}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure μG]
    [IsProbabilityMeasure ν] [IsProbabilityMeasure νT]

def Execution.seq (U : Execution D f M μ ν) (V : Execution E f N μG νT)
    (hb : Measurable b) :
    Execution (D.seq E b hb) f (M.seq N b hb) (μ.prod μG) (ν.prod νT) where
  fr := (f₁ ⁻¹' U.fr) ∩ (f₂ b ⁻¹' V.fr)
  rr := (r₁ ⁻¹' U.rr) ∩ ((fun a => r₂ b (a,M.result (r₁ a))) ⁻¹' V.rr)
  mfr := (U.mfr.preimage f₁_m).inter (V.mfr.preimage (f₂_m hb))
  mrr := (U.mrr.preimage r₁_m).inter (V.mrr.preimage
    ((r₂_m hb).comp (measurable_id.prodMk (M.mr.comp r₁_m))))
  aeF x z := by
    have h₁ := (measurePreserving_fst (ν := μG)).quasiMeasurePreserving.ae (U.aeF x z.1)
    have h₂ := (measurePreserving_snd (μ := μ)).quasiMeasurePreserving.ae (V.aeF (b (x,z.1)) z.2)
    exact h₁.and h₂
  aeR x := by
    have h₁ := (measurePreserving_fst (ν := νT)).quasiMeasurePreserving.ae (U.aeR x)
    have h₂ : ∀ᵐ t ∂ν.prod νT, (M.next b x t.1,t.2) ∈ V.rr := by
      apply (Measure.ae_prod_iff_ae_ae _).mpr
      · exact Eventually.of_forall fun v => V.aeR (M.next b x v)
      · exact V.mrr.preimage (((M.next_meas hb).comp
          (measurable_const.prodMk measurable_fst)).prodMk measurable_snd)
    exact h₁.and h₂
  runF a ha := Code.seqF hb (x := a) (U.runF _ ha.1) (V.runF _ ha.2)
  runR a ha := Code.seqR hb (x := a) (U.runR _ ha.1) (V.runR _ ha.2)

def Code.atPrefix (D : Code A X Z F R) (x : X) (t : Program A Z ℝ) :
    Routines A Z F R where
  forward := D.forward.pre (fun a => (x,a)) (measurable_const.prodMk measurable_id)
  reverse := D.reverse.pre (fun v => (x,v)) (measurable_const.prodMk measurable_id)
  target := t

omit [Nonempty A] [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem Execution.atPrefix (U : Execution D f M μ ν) (x : X)
    (t : Program A Z ℝ) (P : Measure Z)
    (ht : ∀ᵐ z ∂P, t.RunsLE f z 1 2) :
    (D.atPrefix x t).Implements f (M.ops x) P μ ν where
  forward := Eventually.of_forall fun z => (U.aeF x z).mono fun u hu => U.runF _ hu
  reverse := (U.aeR x).mono fun v hv => by
    rw [M.ops_result]
    exact U.runR _ hv
  target := ht

omit [Inhabited Z] [IsProbabilityMeasure μ] in
theorem Model.Log.mono {L L' : X → Z → ℝ} (h : M.Log μ L)
    (hle : ∀ x z, L' x z ≤ L x z) : M.Log μ L' :=
  fun x z => ⟨(h x z).1,(hle x z).trans (h x z).2⟩

end Chain
end GaussianTilts
