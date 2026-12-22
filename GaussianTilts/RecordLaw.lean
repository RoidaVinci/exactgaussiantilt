module

public import GaussianTilts.RecordPair

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section

namespace GaussianTilts.Allocation

/-! The marked pair law for independent records, including the failure
events on both sides, and the corresponding conditional logarithmic bound. -/

variable {Z W F G R S : Type*} [MeasurableSpace Z] [MeasurableSpace W]
  [MeasurableSpace F] [MeasurableSpace G] [MeasurableSpace R] [MeasurableSpace S]
  {M : Operations Z F R} {N : Operations W G S}
  {P : Measure Z} {Q : Measure W} {μ : Measure F} {η : Measure G}
  {ν : Measure R} {σ : Measure S}
  {c r : ℝ} {T : Z × W → ℝ}

def splitPair (z : (Z × W) × (F × G)) := ((z.1.1,z.2.1),(z.1.2,z.2.2))

theorem splitPair_law (P : Measure Z) (Q : Measure W) (μ : Measure F) (η : Measure G)
    [SFinite P] [SFinite Q] [SFinite μ] [SFinite η] :
    MeasurePreserving splitPair ((P.prod Q).prod (μ.prod η)) ((P.prod μ).prod (Q.prod η)) := by
  have h₁ := measurePreserving_prodAssoc P Q (μ.prod η)
  have h₂ := (MeasurePreserving.id P).prod (measurePreserving_prodAssoc Q μ η).symm
  have h₃ := (MeasurePreserving.id P).prod
    ((Measure.measurePreserving_swap (μ := Q) (ν := μ)).prod (MeasurePreserving.id η))
  have h₄ := (MeasurePreserving.id P).prod (measurePreserving_prodAssoc μ Q η)
  have h₅ := (measurePreserving_prodAssoc P μ (Q.prod η)).symm
  exact h₅.comp (h₄.comp (h₃.comp (h₂.comp h₁)))

def fuse (c : ℝ) (z : (Z × ℝ) × (W × ℝ)) := ((z.1.1,z.2.1),c*(z.1.2*z.2.2))

theorem fuse_m (c : ℝ) : Measurable (fuse (Z := Z) (W := W) c) := by
  unfold fuse
  fun_prop

namespace Operations
variable [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure μ]
  [IsProbabilityMeasure η] [IsProbabilityMeasure ν] [IsProbabilityMeasure σ]

theorem merge_density (M : Operations Z F R) (N : Operations W G S)
    (hc : 1 ≤ c) (hT : ∀ z, 0 < T z) (hm : Measurable T)
    (x : (Z × W) × (F × G)) :
    (M.merge N c hc T hT hm).density x =
      M.density (splitPair x).1 * N.density (splitPair x).2 := by
  have hp : 0 < c := zero_lt_one.trans_le hc
  simp only [merge,density,splitPair]
  rw [mul_div_mul_left _ _ hp.ne', mul_div_mul_comm,
    ENNReal.ofReal_mul (div_pos (M.sPos _ _) M.kPos).le]

theorem ReverseLaw.merge (hM : M.ReverseLaw P μ ν) (hN : N.ReverseLaw Q η σ)
    (hc : 1 ≤ c) (hT : ∀ z, 0 < T z) (hm : Measurable T) :
    (M.merge N c hc T hT hm).ReverseLaw (P.prod Q) (μ.prod η) (ν.prod σ) := by
  let L := M.merge N c hc T hT hm
  have hp := congrArg (fun m => m.map (fuse (Z := Z) (W := W) c))
    (congrArg₂ Measure.prod (show _ = _ from hM) (show _ = _ from hN))
  rw [Measure.map_prod_map _ _ M.measurableExposed N.measurableExposed,
    Measure.prod_restrict, Measure.map_map (fuse_m _) (M.measurableExposed.prodMap N.measurableExposed),
    Measure.map_prod_map _ _ M.measurablePair N.measurablePair,
    prod_withDensity M.measurableDensity N.measurableDensity,
    Measure.map_map (fuse_m _) (M.measurablePair.prodMap N.measurablePair)] at hp
  refine hp.trans ?_
  apply Measure.ext_of_lintegral
  intro v hv
  let H : (Z × F) × (W × G) → ℝ≥0∞ := fun p => M.density p.1 * N.density p.2
  let A : (Z × F) × (W × G) → (Z × W) × ℝ :=
    fuse c ∘ Prod.map M.forwardPair N.forwardPair
  have hH : Measurable H := (M.measurableDensity.comp measurable_fst).mul
    (N.measurableDensity.comp measurable_snd)
  have hA : Measurable A := (fuse_m _).comp (M.measurablePair.prodMap N.measurablePair)
  change (∫⁻ z, v z ∂(((P.prod μ).prod (Q.prod η)).withDensity H).map A) =
    ∫⁻ z, v z ∂(((P.prod Q).prod (μ.prod η)).withDensity L.density).map L.forwardPair
  rw [lintegral_map hv hA,lintegral_map hv L.measurablePair,
    lintegral_withDensity_eq_lintegral_mul _ hH (show Measurable (fun x => v (A x)) from hv.comp hA),
    lintegral_withDensity_eq_lintegral_mul _ L.measurableDensity
      (show Measurable (fun x => v (L.forwardPair x)) from hv.comp L.measurablePair),
    ← (splitPair_law P Q μ η).lintegral_comp (hH.mul (show Measurable (fun x => v (A x)) from hv.comp hA))]
  exact lintegral_congr fun z => congrArg (fun a => a * v (L.forwardPair z))
    (merge_density M N hc hT hm z).symm

def LogFloor (M : Operations Z F R) (P : Measure Z) (μ : Measure F) (u : Z → ℝ) : Prop :=
  ∀ᵐ z ∂P, Integrable (fun t => Real.log (M.S z t)) μ ∧
    u z ≤ ∫ t, Real.log (M.S z t) ∂μ

variable {u : Z → ℝ} {v : W → ℝ}

theorem LogFloor.merge (hM : M.LogFloor P μ u) (hN : N.LogFloor Q η v)
    (hc : 1 ≤ c) (hT : ∀ z, 0 < T z) (hm : Measurable T) :
    (M.merge N c hc T hT hm).LogFloor (P.prod Q) (μ.prod η)
      (fun z => Real.log c + (u z.1 + v z.2)) := by
  filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae hM,
    measurePreserving_snd.quasiMeasurePreserving.ae hN] with z hz hw
  have h₁ := hz.1.comp_fst η
  have h₂ := hw.1.comp_snd μ
  have he : (fun t => Real.log ((M.merge N c hc T hT hm).S z t)) =
      (fun t => Real.log c + (Real.log (M.S z.1 t.1) + Real.log (N.S z.2 t.2))) := by
    funext t
    simp only [Operations.merge, Real.log_mul (zero_lt_one.trans_le hc).ne'
      (mul_pos (M.sPos _ _) (N.sPos _ _)).ne',
      Real.log_mul (M.sPos _ _).ne' (N.sPos _ _).ne']
  rw [he]
  refine ⟨(integrable_const _).add (h₁.add h₂),?_⟩
  have h₃ : Integrable (fun x : F × G => Real.log (M.S z.1 x.1) + Real.log (N.S z.2 x.2)) (μ.prod η) := h₁.add h₂
  rw [integral_add (integrable_const _) h₃,integral_add h₁ h₂,
    integral_fun_fst (fun t => Real.log (M.S z.1 t)), integral_fun_snd (fun t => Real.log (N.S z.2 t))]
  simpa using add_le_add (le_refl (Real.log c)) (add_le_add hz.2 hw.2)

omit [IsProbabilityMeasure P] [IsProbabilityMeasure μ] in
theorem LogFloor.lower (hM : M.LogFloor P μ u) (h : ∀ z, Real.log (M.T z) ≤ u z) :
    M.LogLower P μ := hM.mono fun z hz => ⟨hz.1,(h z).trans hz.2⟩

end Operations
end GaussianTilts.Allocation
