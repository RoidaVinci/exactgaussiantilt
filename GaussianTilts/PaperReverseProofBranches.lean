module

public import GaussianTilts.PaperReverseProofData

@[expose] public section

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal
noncomputable section
namespace GaussianTilts.Paper
namespace Reverse

variable {d m : ℕ} {U Ω : Type} [MeasurableSpace U] [MeasurableSpace Ω]

variable {p : Slot d → ℝ × ℝ} {F : E d × U → Ω} {s : E d × Ω → ℝ}
  {μ : Measure U} {Q : Measure (Unit ⊕ (E d × Ω))} {K : ℝ}

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure Q]

omit [IsProbabilityMeasure μ] in
theorem reference_eq (p : Slot d → ℝ × ℝ) (μ : Measure U) (F : E d × U → Ω) (m : ℕ) :
    reference p μ F m = ((batches d m).prod (μ.prod (volume : Measure unitInterval))).map
      (record p F) := rfl

/-- The swap moves the two pilot outputs along with their candidate. -/
theorem central_law (hp : Measurable p) (hF : Measurable F)
    {ψ : Result d m Ω → ℝ≥0∞} (hψ : Measurable ψ) :
    central p μ F ψ = ∫⁻ z, ENNReal.ofReal (R z.1) * ψ (.inr z) ∂reference p μ F m := by
  let J (b : Batch d m) :=
    ∫⁻ t, ψ (.inr (record p F (b,t))) ∂μ.prod (volume : Measure unitInterval)
  have hm := record_m (m := m) hp hF
  have hJ : Measurable J :=
    (hψ.comp (measurable_inr.comp hm)).lintegral_prod_right'
  refine ((selection hp).exchange seeds hJ).trans ?_
  have hf : Measurable (fun z : Stored d m Ω => ENNReal.ofReal (R z.1) * ψ (.inr z)) :=
    (R_m.comp measurable_fst).ennreal_ofReal.mul (hψ.comp measurable_inr)
  have hr : Measurable (fun z : BatchInput d m U =>
      ENNReal.ofReal (R (record p F z).1) * ψ (.inr (record p F z))) := hf.comp hm
  rw [reference_eq,lintegral_map hf hm,lintegral_prod _ hr.aemeasurable]
  refine lintegral_congr fun b => ?_
  exact (lintegral_const_mul' (μ := μ.prod (volume : Measure unitInterval))
    (ENNReal.ofReal ((selection hp).R b))
    (fun t => ψ (.inr (record p F (b,t)))) ENNReal.ofReal_ne_top).symm

def assemble (z : (E d × U) × Fill d m) : BatchInput d m U :=
  (Step.Sensor.completed z.1.1 z.2.1,z.1.2,z.2.2)

theorem assemble_law (d m : ℕ) (μ : Measure U) [IsProbabilityMeasure μ] :
    MeasurePreserving assemble (((stdGaussian (E d)).prod μ).prod (fills d m))
      ((batches d m).prod (μ.prod (volume : Measure unitInterval))) := by
  have ha := (measurePreserving_prodAssoc ((gaussian d).prod μ)
    (seeds.prod (Step.restLaw d seeds m)) (volume : Measure unitInterval)).symm
  have hb := (Step.fill_law d seeds m μ).prod (MeasurePreserving.id (volume : Measure unitInterval))
  exact (measurePreserving_prodAssoc (batches d m) μ (volume : Measure unitInterval)).comp
    (hb.comp ha)

omit [MeasurableSpace U] [MeasurableSpace Ω] in
/-- A local success is counted only if the fresh pilots and threshold
request the stored record. At an inactive slot the forward bonus is zero. -/
theorem retained (p : Slot d → ℝ × ℝ) (F : E d × U → Ω) (s : E d × Ω → ℝ)
    (K : ℝ) (φ : Stored d m Ω → ℝ≥0∞) (y : E d × U) (a : Fill d m) :
    ENNReal.ofReal (s (y.1,F y) / K) * successTest φ (onSuccess p ((y.1,F y),a)) =
      ENNReal.ofReal (extra s (record p F (assemble (y,a))) / K) *
        φ (record p F (assemble (y,a))) := by
  have hw : (restore p y.1 a none).1 = y.1 := rfl
  change _ = ENNReal.ofReal (extra s (store F (restore p y.1 a) (y.2,a.2)) / K) *
    φ (store F (restore p y.1 a) (y.2,a.2))
  by_cases h : threshold a.2 ≤ gap (restore p y.1 a none)
  · simp only [onSuccess,store,extra,successTest,h,↓reduceIte,hw,Sum.elim_inr]
  · simp only [onSuccess,store,extra,successTest,h,↓reduceIte,Sum.elim_inl,mul_zero,zero_div,
      ENNReal.ofReal_zero,zero_mul]

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure Q] in
theorem insert_law (hp : Measurable p) (hQ : LocalLaw μ F s K Q)
    {φ : Stored d m Ω → ℝ≥0∞} (hφ : Measurable φ) :
    (∫⁻ z, successTest φ z ∂rare p Q m) =
      ∫⁻ y, ENNReal.ofReal (s (y.1,F y) / K) *
        (∫⁻ a, successTest φ (onSuccess p ((y.1,F y),a)) ∂fills d m)
          ∂(stdGaussian (E d)).prod μ := by
  let H (z : E d × Ω) := ∫⁻ a, successTest φ (onSuccess p (z,a)) ∂fills d m
  have ht := successTest_m hφ
  have hm : Measurable H := (ht.comp (onSuccess_m hp)).lintegral_prod_right'
  have hf := finish_m (m := m) (Ω := Ω) hp
  have hcomp : Measurable (fun z : (Unit ⊕ (E d × Ω)) × Fill d m =>
      successTest φ (Function.uncurry (finish p) z)) := ht.comp hf
  rw [rare,lintegral_map ht hf,lintegral_prod _ hcomp.aemeasurable]
  refine Eq.trans ?_ (hQ H hm)
  refine lintegral_congr fun z => ?_
  cases z with
  | inl => simp [Function.uncurry,finish,successTest]
  | inr => rfl

omit [IsProbabilityMeasure Q] in
/-- Exact joint success measure of the auxiliary branch, before
mixing. The original local trial is never retried. -/
theorem rare_law (hp : Measurable p) (hF : Measurable F) (hs : Measurable s)
    (hQ : LocalLaw μ F s K Q) {φ : Stored d m Ω → ℝ≥0∞} (hφ : Measurable φ) :
    (∫⁻ z, successTest φ z ∂rare p Q m) =
      ∫⁻ z, ENNReal.ofReal (extra s z / K) * φ z ∂reference p μ F m := by
  let G (z : Stored d m Ω) := ENNReal.ofReal (extra s z / K) * φ z
  have hg : Measurable G := ((extra_m hs).div_const _).ennreal_ofReal.mul hφ
  have hf := record_m (m := m) hp hF
  have ha := assemble_law d m μ
  have hc : Measurable (fun t => G (record p F t)) := hg.comp hf
  have hu : Measurable (fun z => G (record p F (assemble z))) := hc.comp ha.measurable
  change _ = ∫⁻ z, G z ∂reference p μ F m
  rw [insert_law hp hQ hφ,reference_eq,lintegral_map hg hf,← ha.lintegral_comp hc,
    lintegral_prod _ hu.aemeasurable]
  refine lintegral_congr fun y => ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_congr fun a => retained p F s K φ y a

end Reverse
end GaussianTilts.Paper
