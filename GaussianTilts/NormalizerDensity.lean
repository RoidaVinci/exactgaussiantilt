module

public import GaussianTilts.NormalizerProduct

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Normalizer

/-! The joint law of all post-orientation pairs. Rectangles suffice by
uniqueness of finite product measures. Both coordinates are retained. -/

variable {d : ℕ} {f : Space d → ℝ} {B : ℝ}

theorem arranged_test (U : Sampler d) (hf : Measurable f) {g : Cell B → Pair → ℝ}
    (hg : ∀ i, Measurable (g i)) (hb : ∀ i p, |g i p| ≤ 1) :
    (∫ t, ∏ i, g i (arranged U B f t i) ∂reverseLaw B) =
      ∫ p, product (mixed U B f p) * (∏ i, g i (mixed U B f p i)) ∂reference U B f := by
  have hm (i : Cell B) : Measurable fun p => bias i p * g i p :=
    (bias_measurable i).mul (hg i)
  have hc (i : Cell B) (p : Pair) : |bias i p * g i p| ≤ 2 := by
    rw [abs_mul,abs_of_pos (bias_pos i p)]
    simpa using mul_le_mul (bias_le i p) (hb i p) (abs_nonneg _) (by norm_num)
  simp only [product,← Finset.prod_mul_distrib]
  rw [factorize U hf hm hc]
  have hleft : (∫ t, ∏ i, g i (arranged U B f t i) ∂reverseLaw B) =
      ∏ i, ∫ v, g i (oriented i (entry U B f (index i)) v) ∂pairLaw :=
    integral_fintype_prod_eq_prod (μ := fun _ : Cell B => pairLaw)
      (fun i v => g i (oriented i (entry U B f (index i)) v))
  rw [hleft]
  exact Finset.prod_congr rfl (fun i _ =>
    oriented_test i (entry_measurable U B hf _) (hg i) (hb i))

private theorem rectangle (s : Cell B → Set Pair) (p : Pairs B) :
    (Set.univ.pi s).indicator (1 : Pairs B → ℝ) p = ∏ i, (s i).indicator (1:Pair → ℝ) (p i) := by
  classical
  simp only [Set.indicator,Pi.one_apply,Finset.prod_ite_zero,Set.mem_pi,
    Set.mem_univ,Finset.mem_univ,forall_const,Finset.prod_const_one]

theorem arranged_rectangle (U : Sampler d) (hf : Measurable f)
    {s : Cell B → Set Pair} (hs : ∀ i, MeasurableSet (s i)) :
    (reverseLaw B).map (arranged U B f) (Set.univ.pi s) =
      ((reference U B f).withDensity (arrDensity U B f)).map (mixed U B f) (Set.univ.pi s) := by
  let H := Set.univ.pi s
  have hH : MeasurableSet H := MeasurableSet.univ_pi hs
  have hl := arranged_measurable U B hf
  have hr := mixed_measurable U B hf
  have hI : Integrable (fun p => product (mixed U B f p)) (reference U B f) :=
    prod_integrable U hf bias_measurable (fun i p => by
      rw [abs_of_pos (bias_pos i p)]
      exact bias_le i p)
  have hR := hI.indicator (hH.preimage hr)
  have hn : 0 ≤ᵐ[reference U B f]
      (mixed U B f ⁻¹' H).indicator (fun p => product (mixed U B f p)) :=
    Eventually.of_forall fun p => Set.indicator_nonneg
      (fun _ _ => Finset.prod_nonneg (fun i _ => (bias_pos i _).le)) p
  have he : (∫ t, (arranged U B f ⁻¹' H).indicator 1 t ∂reverseLaw B) =
      ∫ p, (mixed U B f ⁻¹' H).indicator (fun p => product (mixed U B f p)) p
        ∂reference U B f := by
    have hm (i : Cell B) : Measurable ((s i).indicator (1:Pair → ℝ)) :=
      measurable_one.indicator (hs i)
    have hb (i : Cell B) (p : Pair) : |(s i).indicator (1:Pair → ℝ) p| ≤ 1 := by
      by_cases h : p ∈ s i <;> simp [h]
    refine Eq.trans ?_ ((arranged_test U hf hm hb).trans ?_)
    · refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      dsimp only
      rw [← rectangle s (arranged U B f t)]
      by_cases ht : arranged U B f t ∈ H
      · rw [Set.indicator_of_mem ht,Set.indicator_of_mem
          (show t ∈ arranged U B f ⁻¹' H from ht)]
        rfl
      · rw [Set.indicator_of_notMem ht,Set.indicator_of_notMem
          (show t ∉ arranged U B f ⁻¹' H from ht)]
    · refine integral_congr_ae (Eventually.of_forall fun p => ?_)
      dsimp only
      rw [← rectangle s (mixed U B f p)]
      by_cases hp : mixed U B f p ∈ H
      · rw [Set.indicator_of_mem hp,Set.indicator_of_mem
          (show p ∈ mixed U B f ⁻¹' H from hp),Pi.one_apply,mul_one]
      · rw [Set.indicator_of_notMem hp,Set.indicator_of_notMem
          (show p ∉ mixed U B f ⁻¹' H from hp),mul_zero]
  rw [Measure.map_apply hl hH,Measure.map_apply hr hH,
    ← ofReal_measureReal (measure_ne_top (reverseLaw B) _),
    ← integral_indicator_one (hH.preimage hl),he,ofReal_integral_eq_lintegral_ofReal hR hn,
    withDensity_apply _ (hH.preimage hr),← lintegral_indicator (hH.preimage hr)]
  refine lintegral_congr fun p => ?_
  by_cases hp : p ∈ mixed U B f ⁻¹' H
  · rw [Set.indicator_of_mem hp,Set.indicator_of_mem hp]
    rfl
  · rw [Set.indicator_of_notMem hp,Set.indicator_of_notMem hp,ENNReal.ofReal_zero]

theorem arranged_law (U : Sampler d) (B : ℝ) (hf : Measurable f) :
    (reverseLaw B).map (arranged U B f) =
      ((reference U B f).withDensity (arrDensity U B f)).map (mixed U B f) := by
  let g := fun i : Cell B => oriented i (entry U B f (index i))
  have hm (i : Cell B) : Measurable (g i) := oriented_measurable i (entry_measurable U B hf _)
  have he : (reverseLaw B).map (arranged U B f) =
      Measure.pi (fun i => pairLaw.map (g i)) :=
    Measure.pi_map_pi (μ := fun _ : Cell B => pairLaw) (fun i => (hm i).aemeasurable)
  rw [he]
  refine Measure.pi_eq fun s hs => ?_
  rw [← Measure.pi_pi,← he]
  exact (arranged_rectangle U hf hs).symm

end GaussianTilts.Normalizer
