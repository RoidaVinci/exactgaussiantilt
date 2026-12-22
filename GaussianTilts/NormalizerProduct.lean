module

public import GaussianTilts.NormalizerOrientation

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Normalizer

/-! Finite-array factorization under the two independent table laws. -/

variable {d : ℕ} {f : Space d → ℝ} {B : ℝ}

def reference (U : Sampler d) (B : ℝ) (f : Space d → ℝ) :=
  (baseLaw U B f).prod (forwardLaw B)

def mixed (U : Sampler d) (B : ℝ) (f : Space d → ℝ) (p : Table B × ForwardTape B) : Pairs B :=
  fun i => (p.1 i,entry U B f (index i) (p.2 i))

def arranged (U : Sampler d) (B : ℝ) (f : Space d → ℝ) (t : ReverseTape B) : Pairs B :=
  fun i => oriented i (entry U B f (index i)) (t i)

def arrDensity (U : Sampler d) (B : ℝ) (f : Space d → ℝ) (p : Table B × ForwardTape B) :=
  ENNReal.ofReal (product (mixed U B f p))

theorem reference_probability (U : Sampler d) (B : ℝ) (hf : Measurable f) :
    IsProbabilityMeasure (reference U B f) := by
  have := baseLaw_probability U B hf
  unfold reference
  infer_instance

theorem mixed_measurable (U : Sampler d) (B : ℝ) (hf : Measurable f) :
    Measurable (mixed U B f) :=
  Measurable.of_eval fun i => ((measurable_pi_apply i).comp measurable_fst).prodMk
    ((entry_measurable U B hf (index i)).comp ((measurable_pi_apply i).comp measurable_snd))

theorem arranged_measurable (U : Sampler d) (B : ℝ) (hf : Measurable f) :
    Measurable (arranged U B f) :=
  Measurable.of_eval fun i => (oriented_measurable i
    (entry_measurable U B hf (index i))).comp (measurable_pi_apply i)

theorem arrDensity_measurable (U : Sampler d) (B : ℝ) (hf : Measurable f) :
    Measurable (arrDensity U B f) :=
  ((product_measurable B).comp (mixed_measurable U B hf)).ennreal_ofReal

theorem prod_measurable {g : Cell B → Pair → ℝ} (hg : ∀ i, Measurable (g i)) :
    Measurable (fun p : Pairs B => ∏ i, g i (p i)) :=
  Finset.measurable_prod _ (f := fun i (p : Pairs B) => g i (p i))
    (fun i _ => (hg i).comp (measurable_pi_apply i))

theorem prod_integrable (U : Sampler d) (hf : Measurable f)
    {g : Cell B → Pair → ℝ} (hg : ∀ i, Measurable (g i))
    {c : ℝ} (hb : ∀ i p, |g i p| ≤ c) :
    Integrable (fun p => ∏ i, g i (mixed U B f p i)) (reference U B f) := by
  have := reference_probability U B hf
  refine integrable_abs (c := c ^ Fintype.card (Cell B))
    ((prod_measurable hg).comp (mixed_measurable U B hf)) fun p => ?_
  rw [Finset.abs_prod]
  simpa only [Finset.prod_const,Finset.card_univ] using
    Finset.prod_le_prod₀ (s := Finset.univ) (fun i _ => abs_nonneg (g i (mixed U B f p i)))
      (fun i _ => hb i _)

theorem factorize (U : Sampler d) (hf : Measurable f)
    {g : Cell B → Pair → ℝ} (hg : ∀ i, Measurable (g i))
    {c : ℝ} (hb : ∀ i p, |g i p| ≤ c) :
    (∫ p, ∏ i, g i (mixed U B f p i) ∂reference U B f) =
      ∏ i, ∫ a, ∫ u, g i (a,entry U B f (index i) u) ∂seedsLaw ∂cellLaw U B f (index i) := by
  have := baseLaw_probability U B hf
  have : ∀ i : Cell B, IsProbabilityMeasure (cellLaw U B f (index i)) :=
    fun i => cellLaw_probability U B hf _
  rw [reference, integral_prod _ (prod_integrable U hf hg hb)]
  have he (a : Table B) :
      (∫ u, ∏ i, g i (mixed U B f (a,u) i) ∂forwardLaw B) =
        ∏ i, ∫ t, g i (a i,entry U B f (index i) t) ∂seedsLaw :=
    integral_fintype_prod_eq_prod
      (μ := fun _ : Cell B => seedsLaw) (fun i t => g i (a i,entry U B f (index i) t))
  simp_rw [he]
  exact integral_fintype_prod_eq_prod
    (μ := fun i : Cell B => cellLaw U B f (index i))
    (fun i a => ∫ u, g i (a,entry U B f (index i) u) ∂seedsLaw)

theorem product_second_integrable (U : Sampler d) (B : ℝ) (hf : Measurable f) :
    Integrable (fun p => product (mixed U B f p)^2) (reference U B f) := by
  have hm (i : Cell B) : Measurable (fun p => bias i p ^ 2) :=
    (bias_measurable i).pow_const _
  have hb (i : Cell B) (p : Pair) : |bias i p ^ 2| ≤ 4 := by
    rw [abs_of_nonneg (sq_nonneg _)]
    nlinarith [bias_pos i p,bias_le i p]
  simp only [product,← Finset.prod_pow]
  exact prod_integrable U hf hm hb

theorem product_second (U : Sampler d) (B : ℝ) (hf : Measurable f) :
    (∫ p, product (mixed U B f p)^2 ∂reference U B f) ≤ Real.exp 2 := by
  have hm (i : Cell B) : Measurable (fun p => bias i p ^ 2) :=
    (bias_measurable i).pow_const _
  have hb (i : Cell B) (p : Pair) : |bias i p ^ 2| ≤ 4 := by
    rw [abs_of_nonneg (sq_nonneg _)]
    nlinarith [bias_pos i p,bias_le i p]
  simp only [product,← Finset.prod_pow]
  rw [factorize U hf hm hb]
  refine le_trans ?_ (Real.exp_le_exp.mpr (sum_weight_sq B))
  rw [Real.exp_sum]
  exact Finset.prod_le_prod₀
    (fun i _ => integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _)
    (fun i _ => oriented_second i (entry_measurable U B hf _))

end GaussianTilts.Normalizer
