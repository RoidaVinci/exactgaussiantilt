module

public import GaussianTilts.NormalizerScore

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Normalizer

/-! Single-coordinate change of law. The two possible orientations are
averaged before using exchangeability of the fresh seeds. -/

variable {B : ℝ}

open Classical in
def orient (i : Cell B) (p : Pair) (v : ℝ) :=
  if v ∈ Set.Ioc 0 (bias i p / 2) then p else p.swap

theorem orient_measurable (i : Cell B) : Measurable (Function.uncurry (orient i)) :=
  Measurable.ite
    ((measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd (((bias_measurable i).comp measurable_fst).div_const _)))
    measurable_fst (measurable_swap.comp measurable_fst)

def oriented (i : Cell B) (e : Seeds → unitInterval) (t : PairSeeds) :=
  orient i (e t.1.1,e t.1.2) t.2

theorem oriented_measurable (i : Cell B) {e : Seeds → unitInterval} (he : Measurable e) :
    Measurable (oriented i e) :=
  Allocation.measurable_curry_comp (orient_measurable i)
    ((he.comp measurable_fst.fst).prodMk (he.comp measurable_fst.snd)) measurable_snd

theorem orient_average (i : Cell B) (p : Pair) (g : Pair → ℝ) :
    (∫ v, g (orient i p v) ∂Allocation.unitUniform) =
      (bias i p * g p + bias i p.swap * g p.swap) / 2 := by
  let s := Set.Ioc 0 (bias i p / 2)
  have hs : MeasurableSet s := measurableSet_Ioc
  have h : (fun v => g (orient i p v)) = fun v =>
      s.indicator (fun _ => g p - g p.swap) v + g p.swap := by
    funext v
    by_cases hv : v ∈ s
    · rw [orient,ite_eq_left hv,Set.indicator_of_mem hv]
      ring
    · rw [orient,ite_eq_right hv,Set.indicator_of_notMem hv,zero_add]
  have he : Allocation.unitUniform.real s = bias i p / 2 := by
    rw [measureReal_def, Allocation.uniform_pass (bias_half i p),
      ENNReal.toReal_ofReal (bias_half i p).1]
  rw [h,integral_add ((integrable_const _).indicator hs) (integrable_const _),
    integral_indicator_const _ hs,he,smul_eq_mul,integral_const, probReal_univ,one_smul]
  have hv : bias i p.swap = 2-bias i p := by linarith [bias_swap i p]
  rw [hv]
  ring

theorem integrable_abs {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {g : X → ℝ} {c : ℝ} (hg : Measurable g) (hb : ∀ x, |g x| ≤ c) : Integrable g μ :=
  (integrable_const c).mono' hg.aestronglyMeasurable
    (Eventually.of_forall fun x => (Real.norm_eq_abs _).trans_le (hb x))

variable {e : Seeds → unitInterval} {c : ℝ} {g : Pair → ℝ}

/-- Two independent cells are exchangeable, including equal values. -/
theorem pair_average (he : Measurable e) (hg : Measurable g) (hb : ∀ p, |g p| ≤ c) :
    (∫ a, ∫ u, g (a,e u) ∂seedsLaw ∂seedsLaw.map e) =
    ∫ p, (g (e p.1,e p.2) + g (e p.2,e p.1)) / 2 ∂seedsLaw.prod seedsLaw := by
  let H := fun p : Seeds × Seeds => g (e p.1,e p.2)
  let f := fun a : unitInterval => fun u : Seeds => g (a,e u)
  have hH : Measurable H := hg.comp ((he.comp measurable_fst).prodMk (he.comp measurable_snd))
  have hf : Measurable (Function.uncurry f) := hg.comp (measurable_fst.prodMk (he.comp measurable_snd))
  have hM : Measurable (fun a => ∫ u, g (a,e u) ∂seedsLaw) :=
    hf.stronglyMeasurable.integral_prod_right.measurable
  have hi : Integrable H (seedsLaw.prod seedsLaw) :=
    integrable_abs hH (fun _ => hb _)
  have hs : Integrable (fun p => H p.swap) (seedsLaw.prod seedsLaw) :=
    integrable_abs (hH.comp measurable_swap) (fun _ => hb _)
  have heq : (∫ p, H p.swap ∂seedsLaw.prod seedsLaw) =
      (∫ p, H p ∂seedsLaw.prod seedsLaw) :=
    Allocation.reindex_integral Measure.measurePreserving_swap hH
  rw [integral_map he.aemeasurable hM.aestronglyMeasurable]
  change (∫ x, ∫ u, H (x,u) ∂seedsLaw ∂seedsLaw) =
    ∫ p, (H p + H p.swap) / 2 ∂seedsLaw.prod seedsLaw
  rw [← integral_prod _ hi,integral_div,integral_add hi hs,heq]
  ring

theorem oriented_test (i : Cell B) (he : Measurable e) (hg : Measurable g)
    (hb : ∀ p, |g p| ≤ c) :
    (∫ t, g (oriented i e t) ∂pairLaw) =
      ∫ a, ∫ u, bias i (a,e u) * g (a,e u) ∂seedsLaw ∂seedsLaw.map e := by
  have hi : Integrable (fun t => g (oriented i e t)) pairLaw :=
    integrable_abs (hg.comp (oriented_measurable i he)) (fun _ => hb _)
  have hm : Measurable (fun p => bias i p * g p) := (bias_measurable i).mul hg
  have hq (p : Pair) : |bias i p * g p| ≤ 2 * c := by
    rw [abs_mul,abs_of_pos (bias_pos i p)]
    exact mul_le_mul (bias_le i p) (hb p) (abs_nonneg _) (by norm_num)
  rw [pair_average he hm hq, integral_prod _ hi]
  exact integral_congr_ae (Eventually.of_forall fun p => orient_average i (e p.1,e p.2) g)

theorem oriented_second (i : Cell B) (he : Measurable e) :
    (∫ a, ∫ u, bias i (a,e u)^2 ∂seedsLaw ∂seedsLaw.map e) ≤ Real.exp (weight i ^ 2) := by
  have hm : Measurable (fun p => bias i p ^ 2) := (bias_measurable i).pow_const _
  have hb (p : Pair) : |bias i p ^ 2| ≤ 4 := by
    rw [abs_of_nonneg (sq_nonneg _)]
    nlinarith [bias_pos i p,bias_le i p]
  rw [pair_average he hm hb]
  let H := fun p : Seeds × Seeds =>
    (bias i (e p.1,e p.2)^2 + bias i (e p.2,e p.1)^2) / 2
  have hh (p : Seeds × Seeds) : ‖H p‖ ≤ Real.exp (weight i ^ 2) := by
    rw [Real.norm_of_nonneg (show 0 ≤ H p by unfold H; positivity)]
    exact bias_pair_sq i (e p.1,e p.2)
  exact (le_abs_self _).trans (by
    rw [← Real.norm_eq_abs]
    simpa using norm_integral_le_of_norm_le_const (μ := seedsLaw.prod seedsLaw)
      (Eventually.of_forall hh))

end GaussianTilts.Normalizer
