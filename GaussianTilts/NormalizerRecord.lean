module

public import GaussianTilts.NormalizerDensity

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Normalizer

/-! The normalizer component as a one-record operation. Its target weight is
a mathematical factor for the product assembly. It is never queried. -/

open Allocation
variable {d : ℕ} {f : Space d → ℝ} {U : Sampler d} {B ξ r D ℓ : ℝ}

def reveal (u : Pairs B) : Table B × ℝ := (fun i => (u i).1,product u)

theorem reveal_measurable (B : ℝ) : Measurable (reveal (B := B)) :=
  (Measurable.of_eval (fun i => (measurable_pi_apply i).fst)).prodMk (product_measurable B)

def fwdWork (U : Sampler d) (B : ℝ) (f : Space d → ℝ) (u : ForwardTape B) :=
  ∑ i, entryWork U B f (index i) (u i)

def pairWork (U : Sampler d) (B : ℝ) (f : Space d → ℝ) (k : ℕ) (v : PairSeeds) :=
  entryWork U B f k v.1.1 + entryWork U B f k v.1.2

def revWork (U : Sampler d) (B : ℝ) (f : Space d → ℝ) (v : ReverseTape B) :=
  ∑ i, pairWork U B f (index i) (v i)

theorem fwdWork_measurable (U : Sampler d) (B : ℝ) (hf : Measurable f) :
    Measurable (fwdWork U B f) :=
  Finset.measurable_sum _ (f := fun i (u : ForwardTape B) => entryWork U B f (index i) (u i))
    (fun i _ => (entryWork_measurable U B hf _).comp (measurable_pi_apply i))

theorem pairWork_measurable (U : Sampler d) (B : ℝ) (hf : Measurable f) (k : ℕ) :
    Measurable (pairWork U B f k) :=
  ((entryWork_measurable U B hf k).comp measurable_fst.fst).add
    ((entryWork_measurable U B hf k).comp measurable_fst.snd)

theorem revWork_measurable (U : Sampler d) (B : ℝ) (hf : Measurable f) :
    Measurable (revWork U B f) :=
  Finset.measurable_sum _ (f := fun i (u : ReverseTape B) => pairWork U B f (index i) (u i))
    (fun i _ => (pairWork_measurable U B hf _).comp (measurable_pi_apply i))

def ops (U : Sampler d) (B : ℝ) (hf : Measurable f) (ℓ : ℝ) :
    Operations (Table B) (ForwardTape B) (ReverseTape B) where
  T a := Real.exp (C f 1 - A B a - ℓ)
  K := 1
  S a u := score a (table U B f u)
  state v := (reveal (arranged U B f v)).1
  score v := (reveal (arranged U B f v)).2
  ok := Set.univ
  forwardWork _ := fwdWork U B f
  reverseWork := revWork U B f
  kLower := le_rfl
  tPos _ := Real.exp_pos _
  sPos _ _ := score_pos _ _
  scorePos _ _ := Finset.prod_pos fun i _ => bias_pos i _
  measurableT := ((measurable_const.sub (A_measurable B)).sub_const _).exp
  measurableS := Allocation.measurable_curry_comp (score_measurable B)
    measurable_fst ((table_measurable U B hf).comp measurable_snd)
  measurableState := ((reveal_measurable B).comp (arranged_measurable U B hf)).fst
  measurableScore := ((reveal_measurable B).comp (arranged_measurable U B hf)).snd
  measurableOK := MeasurableSet.univ
  measurableForwardWork := (fwdWork_measurable U B hf).comp measurable_snd
  measurableReverseWork := revWork_measurable U B hf

theorem ops_reverse (U : Sampler d) (B : ℝ) (hf : Measurable f) (ℓ : ℝ) :
    (ops U B hf ℓ).ReverseLaw (baseLaw U B f) (forwardLaw B) (reverseLaw B) := by
  have he : (ops U B hf ℓ).density = arrDensity U B f := by
    funext p
    unfold Operations.density
    change ENNReal.ofReal (product (mixed U B f p) / 1) = _
    rw [div_one]
    rfl
  unfold Operations.ReverseLaw
  rw [he]
  change ((reverseLaw B).restrict Set.univ).map (reveal ∘ arranged U B f) =
    ((reference U B f).withDensity (arrDensity U B f)).map (reveal ∘ mixed U B f)
  rw [Measure.restrict_univ,← Measure.map_map (reveal_measurable B) (arranged_measurable U B hf),
    ← Measure.map_map (reveal_measurable B) (mixed_measurable U B hf),arranged_law U B hf]

theorem ops_second_integrable (U : Sampler d) (B : ℝ) (hf : Measurable f) (ℓ : ℝ) :
    Integrable (fun p => (ops U B hf ℓ).S p.1 p.2 ^ 2)
      ((baseLaw U B f).prod (forwardLaw B)) :=
  product_second_integrable U B hf

theorem ops_second (U : Sampler d) (B : ℝ) (hf : Measurable f) (ℓ : ℝ) :
    (∫ p, (ops U B hf ℓ).S p.1 p.2 ^ 2 ∂(baseLaw U B f).prod (forwardLaw B)) ≤ Real.exp 2 :=
  product_second U B hf

theorem ops_second_lintegral (U : Sampler d) (B : ℝ) (hf : Measurable f) (ℓ : ℝ) :
    (∫⁻ p, ENNReal.ofReal ((ops U B hf ℓ).S p.1 p.2 ^ 2)
      ∂(baseLaw U B f).prod (forwardLaw B)) ≤ ENNReal.ofReal (Real.exp 2) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (ops_second_integrable U B hf ℓ)
    (Eventually.of_forall fun _ => sq_nonneg _)]
  exact ENNReal.ofReal_mono (ops_second U B hf ℓ)

theorem ops_T_integrable (U : Sampler d) (B : ℝ) (hf : Measurable f) (ℓ : ℝ) :
    Integrable (ops U B hf ℓ).T (baseLaw U B f) := by
  have := baseLaw_probability U B hf
  have he : (ops U B hf ℓ).T = fun a => Real.exp ((C f 1 - ℓ) - A B a) :=
    funext fun a => congrArg Real.exp (sub_right_comm (C f 1) (A B a) ℓ)
  rw [he]
  exact exp_integrable _ _

namespace Assumptions

theorem log_score (h : Assumptions U B ξ r D f) (a : Table B) :
    Integrable (fun u => Real.log (score a (table U B f u))) (forwardLaw B) ∧
    C f 1 - A B a - 7 ≤ ∫ u, Real.log (score a (table U B f u)) ∂forwardLaw B := by
  have hm : Measurable (fun u => Real.log (score a (table U B f u))) :=
    ((score_measurable B).comp (measurable_const.prodMk (table_measurable U B h.observed.1))).log
  have hi := integrable_abs (μ := forwardLaw B) hm (fun u => score_log_abs a (table U B f u))
  have hlaw := table_law U B h.observed.1
  have := baseLaw_probability U B h.observed.1
  have ha : Integrable (fun u => A B (table U B f u)) (forwardLaw B) :=
    (hlaw.integrable_comp (A_measurable B).aestronglyMeasurable).mpr (A_integrable _)
  have hs : Integrable (fun u => A B (table U B f u) - A B a) (forwardLaw B) :=
    ha.sub (integrable_const _)
  refine ⟨hi,le_trans ?_ (integral_mono (hs.sub (integrable_const 1)) hi
    (fun u => score_log_lower a (table U B f u)))⟩
  simp only [Pi.sub_apply]
  rw [integral_sub hs (integrable_const _),integral_sub ha (integrable_const _),
    Allocation.reindex_integral hlaw (A_measurable B)]
  simp only [integral_const,probReal_univ,one_smul]
  linarith [(abs_le.mp h.mean_bound).1]

theorem log_lower (h : Assumptions U B ξ r D f) (hℓ : 7 ≤ ℓ) :
    (ops U B h.observed.1 ℓ).LogLower (baseLaw U B f) (forwardLaw B) := by
  refine Eventually.of_forall fun a => ⟨(h.log_score a).1,?_⟩
  change Real.log (Real.exp (C f 1 - A B a - ℓ)) ≤ _
  rw [Real.log_exp]
  exact (sub_le_sub_left hℓ _).trans (h.log_score a).2

theorem normalizer_lower (h : Assumptions U B ξ r D f) (ℓ : ℝ) :
    Real.exp (-6-ℓ) ≤ (ops U B h.observed.1 ℓ).normalizer (baseLaw U B f) := by
  have he : (ops U B h.observed.1 ℓ).T = fun a => Real.exp (C f 1 - A B a) / Real.exp ℓ :=
    funext fun _ => Real.exp_sub _ _
  rw [Operations.normalizer,he,integral_div,Real.exp_sub]
  exact div_le_div_of_nonneg_right h.exp_lower (Real.exp_pos _).le

end Assumptions

end GaussianTilts.Normalizer
