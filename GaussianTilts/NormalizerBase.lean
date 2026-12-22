module

public import GaussianTilts.NormalizerMean

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Normalizer

/-! The base law P_A can depend on the unknown potential. The forward and
reverse tape laws, used for actual computation, do not depend on it. -/

abbrev ForwardTape (B : ℝ) := Cell B → Seeds
abbrev PairSeeds := (Seeds × Seeds) × ℝ
abbrev ReverseTape (B : ℝ) := Cell B → PairSeeds
abbrev forwardLaw (B : ℝ) : Measure (ForwardTape B) := Measure.pi (fun _ : Cell B => seedsLaw)
abbrev pairLaw : Measure PairSeeds := (seedsLaw.prod seedsLaw).prod Allocation.unitUniform
abbrev reverseLaw (B : ℝ) : Measure (ReverseTape B) := Measure.pi (fun _ : Cell B => pairLaw)

variable {d : ℕ} {U : Sampler d} {f : Space d → ℝ} {B D ξ r : ℝ}

def baseLaw (U : Sampler d) (B : ℝ) (f : Space d → ℝ) : Measure (Table B) :=
  Measure.pi (fun i : Cell B => cellLaw U B f (index i))

def table (U : Sampler d) (B : ℝ) (f : Space d → ℝ) (u : ForwardTape B) : Table B :=
  fun i => entry U B f (index i) (u i)

theorem table_measurable (U : Sampler d) (B : ℝ) (hf : Measurable f) :
    Measurable (table U B f) :=
  Measurable.of_eval fun i =>
    (entry_measurable U B hf (index i)).comp (measurable_pi_apply i)

theorem baseLaw_probability (U : Sampler d) (B : ℝ) (hf : Measurable f) :
    IsProbabilityMeasure (baseLaw U B f) := by
  have : ∀ i : Cell B, IsProbabilityMeasure (cellLaw U B f (index i)) :=
    fun i => cellLaw_probability U B hf _
  unfold baseLaw
  infer_instance

theorem table_law (U : Sampler d) (B : ℝ) (hf : Measurable f) :
    MeasurePreserving (table U B f) (forwardLaw B) (baseLaw U B f) := by
  have : ∀ i : Cell B, IsProbabilityMeasure (cellLaw U B f (index i)) :=
    fun i => cellLaw_probability U B hf _
  exact measurePreserving_pi (fun _ : Cell B => seedsLaw)
    (fun i => cellLaw U B f (index i))
    (f := fun i => entry U B f (index i)) (fun i => ⟨entry_measurable U B hf _, rfl⟩)

theorem mean_eq (U : Sampler d) (B : ℝ) (hf : Measurable f) :
    (∫ a, A B a ∂baseLaw U B f) =
      ∑ i : Cell B, weight i * ∫ u, (entry U B f (index i) u : ℝ) ∂seedsLaw := by
  rw [← Allocation.reindex_integral (table_law U B hf) (A_measurable B)]
  unfold A table
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const_mul]
    exact congrArg (weight i * ·)
      (Allocation.reindex_integral (measurePreserving_eval (fun _ : Cell B => seedsLaw) i)
        (entry_measurable U B hf (index i)).subtypeVal)
  · intro i _
    refine Integrable.const_mul (integrable_const (μ := forwardLaw B) (1:ℝ) |>.mono' ?_ ?_) _
    · exact ((entry_measurable U B hf _).subtypeVal.comp (measurable_pi_apply i)).aestronglyMeasurable
    · exact Eventually.of_forall fun u =>
        (Real.norm_of_nonneg (entry U B f _ (u i)).property.1).trans_le
          (entry U B f _ (u i)).property.2

theorem exp_integrable (P : Measure (Table B)) [IsFiniteMeasure P] (c : ℝ) :
    Integrable (fun a => Real.exp (c-A B a)) P := by
  refine (integrable_const (Real.exp c)).mono'
    ((measurable_const.sub (A_measurable B)).exp.aestronglyMeasurable) ?_
  refine Eventually.of_forall fun a => ?_
  rw [Real.norm_of_nonneg (Real.exp_pos _).le,Real.exp_le_exp]
  exact sub_le_self _ (A_nonneg a)

namespace Assumptions

theorem mean_bound (h : Assumptions U B ξ r D f) :
    |(∫ a, A B a ∂baseLaw U B f) - C f 1| ≤ 6 := by
  rw [mean_eq U B h.observed.1,← telescope h.budget f,← Finset.sum_sub_distrib]
  simp_rw [← mul_sub]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  apply le_trans (b := ∑ i : Cell B, (weight i ^ 2 + weight i * (4*ξ)))
  · refine Finset.sum_le_sum fun i _ => ?_
    rw [abs_mul,abs_of_pos (weight_pos i),sq,← mul_add]
    exact mul_le_mul_of_nonneg_left (h.mean_error (index i)) (weight_pos i).le
  · rw [Finset.sum_add_distrib,← Finset.sum_mul,sum_weight]
    have hξ := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one h.budget.le).le h.nonneg
    linarith [sum_weight_sq B,h.small]

theorem exp_lower (h : Assumptions U B ξ r D f) :
    Real.exp (-6) ≤ ∫ a, Real.exp (C f 1 - A B a) ∂baseLaw U B f := by
  let P := baseLaw U B f
  have : IsProbabilityMeasure P := baseLaw_probability U B h.observed.1
  have hl : 1 ≤ ∫ a, Real.exp (C f 1 - A B a) * Real.exp 6 ∂P := by
    have hi0 : Integrable (fun a => C f 1 - A B a) P :=
      (integrable_const (C f 1)).sub (A_integrable P)
    have hi : Integrable (fun a => C f 1 - A B a + 6) P := hi0.add (integrable_const 6)
    have he := (exp_integrable P (C f 1)).mul_const (Real.exp 6)
    have h₁ := integral_mono (hi.add (integrable_const 1)) he fun a => by
      change C f 1 - A B a + 6 + 1 ≤ Real.exp (C f 1 - A B a) * Real.exp 6
      rw [← Real.exp_add]
      exact Real.add_one_le_exp _
    simp only [Pi.add_apply] at h₁
    rw [integral_add hi (integrable_const _),
      integral_add hi0 (integrable_const _),
      integral_sub (integrable_const _) (A_integrable P)] at h₁
    simp only [integral_const,probReal_univ,one_smul] at h₁
    have hm : |(∫ a, A B a ∂P) - C f 1| ≤ 6 := h.mean_bound
    linarith [(abs_le.mp hm).2]
  rw [integral_mul_const] at hl
  rw [Real.exp_neg,← one_div,div_le_iff₀ (Real.exp_pos _)]
  exact hl

end Assumptions

end GaussianTilts.Normalizer
