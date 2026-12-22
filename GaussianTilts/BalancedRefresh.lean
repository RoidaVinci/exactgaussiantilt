module

public import GaussianTilts.Additional
public import GaussianTilts.BalancedWord

@[expose] public section

open MeasureTheory ProbabilityTheory Real Finset
open scoped ENNReal BigOperators
noncomputable section
namespace GaussianTilts.Paper.Balanced.Arc

variable {X : Type} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]

instance fair_probability [Nonempty X] : IsProbabilityMeasure (fair X) := by
  constructor
  have he : (Set.finite_univ (α := X)).toFinset = univ := by ext; simp
  rw [fair,_root_.smul_apply,smul_eq_mul,
    Measure.count_apply_finite _ (Set.finite_univ),he,card_univ]
  exact ENNReal.inv_mul_cancel (by positivity) (by finiteness)

theorem fair_expect (f : X → ℝ) : (∫ x, f x ∂fair X) = 𝔼 x, f x := by
  rw [fair,integral_smul_measure,integral_count,Fintype.expect_eq_sum_div_card,
    ENNReal.toReal_inv,ENNReal.toReal_natCast,smul_eq_mul,div_eq_inv_mul]

theorem fair_bit (f : Bool → ℝ) :
    (∫ x, f x ∂fair Bool) = (f false + f true)/2 := by
  rw [fair_expect,Fintype.expect_eq_sum_div_card]
  simp [add_comm]

section Refresh

variable {Y : ℕ → Type} [∀ i, MeasurableSpace (Y i)]
  (μ : (i : ℕ) → Measure (Y i)) [∀ i, IsProbabilityMeasure (μ i)]

def refresh (i : ℕ) (z : Y i × (∀ j, Y j)) := Function.update z.2 i z.1

theorem refresh_measurable (i : ℕ) : Measurable (refresh (Y := Y) i) := by
  refine Measurable.of_eval fun j => ?_
  by_cases hj : j = i
  · subst j
    simpa [refresh] using (measurable_fst (α := Y i) (β := ∀ j, Y j))
  · simpa [refresh,Function.update_of_ne hj,Function.comp_def] using ((measurable_pi_apply (X := Y) j).comp
      (measurable_snd (α := Y i)))

theorem refresh_law (i : ℕ) :
    MeasurePreserving (refresh i) ((μ i).prod (Measure.infinitePi μ)) (Measure.infinitePi μ) := by
  let take := fun j => if j = i then (Prod.fst : Y j × Y j → Y j) else Prod.snd
  have ht (j) : MeasurePreserving (take j) ((μ j).prod (μ j)) (μ j) := by
    unfold take
    split
    · exact measurePreserving_fst
    · exact measurePreserving_snd
  let U := Measure.infinitePi μ
  have he : MeasurePreserving (Prod.map (Function.eval i) id) (U.prod U) ((μ i).prod U) :=
    (measurePreserving_eval_infinitePi μ i).prod (MeasurePreserving.id U)
  have hf : refresh i ∘ Prod.map (Function.eval i) id =
      (fun z j => take j (z j)) ∘ (fun z : (∀ j, Y j) × (∀ j, Y j) => fun j => (z.1 j,z.2 j)) := by
    ext x j
    by_cases hj : j = i
    · subst j
      simp [refresh,take]
    · simp [refresh,take,hj]
  have hm : Measurable (fun z : ∀ j, Y j × Y j => fun j => take j (z j)) :=
    Measurable.of_eval (fun j => (ht j).measurable.comp (measurable_pi_apply j))
  refine ⟨refresh_measurable _,?_⟩
  change (Measure.map (refresh i) ((μ i).prod U)) = _
  rw [← he.map_eq,Measure.map_map (refresh_measurable _) he.measurable,hf,
    ← Measure.map_map hm (by fun_prop)]
  unfold U
  rw [Measure.infinitePi_prod_infinitePi,Measure.infinitePi_map_pi _ (fun j => (ht j).measurable)]
  simp_rw [fun j => (ht j).map_eq]

theorem fresh_integral (i : ℕ) {f : (∀ j, Y j) → ℝ}
    (hf : Measurable f) (hi : Integrable f (Measure.infinitePi μ)) :
    (∫ t, f t ∂Measure.infinitePi μ) =
    ∫ z, (∫ t, f (Function.update t i z) ∂Measure.infinitePi μ) ∂μ i := by
  have h := refresh_law μ i
  have hc := (h.integrable_comp hf.aestronglyMeasurable).mpr hi
  refine Eq.trans ?_ (integral_prod _ hc)
  simp only [Function.comp_apply]
  rw [← integral_map h.measurable.aemeasurable hf.aestronglyMeasurable,h.map_eq]

end Refresh
end GaussianTilts.Paper.Balanced.Arc
