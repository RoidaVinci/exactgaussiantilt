module

public import GaussianTilts.AllocLevels

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Allocation

/-! Product laws for arrays. The tape type may include arbitrarily much auxiliary
randomness. Slot permutations act on the entire tape, including pilot outcomes. -/

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {j : ℕ}

abbrev iid (μ : Measure Ω) (j : ℕ) := Measure.pi (fun _ : Slot j => μ)

def values (X : Ω → ℝ) (u : Slot j → Ω) : Block j := fun i => X (u i)

theorem measurable_values {X : Ω → ℝ} (hX : Measurable X) :
    Measurable (values X (j := j)) :=
  Measurable.of_eval fun _ => hX.comp (measurable_pi_apply _)

theorem reindex (μ : Measure Ω) [IsProbabilityMeasure μ]
    {ι β : Type*} [Fintype ι] [Fintype β] (e : ι ≃ β) :
    MeasurePreserving (fun x : β → Ω => x ∘ e)
      (Measure.pi (fun _ : β => μ)) (Measure.pi (fun _ : ι => μ)) := by
  exact measurePreserving_arrowCongr' (fun _ => μ) (fun _ => μ) e.symm
    (MeasurableEquiv.refl _) (fun _ => MeasurePreserving.id _)

theorem split_law (μ : Measure Ω) [IsProbabilityMeasure μ] (j : ℕ) :
    MeasurePreserving (fun u : Slot (j+1) → Ω => (leftHalf u, rightHalf u))
      (iid μ (j+1)) ((iid μ j).prod (iid μ j)) := by
  exact (measurePreserving_sumPiEquivProdPi
    (fun _ : Slot j ⊕ Slot j => μ)).comp (reindex μ (pairing j))

theorem left_law (μ : Measure Ω) [IsProbabilityMeasure μ] (j : ℕ) :
    MeasurePreserving leftHalf (iid μ (j+1)) (iid μ j) :=
  measurePreserving_fst.comp (split_law μ j)

theorem right_law (μ : Measure Ω) [IsProbabilityMeasure μ] (j : ℕ) :
    MeasurePreserving rightHalf (iid μ (j+1)) (iid μ j) :=
  measurePreserving_snd.comp (split_law μ j)

theorem turn_law (μ : Measure Ω) [IsProbabilityMeasure μ] (σ : Orientation j) :
    MeasurePreserving (turn σ) (iid μ j) (iid μ j) :=
  reindex μ (turnPerm j σ)

theorem reindex_integral {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {a : Measure A} {b : Measure B} {q : A → B} (hq : MeasurePreserving q a b)
    {f : B → ℝ} (hf : Measurable f) :
    (∫ x, f (q x) ∂a) = ∫ y, f y ∂b := by
  rw [← hq.map_eq, integral_map hq.measurable.aemeasurable hf.aestronglyMeasurable]

omit [IsProbabilityMeasure μ] in
theorem integral_expect {ι : Type*} [Fintype ι] {f : ι → Ω → ℝ}
    (hf : ∀ i, Integrable (f i) μ) :
    (∫ x, 𝔼 i, f i x ∂μ) = 𝔼 i, ∫ x, f i x ∂μ := by
  simp only [Fintype.expect_eq_sum_div_card, integral_div]
  rw [integral_finsetSum _ (fun i _ => hf i)]

omit [IsProbabilityMeasure μ] in
theorem integrable_expect {ι : Type*} [Fintype ι] {f : ι → Ω → ℝ}
    (hf : ∀ i, Integrable (f i) μ) : Integrable (fun x => 𝔼 i, f i x) μ := by
  simp only [Fintype.expect_eq_sum_div_card]
  exact (integrable_finsetSum _ (fun i _ => hf i)).div_const _

theorem integral_block_avg {X : Ω → ℝ} (hX : Integrable X μ) (j : ℕ) :
    (∫ u, avg (values X u) ∂iid μ j) = ∫ t, X t ∂μ := by
  unfold avg values
  rw [integral_expect (f := fun (i : Slot j) (u : Slot j → Ω) => X (u i))]
  · refine Eq.trans ?_ (Fintype.expect_const (ι := Slot j) (∫ t, X t ∂μ))
    exact Finset.expect_congr rfl (fun i _ =>
        integral_comp_eval (μ := fun _ : Slot j => μ) (i := i) hX.aestronglyMeasurable)
  · exact fun i => integrable_comp_eval (μ := fun _ : Slot j => μ) (i := i) hX

theorem integrable_block_avg {X : Ω → ℝ} (hX : Integrable X μ) (j : ℕ) :
    Integrable (fun u => avg (values X u)) (iid μ j) :=
  integrable_expect (f := fun (i : Slot j) (u : Slot j → Ω) => X (u i))
    (fun i => integrable_comp_eval (μ := fun _ : Slot j => μ) (i := i) hX)

theorem memLp_block_avg {X : Ω → ℝ} (hX : MemLp X 2 μ) (j : ℕ) :
    MemLp (fun u => avg (values X u)) 2 (iid μ j) := by
  simp only [avg,values,Fintype.expect_eq_sum_div_card,div_eq_inv_mul]
  exact (memLp_finsetSum _ (f := fun (i : Slot j) (u : Slot j → Ω) => X (u i)) (fun i _ =>
    hX.comp_measurePreserving (measurePreserving_eval (fun _ : Slot j => μ) i))).const_mul _

theorem variance_block_avg {X : Ω → ℝ} (hX : MemLp X 2 μ) (j : ℕ) :
    Var[fun u => avg (values X u); iid μ j] = Var[X; μ] / (2:ℝ)^j := by
  have he : (fun u : Slot j → Ω => avg (values X u)) =
      fun u => ((2:ℝ)^j)⁻¹ * (∑ i : Slot j, fun t : Slot j → Ω => X (t i)) u := by
    ext u
    simp [avg, values, Fintype.expect_eq_sum_div_card, Slot, div_eq_inv_mul]
  rw [he, variance_const_mul, variance_sum_pi (X := fun _ : Slot j => X) (fun _ => hX)]
  simp [Slot]
  field_simp

theorem integrable_unit {A : Type*} [MeasurableSpace A] {ν : Measure A} [IsFiniteMeasure ν]
    {f : A → ℝ} (hf : Measurable f) (h : ∀ x, f x ∈ Set.Icc (0:ℝ) 1) : Integrable f ν :=
  Integrable.of_bound hf.aestronglyMeasurable 1 (Eventually.of_forall fun x =>
    (Real.norm_of_nonneg (h x).1).trans_le (h x).2)

theorem integral_abs_centered_le {X : Ω → ℝ} (hX : MemLp X 2 μ) :
    (∫ t, |X t - ∫ x, X x ∂μ| ∂μ) ≤ Real.sqrt (Var[X; μ]) := by
  have hΔ := (hX.sub (memLp_const (∫ x, X x ∂μ))).abs
  have hv := (variance_nonneg _ μ).trans_eq (variance_eq_sub hΔ)
  refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
  rw [variance_eq_integral hX.aemeasurable]
  simpa only [Pi.pow_apply, Pi.abs_apply, Pi.sub_apply, sq_abs] using (sub_nonneg.mp hv)

end GaussianTilts.Allocation
