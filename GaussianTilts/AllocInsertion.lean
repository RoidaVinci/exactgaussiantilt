module

public import GaussianTilts.AllocTelescoping

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Allocation

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : Ω → ℝ} {j k : ℕ}

/-- Replacing a slot by a fresh independent record preserves the iid array.
The proof swaps the distinguished coordinate with the extra independent tape. -/
theorem replace_law (μ : Measure Ω) [IsProbabilityMeasure μ] (i : Slot j) :
    MeasurePreserving
      (fun z : (Slot j → Ω) × Ω => Function.update z.1 i z.2) ((iid μ j).prod μ) (iid μ j) := by
  let e := MeasurableEquiv.piOptionEquivProd (fun _ : Option (Slot j) => Ω)
  have he : MeasurePreserving e.symm ((iid μ j).prod μ)
      (Measure.pi (fun _ : Option (Slot j) => μ)) :=
    ⟨e.symm.measurable, Measure.pi_map_piOptionEquivProd (fun _ => μ)⟩
  let swapI := Equiv.swap (none : Option (Slot j)) (some i)
  have hp := (measurePreserving_fst (ν := μ)).comp
    (he.symm.comp ((reindex μ swapI).comp he))
  convert hp using 1
  ext z l
  change Function.update z.1 i z.2 l = e.symm z (swapI (some l))
  rw [Function.update_apply, show swapI = Equiv.swap none (some i) from rfl, Equiv.swap_apply_def]
  by_cases hl : l = i
  · subst l
    simp only [reduceCtorEq, ↓reduceIte]
    exact (congrArg Prod.snd (e.apply_symm_apply z)).symm
  · simp only [hl,Option.some.injEq,reduceCtorEq, ↓reduceIte]
    exact (congrArg (fun t => t.1 l) (e.apply_symm_apply z)).symm

theorem measurable_update {A : Type*} [MeasurableSpace A] {f : A → Slot j → Ω} {g : A → Ω}
    (hf : Measurable f) (hg : Measurable g) (i : Slot j) :
    Measurable fun t => Function.update (f t) i (g t) := by
  apply Measurable.of_eval
  intro l
  by_cases hl : l = i
  · subst l
    simpa using hg
  · simp only [Function.update_of_ne hl]
    exact hf.eval

omit [MeasurableSpace Ω] in
theorem values_update (X : Ω → ℝ) (u : Slot j → Ω) (i : Slot j) (t : Ω) :
    values X (Function.update u i t) = Function.update (values X u) i (X t) := by
  ext l
  simp only [Function.update_apply,values]
  split <;> rfl

theorem insert_fixed_integral (hX : Good μ X) (i : Slot j)
    {f : Block j → ℝ} (hf : Measurable f)
    (hb : ∀ x, valid x → f x ∈ Set.Icc (0:ℝ) 1) :
    (∫ t, X t * (∫ u, f (Function.update (values X u) i (X t)) ∂iid μ j) ∂μ) =
    ∫ u, X (u i) * f (values X u) ∂iid μ j := by
  let F : (Slot j → Ω) → ℝ := fun u => X (u i) * f (values X u)
  have hv := hf.comp (measurable_values hX.measurable)
  have hm : Measurable F := (hX.measurable.comp (measurable_pi_apply _)).mul hv
  have hI : Integrable F (iid μ j) := by
    have hi := integrable_comp_eval (μ := fun _ : Slot j => μ) (i := i) hX.integrable
    refine hi.mul_bdd hv.aestronglyMeasurable (c := 1) (Eventually.of_forall fun u => ?_)
    have h := hb (values X u) (fun _ => hX.pos _)
    exact (Real.norm_of_nonneg h.1).trans_le h.2
  have hi := ((replace_law μ i).integrable_comp hm.aestronglyMeasurable).mpr hI
  rw [← reindex_integral (replace_law μ i) hm]
  rw [integral_prod_symm (fun z => F (Function.update z.1 i z.2)) hi]
  simp only [F, Function.update_self, values_update, integral_const_mul]

/-- Average over the initially uniform position of the reverse record. -/
def unmark (f : Block j → ℝ) (x : Block j) (s : ℝ) :=
  𝔼 i : Slot j, f (Function.update x i s)

theorem valid.update {x : Block j} (hx : valid x) {s : ℝ} (hs : 0 < s) (i : Slot j) :
    valid (Function.update x i s) := by
  intro l
  rw [Function.update_apply]
  split
  · exact hs
  · exact hx _

theorem unmark_mem {f : Block j → ℝ} (hb : ∀ x, valid x → f x ∈ Set.Icc (0:ℝ) 1)
    {x : Block j} (hx : valid x) {s : ℝ} (hs : 0 < s) :
    unmark f x s ∈ Set.Icc (0:ℝ) 1 :=
  ⟨Finset.expect_nonneg (fun i _ => (hb _ (hx.update hs i)).1),
   Finset.expect_le Finset.univ_nonempty (fun i _ => (hb _ (hx.update hs i)).2)⟩

theorem measurable_unmark {A : Type*} [MeasurableSpace A] {f : Block j → ℝ}
    {x : A → Block j} {s : A → ℝ} (hf : Measurable f) (hx : Measurable x) (hs : Measurable s) :
    Measurable fun a => unmark f (x a) (s a) :=
  expect_measurable fun i => hf.comp (measurable_update hx hs i)

/-- Inserting a reverse observation with normalized score X at a random slot
and forgetting its location gives density avg X on the iid block. -/
theorem unmark_identity (hX : Good μ X) {f : Block j → ℝ} (hf : Measurable f)
    (hb : ∀ x, valid x → f x ∈ Set.Icc (0:ℝ) 1) :
    (∫ t, X t * (∫ u, unmark f (values X u) (X t) ∂iid μ j) ∂μ) =
    ∫ u, avg (values X u) * f (values X u) ∂iid μ j := by
  let A := fun (i : Slot j) (t : Ω) (u : Slot j → Ω) =>
    f (Function.update (values X u) i (X t))
  have hv := measurable_values (j := j) hX.measurable
  have hm (i : Slot j) : Measurable (Function.uncurry (A i)) :=
    hf.comp (measurable_update (hv.comp measurable_snd)
      (hX.measurable.comp measurable_fst) i)
  have hA (i : Slot j) (t : Ω) (u : Slot j → Ω) : A i t u ∈ Set.Icc (0:ℝ) 1 :=
    hb _ ((show valid (values X u) from fun _ => hX.pos _).update (hX.pos t) i)
  have hIA (i : Slot j) (t : Ω) : Integrable (A i t) (iid μ j) :=
    integrable_unit (hf.comp (measurable_update hv measurable_const i)) (hA i t)
  have hIJ (i : Slot j) : Integrable (fun t => X t * (∫ u, A i t u ∂iid μ j)) μ := by
    refine hX.integrable.mul_bdd (hm i).stronglyMeasurable.integral_prod_right.aestronglyMeasurable
      (c := 1) (Eventually.of_forall fun t => ?_)
    have hnorm : ∀ᵐ u ∂iid μ j, ‖A i t u‖ ≤ 1 :=
      Eventually.of_forall fun u => (Real.norm_of_nonneg (hA i t u).1).trans_le (hA i t u).2
    simpa using norm_integral_le_of_norm_le_const hnorm
  have hF (i : Slot j) : Integrable (fun u => values X u i * f (values X u)) (iid μ j) := by
    refine (integrable_comp_eval (μ := fun _ : Slot j => μ) (i := i)
      hX.integrable).mul_bdd (hf.comp hv).aestronglyMeasurable
      (c := 1) (Eventually.of_forall fun u => ?_)
    have h := hb (values X u) (fun _ => hX.pos _)
    exact (Real.norm_of_nonneg h.1).trans_le h.2
  have he (t : Ω) : (∫ u, unmark f (values X u) (X t) ∂iid μ j) =
      𝔼 i, ∫ u, A i t u ∂iid μ j := integral_expect (fun i => hIA i t)
  simp only [he,Finset.mul_expect,avg,Finset.expect_mul]
  rw [integral_expect hIJ,integral_expect hF]
  exact Finset.expect_congr rfl fun i _ => insert_fixed_integral hX i hf hb

theorem inserted_accept_mem (hk : 0 < k) {x : Block j} (hx : valid x) {s : ℝ} (hs : 0 < s) :
    unmark (acceptOrbit k) x s ∈ Set.Icc (0:ℝ) 1 :=
  unmark_mem (fun _ hv => acceptOrbit_mem hk hv) hx hs

theorem turn_integral (μ : Measure Ω) [IsProbabilityMeasure μ] (hX : Measurable X)
    {f : Block j → ℝ} (hf : Measurable f) (σ : Orientation j) :
    (∫ u, f (turn σ (values X u)) ∂iid μ j) = ∫ u, f (values X u) ∂iid μ j :=
  reindex_integral (turn_law μ σ) (hf.comp (measurable_values hX))

/-- Claim 1. The normalized density of the unmarked proposal is invariant
under every orientation, even if some of the entries coincide. -/
theorem fair_integral (μ : Measure Ω) [IsProbabilityMeasure μ] (hX : Measurable X)
    {f : Block j → ℝ} (hf : Measurable f) (σ : Orientation j) :
    (∫ u, avg (values X u) * f (turn σ (values X u)) ∂iid μ j) =
      ∫ u, avg (values X u) * f (values X u) ∂iid μ j := by
  simpa only [Pi.mul_apply, avg_turn] using
    turn_integral μ hX (avg_measurable.mul hf) σ

theorem rho_bound (k : ℕ) (x : Block j) : rho k x ≤ Fintype.card (Orientation j) := by
  let e : Orientation j := fun _ => false
  have hz : turn e x = x := by
    cases j with
    | zero => rfl
    | succ j =>
      ext i
      obtain ⟨l,rfl⟩ := (pairing j).surjective i
      cases l <;> simp [turn,turnPerm,e,perm_apply,flipIndex]
  have hsum := rho_mean k x
  rw [Fintype.expect_eq_sum_div_card, div_eq_iff (by positivity), one_mul] at hsum
  have hle := Finset.single_le_sum (f := fun σ => rho k (turn σ x))
    (fun σ _ => (rho_pos _ _).le) (Finset.mem_univ e)
  rw [hz, hsum] at hle
  exact hle

/-- Claim 2. Averaging the redraw over the successful unmarked input
is exactly the density change by ρ against the original iid array. -/
theorem redraw_integral (hX : Good μ X) (k : ℕ) {f : Block j → ℝ} (hf : Measurable f)
    (hb : ∀ x, valid x → f x ∈ Set.Icc (0:ℝ) 1) :
    (∫ u, avg (values X u) *
      (𝔼 σ : Orientation j, rho k (turn σ (values X u)) * f (turn σ (values X u))) ∂iid μ j) =
    ∫ u, avg (values X u) * (rho k (values X u) * f (values X u)) ∂iid μ j := by
  let F := fun σ : Orientation j => fun u : Slot j → Ω =>
    avg (values X u) * (rho k (turn σ (values X u)) * f (turn σ (values X u)))
  have hi (σ : Orientation j) : Integrable (F σ) (iid μ j) := by
    have h := (turn_measurable σ).comp (measurable_values hX.measurable)
    have hm := ((rho_measurable (k := k)).mul hf).comp h
    refine (integrable_block_avg hX.integrable j).mul_bdd
      hm.aestronglyMeasurable (c := (Fintype.card (Orientation j) : ℝ))
      (Eventually.of_forall fun u => ?_)
    have hv := (show valid (values X u) from fun _ => hX.pos _).turn' σ
    change ‖rho k _ * f (turn σ (values X u))‖ ≤ _
    rw [Real.norm_of_nonneg (mul_nonneg (rho_pos _ _).le (hb _ hv).1)]
    exact (mul_le_of_le_one_right (rho_pos _ _).le (hb _ hv).2).trans (rho_bound _ _)
  simp only [Finset.mul_expect]
  rw [integral_expect hi]
  refine Eq.trans ?_ (Fintype.expect_const (ι := Orientation j) _)
  exact Finset.expect_congr rfl fun σ _ =>
    fair_integral μ hX.measurable (rho_measurable.mul hf) σ

/-- Conditional acceptance given the state. The left hand side uses a single
reverse input followed by a fresh block and the finite mark/orientation rule. -/
theorem level_identity (hX : Good μ X) (hk : 0 < k) (j : ℕ) :
    (∫ t, X t * (∫ u, unmark (acceptOrbit k) (values X u) (X t) ∂iid μ j) ∂μ) =
      incrementMean μ X j / weight k j := by
  rw [unmark_identity hX acceptOrbit_measurable (fun _ hv => acceptOrbit_mem hk hv)]
  have hv (u : Slot j → Ω) := orbit_identity hk (show valid (values X u) from fun _ => hX.pos _)
  simp_rw [hv]
  rw [integral_div]
  have hi (σ : Orientation j) :
      Integrable (fun u => increment (turn σ (values X u))) (iid μ j) :=
    integrable_unit
      (increment_measurable.comp ((turn_measurable σ).comp (measurable_values hX.measurable)))
      (fun _ => increment_mem _)
  rw [integral_expect hi]
  congr 1
  refine Eq.trans ?_ (Fintype.expect_const (ι := Orientation j) _)
  exact Finset.expect_congr rfl fun σ _ => turn_integral μ hX.measurable increment_measurable σ

end GaussianTilts.Allocation
