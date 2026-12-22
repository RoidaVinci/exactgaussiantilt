module

public import GaussianTilts.Minimax

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts

/-! Shared-randomness lower bounds for sampling and normalizer estimation. -/

variable {d : ℕ} {V : Type*} [MeasurableSpace V] {ν : Measure V} [IsProbabilityMeasure ν]
  {Y : Type} [MeasurableSpace Y] {L ε p q τ α : ℝ}
  {A : V → Set (Space d)}

abbrev zeroOracle (d : ℕ) := fun _ : Space d => (0:ℝ)

def hits (P : Policy d Y) (A : V → Set (Space d)) : Set (ℝ × V) :=
  {z | ∃ i < P.count (zeroOracle d) z.1, P.probe (zeroOracle d) z.1 i ∈ A z.2}

theorem hits_measurable (P : Policy d Y)
    (hA : MeasurableSet {z : V × Space d | z.2 ∈ A z.1}) : MeasurableSet (hits P A) := by
  unfold hits
  rw [Set.ofPred_exists]
  refine MeasurableSet.iUnion fun i => ?_
  have h₁ : MeasurableSet {z : ℝ × V | i < P.count (zeroOracle d) z.1} :=
    measurableSet_lt (measurable_const (a := i))
      ((P.count_measurable (f := zeroOracle d) measurable_const).comp measurable_fst)
  have h₂ : MeasurableSet {z : ℝ × V | P.probe (zeroOracle d) z.1 i ∈ A z.2} :=
    hA.preimage (measurable_snd.prodMk
      ((P.probe_measurable (f := zeroOracle d) measurable_const i).comp measurable_fst))
  exact h₁.inter h₂

omit [MeasurableSpace V] in
theorem agree_until_hit (P : Policy d Y) {t : ℝ} {v : V} {g : Space d → ℝ}
    (ht : P.Terminates (zeroOracle d) t) (hh : (t,v) ∉ hits P A)
    (hz : ∀ x, x ∉ A v → g x = 0) :
    P.out g t = P.out (zeroOracle d) t := by
  refine (P.indistinguishable ht (g := g) ?_).2.2
  intro i hi
  exact (hz _ (fun hx => hh ⟨i,hi,hx⟩)).symm

omit [IsProbabilityMeasure ν] in
theorem hits_section_le (P : Policy d Y)
    (hq : ∀ x, ν {v | x ∈ A v} ≤ ENNReal.ofReal q) (t : ℝ) :
    ν (Prod.mk t ⁻¹' hits P A) ≤ P.count (zeroOracle d) t * ENNReal.ofReal q := by
  let n := P.count (zeroOracle d) t
  let E : ℕ → Set V := fun i => {v | P.probe (zeroOracle d) t i ∈ A v}
  have hs : Prod.mk t ⁻¹' hits P A = ⋃ i ∈ Finset.range n, E i := by
    ext v
    simp [hits, n, E]
  rw [hs]
  refine (measure_biUnion_finset_le _ _).trans ?_
  simpa [n] using (Finset.sum_le_sum (s := Finset.range n) (f := fun i => ν (E i))
    (g := fun _ => ENNReal.ofReal q) (fun i _ => hq _))

/-- Fubini is applied only to the reference run. No measurability in the hidden
parameter is needed for the runs with different oracles. -/
theorem averaged_hits (P : Policy d Y)
    (hA : MeasurableSet {z : V × Space d | z.2 ∈ A z.1})
    (hq : ∀ x, ν {v | x ∈ A v} ≤ ENNReal.ofReal q) :
    (seedLaw.prod ν) (hits P A) ≤ P.cost 1 (zeroOracle d) * ENNReal.ofReal q := by
  rw [Measure.prod_apply (hits_measurable P hA), P.cost_one _ measurable_const, ← lintegral_mul_const _]
  · exact lintegral_mono (hits_section_le P hq)
  · exact (measurable_of_countable (fun n : ℕ => (n : ℝ≥0∞))).comp
      (P.count_measurable (f := zeroOracle d) measurable_const)

theorem lower_by_sections {E : Set (ℝ × V)} (hE : MeasurableSet E)
    (h : ∀ᵐ v ∂ν, ENNReal.ofReal p ≤ seedLaw ((fun t => (t,v)) ⁻¹' E)) :
    ENNReal.ofReal p ≤ (seedLaw.prod ν) E := by
  rw [Measure.prod_apply_symm hE]
  simpa using (lintegral_mono_ae h)

theorem hidden_sampler (P : Sampler d) (hP : Accurate P L ε)
    (hA : MeasurableSet {z : V × Space d | z.2 ∈ A z.1})
    (hq : ∀ x, ν {v | x ∈ A v} ≤ ENNReal.ofReal q)
    (hg : ∀ᵐ v ∂ν, ∃ g, IsInput L g ∧ (∀ x, x ∉ A v → g x = 0) ∧
      p ≤ (target g).real (A v)) :
    ENNReal.ofReal (p - ε) ≤ (P.cost 1 (zeroOracle d) + 1) * ENNReal.ofReal q := by
  let F : Set (ℝ × V) := {z | P.out (zeroOracle d) z.1 ∈ A z.2}
  have hF : MeasurableSet F :=
    hA.preimage (measurable_snd.prodMk ((P.out_measurable measurable_const).comp measurable_fst))
  have hFq : (seedLaw.prod ν) F ≤ ENNReal.ofReal q := by
    rw [Measure.prod_apply hF]
    have hb := lintegral_mono (μ := seedLaw) (f := fun t => ν (Prod.mk t ⁻¹' F))
      (g := fun _ => ENNReal.ofReal q) (fun t => hq (P.out (zeroOracle d) t))
    simpa using hb
  rw [add_mul, one_mul]
  refine le_trans (b := (seedLaw.prod ν) (hits P A ∪ F)) ?_
    ((measure_union_le _ _).trans (add_le_add (averaged_hits P hA hq) hFq))
  refine lower_by_sections ((hits_measurable P hA).union hF) ?_
  filter_upwards [hg] with v hv
  obtain ⟨g, hL, hz, hp⟩ := hv
  have hm : MeasurableSet (A v) := hA.preimage (measurable_const.prodMk measurable_id)
  have htv := (hP g hL).2 (A v) hm
  have hh : p - ε ≤ (seedLaw.map (P.out g)).real (A v) := by linarith [(abs_le.mp htv).1]
  refine (ENNReal.ofReal_le_of_le_toReal hh).trans ?_
  rw [Measure.map_apply (P.out_measurable hL.measurable) hm]
  apply measure_mono_ae
  filter_upwards [(hP _ (input_zero d L)).1] with t ht
  intro ht'
  by_cases hs : (t,v) ∈ hits P A
  · exact Or.inl hs
  · exact Or.inr (show P.out (zeroOracle d) t ∈ A v from
      (agree_until_hit P ht hs hz) ▸ (show P.out g t ∈ A v from ht'))

theorem hidden_sampling_bound {A : V → Set (Space (d+1))}
    (hA : MeasurableSet {z : V × Space (d+1) | z.2 ∈ A z.1})
    (hpos : 0 < q) (hq : ∀ x, ν {v | x ∈ A v} ≤ ENNReal.ofReal q)
    (hg : ∀ᵐ v ∂ν, ∃ g, IsInput L g ∧ (∀ x, x ∉ A v → g x = 0) ∧
      p ≤ (target g).real (A v)) :
    ENNReal.ofReal ((p - ε) / q) ≤ complexity ε 1 L + 1 := by
  rw [← tsub_le_iff_right]
  refine le_iSup_of_le d (le_iInf fun P => le_iInf fun hP => ?_)
  rw [tsub_le_iff_right, ENNReal.ofReal_div_of_pos hpos,
    ENNReal.div_le_iff (by positivity) ENNReal.ofReal_ne_top]
  exact (hidden_sampler P hP hA hq hg).trans
    (mul_le_mul_left (add_le_add (cost_le_worst P (input_zero _ L)) le_rfl) _)

theorem logZ_zero (d : ℕ) : logZ (zeroOracle d) = 0 := by
  simp [logZ, zeroOracle]

theorem joint_success {E F : Set ℝ} (hF : MeasurableSet F)
    (hE' : 1 - α ≤ seedLaw.real E) (hF' : 1 - α ≤ seedLaw.real F) :
    1 - 2*α ≤ seedLaw.real (E ∩ F) := by
  have hle := measureReal_mono (μ := seedLaw) (show E \ F ⊆ Fᶜ from fun _ h => h.2)
  rw [probReal_compl_eq_one_sub hF] at hle
  linarith [measureReal_inter_add_sdiff (μ := seedLaw) (s := E) hF]

theorem hidden_estimator (P : Estimator d) (hP : Estimates P L τ α)
    (hA : MeasurableSet {z : V × Space d | z.2 ∈ A z.1})
    (hq : ∀ x, ν {v | x ∈ A v} ≤ ENNReal.ofReal q)
    (hg : ∀ᵐ v ∂ν, ∃ g, IsInput L g ∧ (∀ x, x ∉ A v → g x = 0) ∧
      2 * τ < logZ g) :
    ENNReal.ofReal (1-2*α) ≤ P.cost 1 (zeroOracle d) * ENNReal.ofReal q := by
  refine le_trans (b := (seedLaw.prod ν) (hits P A)) ?_ (averaged_hits P hA hq)
  refine lower_by_sections (hits_measurable P hA) ?_
  filter_upwards [hg] with v hv
  obtain ⟨g, hL, hz, hZ⟩ := hv
  have hs := joint_success
    (measurableSet_le ((P.out_measurable hL.measurable).sub_const (logZ g)).abs
      measurable_const) (hP _ (input_zero d L)).2 (hP g hL).2
  refine (ENNReal.ofReal_le_of_le_toReal hs).trans (measure_mono_ae ?_)
  filter_upwards [(hP _ (input_zero d L)).1] with t ht
  rintro ⟨ht₀, ht₁⟩
  change |P.out (zeroOracle d) t - logZ (zeroOracle d)| ≤ τ at ht₀
  change |P.out g t - logZ g| ≤ τ at ht₁
  by_contra hh
  rw [logZ_zero] at ht₀
  rw [agree_until_hit P ht (show (t,v) ∉ hits P A from hh) hz] at ht₁
  linarith [(abs_le.mp ht₀).2, (abs_le.mp ht₁).1]

theorem hidden_estimation_bound {A : V → Set (Space (d+1))}
    (hA : MeasurableSet {z : V × Space (d+1) | z.2 ∈ A z.1})
    (hpos : 0 < q) (hq : ∀ x, ν {v | x ∈ A v} ≤ ENNReal.ofReal q)
    (hg : ∀ᵐ v ∂ν, ∃ g, IsInput L g ∧ (∀ x, x ∉ A v → g x = 0) ∧
      2*τ < logZ g) :
    ENNReal.ofReal ((1-2*α) / q) ≤ estimationCost τ α L := by
  refine le_iSup_of_le d (le_iInf fun P => le_iInf fun hP => ?_)
  rw [ENNReal.ofReal_div_of_pos hpos,
    ENNReal.div_le_iff (by positivity) ENNReal.ofReal_ne_top]
  exact (hidden_estimator P hP hA hq hg).trans
    (mul_le_mul_left (cost_le_worst P (input_zero _ L)) _)

end GaussianTilts
