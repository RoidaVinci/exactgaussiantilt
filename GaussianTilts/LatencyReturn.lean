module

public import GaussianTilts.LatencyOffer

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Latency

theorem sum2_integral {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    (f : ℕ → ℕ → Ω → ℝ≥0∞) (hm : ∀ i j, Measurable (f i j)) :
    (∑' i, ∑' j, ∫⁻ w, f i j w ∂μ) = ∫⁻ w, ∑' i, ∑' j, f i j w ∂μ := by
  have ha (i : ℕ) : Measurable (fun w => ∑' j, f i j w) :=
    Measurable.tsum (hm i)
  rw [lintegral_tsum (fun i => (ha i).aemeasurable)]
  exact tsum_congr fun i => (lintegral_tsum (fun j => (hm i j).aemeasurable)).symm

theorem price_recover (v : Lot → ℝ≥0∞) (l : Lot) (D : Prop) :
    (∑' k, ∑' j, flag (D ∧ l = ⟨k,j⟩) * v ⟨k,j⟩) = flag D * v l := by
  rw [tsum_eq_single l.k,tsum_eq_single l.j]
  · simp
  · intro j hj
    have e : l ≠ ⟨l.k,j⟩ := fun h => hj (congrArg Lot.j h.symm)
    simp [flag,e]
  · intro k hk
    refine tsum_eq_zero_iff.mpr fun j => ?_
    have e : l ≠ ⟨k,j⟩ := fun h => hk (congrArg Lot.k h.symm)
    simp [flag,e]

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] {g : E → ℝ}
  {T : Set E}

attribute [local irreducible] verdict label

theorem label_exact (s B : ℝ) (hg : Measurable g) (G : E)
    (hT : MeasurableSet T) :
    (∫⁻ l, ∫⁻ u, flag (ok s B g (l,G,u) ∧ out g (l,G,u) ∈ T) ∂seedLaw ∂lottery) =
      ∫⁻ z, flag (high s B (g z) ∧ z ∈ T) * ENNReal.ofReal (exp (height s g z)) *
        (∫⁻ u, flag (verdict (label s g z G) g z u = true) ∂seedLaw) ∂stdGaussian E := by
  let F (l : Lot) (z : E) := flag (gate s B l g G z ∧ z ∈ T) *
    ENNReal.ofReal (exp (height s g z)) * (∫⁻ u, flag (verdict l g z u = true) ∂seedLaw)
  have hm (l : Lot) : Measurable (F l) := by
    have a : MeasurableSet {z | gate s B l g G z ∧ z ∈ T} :=
      ((gate_m s B l hg).preimage (measurable_id.prodMk measurable_const)).inter hT
    have b : Measurable (fun p : E × ℝ => flag (verdict l g p.1 p.2 = true)) :=
      flag_m ((verdict_m l hg) (measurableSet_singleton true))
    exact ((flag_m a).mul
      (((measurable_const (a:=2*s)).mul hg).exp.ennreal_ofReal)).mul b.lintegral_prod_right'
  rw [lottery_integral]
  refine Eq.trans (b := ∑' k, ∑' j, ∫⁻ z, F ⟨k,j⟩ z ∂stdGaussian E) ?_ ?_
  · exact tsum_congr fun k => tsum_congr fun j => fixed_exact s B ⟨k,j⟩ hg G hT
  rw [sum2_integral (fun k j => F ⟨k,j⟩) (fun k j => hm _)]
  refine lintegral_congr fun z => ?_
  let v := fun l => ENNReal.ofReal (exp (height s g z)) *
    (∫⁻ u, flag (verdict l g z u = true) ∂seedLaw)
  rw [mul_assoc,← price_recover v (label s g z G)]
  refine tsum_congr fun k => tsum_congr fun j => ?_
  unfold F gate v
  rw [mul_assoc, and_right_comm]

def probability (s : ℝ) (g : E → ℝ) (z : E) :=
  (frontLaw E).real {t | (record s g z t).2 = true}

theorem probability_integral (s : ℝ) (hg : Measurable g) (z : E) :
    (∫⁻ G, ∫⁻ u, flag (verdict (label s g z G) g z u = true) ∂seedLaw ∂stdGaussian E) =
      ENNReal.ofReal (probability s g z) := by
  have h : MeasurableSet {t | (record s g z t).2 = true} :=
    ((record_m s hg).comp (measurable_const.prodMk measurable_id)).snd (measurableSet_singleton true)
  rw [probability,ofReal_measureReal,← flag_integral h,frontLaw,
    lintegral_prod _ (flag_m h).aemeasurable]
  rfl

theorem probability_m (s : ℝ) (hg : Measurable g) : Measurable (probability s g) := by
  have h : MeasurableSet {p : E × Front E | (record s g p.1 p.2).2 = true} :=
    (record_m s hg).snd (measurableSet_singleton true)
  have a : Measurable (fun z => ∫⁻ t, flag ((record s g z t).2 = true) ∂frontLaw E) :=
    (flag_m h).lintegral_prod_right'
  have b (z : E) : MeasurableSet {t | (record s g z t).2 = true} :=
    h.preimage (measurable_const.prodMk measurable_id)
  simp_rw [flag_integral (b _)] at a
  exact a.ennreal_toReal

theorem reverse_law (s B : ℝ) (hg : Measurable g) (hT : MeasurableSet T) :
    backLaw E {t | ok s B g t ∧ out g t ∈ T} =
      ∫⁻ z, flag (high s B (g z) ∧ z ∈ T) * ENNReal.ofReal (exp (height s g z)) *
        ENNReal.ofReal (probability s g z) ∂stdGaussian E := by
  let F := fun t : Back E => flag (ok s B g t ∧ out g t ∈ T)
  have hm : MeasurableSet {t | ok s B g t ∧ out g t ∈ T} :=
    (ok_m s B hg).inter ((out_m hg) hT)
  have hf : Measurable F := flag_m hm
  have hv : Measurable (fun p : Lot × E => ∫⁻ u, F (p.1,p.2,u) ∂seedLaw) :=
    (hf.comp (show Measurable (fun p : (Lot × E) × ℝ => (p.1.1,p.1.2,p.2)) by
      fun_prop)).lintegral_prod_right'
  have hd : MeasurableSet {z | high s B (g z) ∧ z ∈ T} :=
    (measurableSet_lt measurable_const (measurable_const.mul hg)).inter hT
  have hu : Measurable (fun p : (E × E) × ℝ =>
      flag (verdict (label s g p.1.2 p.1.1) g p.1.2 p.2 = true)) := by
    have a : Measurable (fun p : (E × E) × ℝ =>
      (record s g p.1.2 (p.1.1,p.2)).2) :=
      ((record_m s hg).comp (measurable_fst.snd.prodMk
        (measurable_fst.fst.prodMk measurable_snd))).snd
    exact flag_m (a (measurableSet_singleton true))
  have hw : Measurable (fun p : E × E =>
      flag (high s B (g p.2) ∧ p.2 ∈ T) * ENNReal.ofReal (exp (height s g p.2)) *
        (∫⁻ u, flag (verdict (label s g p.2 p.1) g p.2 u = true) ∂seedLaw)) :=
    (((flag_m hd).mul (((measurable_const (a:=2*s)).mul hg).exp.ennreal_ofReal)).comp
      measurable_snd).mul hu.lintegral_prod_right'
  rw [← flag_integral hm, backLaw, frontLaw, prod_integral3 hf]
  rw [lintegral_lintegral_swap (f:=fun l G => ∫⁻ u, F (l,G,u) ∂seedLaw) hv.aemeasurable]
  unfold F
  simp_rw [label_exact s B hg _ hT]
  rw [lintegral_lintegral_swap hw.aemeasurable]
  refine lintegral_congr fun z => ?_
  have ha : flag (high s B (g z) ∧ z ∈ T) * ENNReal.ofReal (exp (height s g z)) ≠ ⊤ :=
    ENNReal.mul_ne_top (ne_of_lt ((flag_le _).trans_lt ENNReal.one_lt_top)) ENNReal.ofReal_ne_top
  rw [lintegral_const_mul' _ _ ha,probability_integral s hg]

omit [BorelSpace E] in
theorem reverse_moment :
    (∫⁻ p, ENNReal.ofReal (exp (speed*p.1.charge)) ∂backLaw E) ≤ ENNReal.ofReal 4 := by
  have h : Measurable (fun l : Lot => ENNReal.ofReal (exp (speed*l.charge))) :=
    measurable_of_countable _
  rw [backLaw,← lintegral_map h measurable_fst,measurePreserving_fst.map_eq]
  exact lottery_cost

end GaussianTilts.Latency
