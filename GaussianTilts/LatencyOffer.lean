module

public import GaussianTilts.LatencyTrial

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Latency

/-! Disintegrating at a fixed proposed coarse label and a fixed
array of fine estimates. Selection at a vertex is checked on the
reconstructed point and the same array. -/

theorem prod_integral3 {A B C : Type} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    {μ : Measure A} {ν : Measure B} {η : Measure C} [SFinite ν] [SFinite η]
    {u : A × B × C → ℝ≥0∞} (hu : Measurable u) :
    (∫⁻ p, u p ∂μ.prod (ν.prod η)) =
      ∫⁻ a, ∫⁻ b, ∫⁻ c, u (a,b,c) ∂η ∂ν ∂μ := by
  rw [lintegral_prod _ hu.aemeasurable]
  refine lintegral_congr fun a => ?_
  exact lintegral_prod _ (hu.comp (measurable_const.prodMk measurable_id)).aemeasurable

theorem prod_integral5 {A B C D F : Type} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace D] [MeasurableSpace F]
    {μ : Measure A} {ν : Measure B} {η : Measure C} {ξ : Measure D} {ρ : Measure F}
    [SFinite ν] [SFinite η] [SFinite ξ] [SFinite ρ]
    {u : A × B × C × D × F → ℝ≥0∞} (hu : Measurable u) :
    (∫⁻ p, u p ∂μ.prod (ν.prod (η.prod (ξ.prod ρ)))) =
      ∫⁻ a, ∫⁻ b, ∫⁻ c, ∫⁻ d, ∫⁻ e, u (a,b,c,d,e) ∂ρ ∂ξ ∂η ∂ν ∂μ := by
  rw [prod_integral3 hu]
  refine lintegral_congr fun a => lintegral_congr fun b => ?_
  exact prod_integral3 (u:=fun q => u (a,b,q))
    (hu.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)))

theorem Lot.price_eq (l : Lot) : ENNReal.ofReal l.price * ENNReal.ofReal ((l.N:ℝ)⁻¹) =
    ENNReal.ofReal l.offer := by
  have h : 0 ≤ l.price := (mul_pos (chance_pos l.k) (chance_pos l.j)).le
  rw [← ENNReal.ofReal_mul h,← div_eq_mul_inv]
  rfl

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] {g H : E → ℝ}
  {D : E → Prop}

attribute [local irreducible] proposed chosen weight pass verdict keep result award

theorem weight_pick_m (l : Lot) (hg : Measurable g) :
    Measurable (fun p : E × Grid l E => weight l (chosen l g p.1 p.2) g p.1) := by
  have a : Measurable (fun p : Fin l.N × E => weight l p.1 g p.2) :=
    measurable_from_prod_countable_right fun i => weight_m l i hg
  have m := chosen_m l hg
  unfold Function.uncurry at m
  simpa only [Function.comp_def] using a.comp (m.prodMk measurable_fst)

theorem offer_exact (l : Lot) (hg : Measurable g) (hH : Measurable H)
    (hD : MeasurableSet {z | D z}) (hcap : ∀ z, D z → H z ≤ l.k)
    (a : Grid l E) :
    ENNReal.ofReal l.price *
      (∫⁻ i, ∫⁻ V, ∫⁻ u, ∫⁻ b,
        flag ((D (proposed l i g V u) ∧ chosen l g (proposed l i g V u) a = i) ∧
          award l i g H V u b) ∂volume ∂seedLaw ∂stdGaussian (Cloud l E) ∂slotLaw l) =
    ∫⁻ z, flag (D z) * ENNReal.ofReal (exp (H z)) * weight l (chosen l g z a) g z ∂stdGaussian E := by
  let P := fun (i : Fin l.N) (z : E) => D z ∧ chosen l g z a = i
  let T := fun (i : Fin l.N) (z : E) =>
    flag (P i z) * ENNReal.ofReal (exp (H z)) * weight l i g z
  have hp (i : Fin l.N) : MeasurableSet {z | P i z} :=
    hD.inter (((chosen_m l hg).comp (measurable_id.prodMk measurable_const))
      (measurableSet_singleton i))
  have ht (i : Fin l.N) : Measurable (T i) :=
    ((flag_m (hp i)).mul hH.exp.ennreal_ofReal).mul (weight_m l i hg)
  rw [slot_integral,Finset.mul_sum]
  refine Eq.trans (b := ∑ i, ∫⁻ z, T i z ∂stdGaussian E) ?_ ?_
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_assoc,Lot.price_eq]
    exact lift_exact l i hg hH (P i) (hp i) (fun z h => hcap z h.1)
  rw [← integral_sum ht]
  refine lintegral_congr fun z => ?_
  rw [Finset.sum_eq_single (chosen l g z a)]
  · simp only [T,P,and_true]
  · intro i _ hi
    simp [T,P,hi.symm,flag]
  · simp

theorem winning_weight (l : Lot) (hg : Measurable g) (z : E) :
    (∫⁻ a, weight l (chosen l g z a) g z ∂fineLaw E l) =
      ∫⁻ u, flag (verdict l g z u = true) ∂seedLaw := by
  have hm : MeasurableSet {a | pass l g z a} := by
    have hm := (pass_m l hg).preimage ((measurable_const (a:=z)).prodMk
      (measurable_id : Measurable (id : Aux E l → Aux E l)))
    simpa only [Set.preimage_ofPred_eq,id_eq] using hm
  simp_rw [verdict_iff]
  rw [← lintegral_map (flag_m hm) (Program.decode_measurable _),
    (Program.decode_law _).map_eq,auxLaw,prod_integral3 (flag_m hm)]
  unfold weight pass
  rfl

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem gate_bound (s B : ℝ) (l : Lot) (g : E → ℝ) {G z : E}
    (h : gate s B l g G z) : height s g z ≤ (l.k:ℝ) := by
  rw [← h.2]
  exact Nat.le_ceil _

set_option maxHeartbeats 600000 in
theorem fixed_exact (s B : ℝ) (l : Lot) (hg : Measurable g) (G : E)
    {T : Set E} (hT : MeasurableSet T) :
    ENNReal.ofReal l.price *
      (∫⁻ u, flag (ok s B g (l,G,u) ∧ out g (l,G,u) ∈ T) ∂seedLaw) =
      ∫⁻ z, flag (gate s B l g G z ∧ z ∈ T) * ENNReal.ofReal (exp (height s g z)) *
        (∫⁻ u, flag (verdict l g z u = true) ∂seedLaw) ∂stdGaussian E := by
  let D (z : E) := gate s B l g G z ∧ z ∈ T
  let K (a : BackAux E l) := keep s B l g G a ∧ result l g a ∈ T
  have hd : MeasurableSet {z | D z} :=
    ((gate_m s B l hg).preimage (measurable_id.prodMk measurable_const)).inter
      ((measurable_id : Measurable (id : E → E)) hT)
  have hk : MeasurableSet {a | K a} :=
    ((keep_m s B l hg).preimage (measurable_const.prodMk measurable_id)).inter
      ((result_m l hg) hT)
  have hH : Measurable (height s g) := measurable_const.mul hg
  have hm : Measurable (fun p : Grid l E × E =>
      flag (D p.2) * ENNReal.ofReal (exp (height s g p.2)) * weight l (chosen l g p.2 p.1) g p.2) :=
    (((flag_m hd).comp measurable_snd).mul (hH.exp.ennreal_ofReal.comp measurable_snd)).mul
      ((weight_pick_m l hg).comp measurable_swap)
  unfold ok out
  change ENNReal.ofReal l.price *
      (∫⁻ u, flag (K (Program.decode (backAuxLaw E l) u)) ∂seedLaw) = _
  rw [← lintegral_map (flag_m hk) (Program.decode_measurable _),
    (Program.decode_law _).map_eq, backAuxLaw, prod_integral5 (flag_m hk),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine Eq.trans (b := ∫⁻ a, ∫⁻ z, flag (D z) * ENNReal.ofReal (exp (height s g z)) *
    weight l (chosen l g z a) g z ∂stdGaussian E ∂fineLaw E l) ?_ ?_
  · refine lintegral_congr fun a => ?_
    rw [← offer_exact l hg hH hd (fun z h => gate_bound s B l g h.1)]
    refine congrArg (_ * ·) (lintegral_congr fun i => lintegral_congr fun V =>
      lintegral_congr fun u => lintegral_congr fun b => ?_)
    apply congrArg flag
    simp only [K,D,keep,result]
    apply propext
    tauto
  rw [lintegral_lintegral_swap hm.aemeasurable]
  refine lintegral_congr fun z => ?_
  have hf : flag (D z) * ENNReal.ofReal (exp (height s g z)) ≠ ⊤ :=
    ENNReal.mul_ne_top (ne_of_lt ((flag_le _).trans_lt ENNReal.one_lt_top)) ENNReal.ofReal_ne_top
  rw [lintegral_const_mul' _ _ hf, winning_weight l hg]

end GaussianTilts.Latency
