module

public import GaussianTilts.LatencySigns
public import GaussianTilts.LatencyTail
public import GaussianTilts.ProgramSeed

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Latency

open Local (Signs fair)
open Program (decode decode_law decode_measurable)

abbrev Aux (E : Type) (l : Lot) := Grid l E × Signs l.m × Cloud l E

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] {g : E → ℝ}

def auxLaw (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (l : Lot) : Measure (Aux E l) :=
  (fineLaw E l).prod ((fair l.m).prod (stdGaussian (Cloud l E)))

instance (l : Lot) : IsProbabilityMeasure (auxLaw E l) := by unfold auxLaw; infer_instance

def pass (l : Lot) (g : E → ℝ) (z : E) (a : Aux E l) : Prop :=
  accepts l a.2.1 (replies l (chosen l g z a.1) g z a.2.1 a.2.2)

theorem replies_m (l : Lot) (hg : Measurable g) :
    Measurable (fun p : (Fin l.N × Local.Signs l.m) × (Cloud l E × E) =>
      replies l p.1.1 g p.2.2 p.1.2 p.2.1) := by
  refine measurable_from_prod_countable_right fun p => ?_
  exact (queries_m l p.1 hg).comp (Local.continuous_reconstruct (mode l p.1 p.2)).measurable

set_option maxHeartbeats 500000 in
theorem pass_m (l : Lot) (hg : Measurable g) :
    MeasurableSet {p : E × Aux E l | pass l g p.1 p.2} := by
  have m₁ : Measurable (fun p : E × Aux E l => chosen l g p.1 p.2.1) :=
    (chosen_m l hg).comp (measurable_fst.prodMk measurable_snd.fst)
  have m₂ : Measurable (fun p : E × Aux E l =>
      ((chosen l g p.1 p.2.1,p.2.2.1),(p.2.2.2,p.1))) :=
    (m₁.prodMk measurable_snd.snd.fst).prodMk (measurable_snd.snd.snd.prodMk measurable_fst)
  have hr := (replies_m l hg).comp m₂
  exact measurableSet_le measurable_const
    ((ratio_m l).comp (measurable_snd.snd.fst.prodMk hr))

theorem aux_bound (l : Lot) (hg : LipschitzWith 1 g) {z : E} (hz : 0 < g z)
    (hc : coarseGood l g z) :
    (auxLaw E l).real {a | ¬ pass l g z a} ≤
      2*((l.N:ℝ)+1)*exp (-(l.N:ℝ)*exponent l (g z)) + 32*exp (-exponent l (g z)) := by
  let D := {a | ¬ pass l g z a}
  have hd : MeasurableSet D :=
    ((pass_m l hg.continuous.measurable).preimage
      (measurable_const (a:=z) |>.prodMk measurable_id)).compl
  have hm : MeasurableSet {G | ¬ good l g z (chosen l g z G)} :=
    (MeasurableSet.of_discrete (s := {i | ¬ good l g z i})).preimage
      ((chosen_m l hg.continuous.measurable).comp (measurable_const.prodMk measurable_id))
  refine slices hm hd (bad_fine l hg hz hc) (by positivity) ?_
  intro G hG
  have hi : good l g z (chosen l g z G) := of_not_not hG
  refine prod_le (hd.preimage (measurable_const.prodMk measurable_id)) (by positivity) ?_
  intro s
  exact bad_cloud l hg hz hi s

instance aux_standard (l : Lot) : StandardBorelSpace (Aux E l) :=
  by
    have : StandardBorelSpace (Cloud l E) := inferInstance
    have : StandardBorelSpace (Signs l.m × Cloud l E) := inferInstance
    have : StandardBorelSpace (Grid l E) := inferInstance
    unfold Aux
    infer_instance

open scoped Classical in
/-- A single fresh seed supplies the independent fine-grid estimates,
the fair signs, and the Gaussian columns for a given label. -/
def verdict (l : Lot) (g : E → ℝ) (z : E) (u : ℝ) :=
  if pass l g z (decode (auxLaw E l) u) then true else false

theorem verdict_iff (l : Lot) (z : E) (u : ℝ) :
    verdict l g z u = true ↔ pass l g z (decode (auxLaw E l) u) := by simp [verdict]

set_option maxHeartbeats 550000 in
theorem verdict_m (l : Lot) (hg : Measurable g) :
    Measurable (fun p : E × ℝ => verdict l g p.1 p.2) := by
  classical
  unfold verdict
  refine Measurable.ite ?_ measurable_const measurable_const
  have hd : Measurable (fun p : E × ℝ => (p.1, decode (auxLaw E l) p.2)) :=
    measurable_fst.prodMk ((decode_measurable (auxLaw E l)).comp measurable_snd)
  have hh := (pass_m l hg).preimage hd
  simpa only [Set.preimage_ofPred_eq] using hh

theorem verdict_bound (l : Lot) (hg : LipschitzWith 1 g) {z : E} (hz : 0 < g z)
    (hc : coarseGood l g z) :
    seedLaw.real {u | verdict l g z u = false} ≤
      2*((l.N:ℝ)+1)*exp (-(l.N:ℝ)*exponent l (g z)) + 32*exp (-exponent l (g z)) := by
  have hd : MeasurableSet {a | ¬ pass l g z a} :=
    ((pass_m l hg.continuous.measurable).preimage
      (measurable_const (a:=z) |>.prodMk measurable_id)).compl
  have he : {u | verdict l g z u = false} =
      decode (auxLaw E l) ⁻¹' {a | ¬pass l g z a} := by
    ext u
    simp [verdict]
  rw [he, (decode_law (auxLaw E l)).measureReal_preimage hd.nullMeasurableSet]
  exact aux_bound l hg hz hc

theorem failure_bound (l : Lot) (hg : LipschitzWith 1 g) (hc : (∫ G, g G ∂stdGaussian E) = 0)
    {s : ℝ} (hs : 1 ≤ s) {z : E} (hz : 0 < g z) (hw : 1 ≤ 2*s*g z)
    (hk : l.k = ⌈2*s*g z⌉₊) (hb : 100000000000000000*s^2 ≤ (l.k:ℝ)) :
    ((stdGaussian E).prod seedLaw).real
      {p | first g z p.1 = l.j ∧ verdict l g z p.2 = false} ≤ exp (-burden l s) := by
  refine le_trans ?_ (absorb l (burden_ge l hs hb) (exponent_ge l hs hw hk))
  by_cases h : coarseGood l g z
  · have a : {p : E × ℝ | first g z p.1 = l.j ∧ verdict l g z p.2 = false} ⊆
        Prod.snd ⁻¹' {u | verdict l g z u = false} := fun _ hp => hp.2
    have hm : MeasurableSet {u | verdict l g z u = false} :=
      ((verdict_m l hg.continuous.measurable).comp
        (measurable_const.prodMk measurable_id)) (measurableSet_singleton false)
    refine (measureReal_mono a).trans ?_
    rw [measurePreserving_snd.measureReal_preimage hm.nullMeasurableSet]
    linarith [verdict_bound l hg hz h, exp_pos (-exponent l (g z))]
  · have a : {p : E × ℝ | first g z p.1 = l.j ∧ verdict l g z p.2 = false} ⊆
        Prod.fst ⁻¹' {G | first g z G = l.j} := fun _ hp => hp.1
    have hm : MeasurableSet {G | first g z G = l.j} :=
      ((first_m hg.continuous.measurable).comp
        (measurable_const.prodMk measurable_id)) (measurableSet_singleton l.j)
    refine (measureReal_mono a).trans ?_
    rw [measurePreserving_fst.measureReal_preimage hm.nullMeasurableSet]
    refine (bad_coarse l hg hc hz h).trans ?_
    linarith [exp_pos (-exponent l (g z)), show 0 ≤
      2*((l.N:ℝ)+1)*exp (-(l.N:ℝ)*exponent l (g z)) by positivity]

end GaussianTilts.Latency
