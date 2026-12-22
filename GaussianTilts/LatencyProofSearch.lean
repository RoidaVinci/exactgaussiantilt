module

public import GaussianTilts.LatencySearch

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Latency

open Paper (E Search Lip)
open Paper.Search (H base Record seed)
open Program (decode decode_law decode_measurable)

variable {d : ℕ} {f : E d → ℝ} {L B : ℝ}

theorem failure (hL : 0 ≤ L) (hf : Lip L f) (hB : 100000000000000000 ≤ B)
    {z : E d × E d} (hz : z ∈ Search.high L B f) (j : ℕ) :
    Search.p (Y L f) z j ≤ exp (-(rate * (⌈H f z⌉₊ / (max 1 L)^2) * (j+1:ℝ)^6)) := by
  let x := WithLp.toLp 2 z
  have hx := (high_eq L B f x).mpr hz
  have h := record_bound (normalize_lip hL hf) (center hL hf) (le_max_left 1 L) hB hx j
  have hm : MeasurableSet {t | record (max 1 L) (normalized L f) x t = (j,false)} :=
    ((record_m _ (normalize_lip hL hf).continuous.measurable).comp
      ((measurable_const (a:=x)).prodMk measurable_id)) (measurableSet_singleton _)
  rw [← (decode_law _).measureReal_preimage hm.nullMeasurableSet] at h
  unfold burden tag at h
  simp only [height_eq,x] at h
  exact h

theorem probability_eq (hL : 0 ≤ L) (hf : Lip L f) (z : E d × E d) :
    Search.q (Y L f) z = probability (max 1 L) (normalized L f) (WithLp.toLp 2 z) := by
  have hm : MeasurableSet {t | (record (max 1 L) (normalized L f) (WithLp.toLp 2 z) t).2 = true} :=
    ((record_m _ (normalize_lip hL hf).continuous.measurable).comp
      ((measurable_const (a:=WithLp.toLp 2 z)).prodMk measurable_id)).snd (measurableSet_singleton true)
  exact (decode_law _).measureReal_preimage hm.nullMeasurableSet

theorem charge_moment (d : ℕ) :
    (∫⁻ u, ENNReal.ofReal (exp (speed*work d u)) ∂seed) ≤ 4 := by
  have hm : Measurable (fun t : Back (Double d) => ENNReal.ofReal (exp (speed*t.1.charge))) :=
    (measurable_of_countable (fun l : Lot => ENNReal.ofReal (exp (speed*l.charge)))).comp measurable_fst
  have h := (decode_law (backLaw (Double d))).lintegral_comp hm
  exact h.trans_le (reverse_moment.trans (le_of_eq (by norm_num)))

attribute [local irreducible] record verdict probability
set_option maxHeartbeats 600000 in
theorem search_levels (hL : 0 ≤ L) (hf : Lip L f) (hB : 100000000000000000 ≤ B) :
    (∫⁻ z, (Search.high L B f).indicator
      (fun z => ∫⁻ u, ENNReal.ofReal (exp ((Y L f z u).1:ℝ)) ∂seed) z ∂base d) ≤ 4 := by
  let D := {x | high (max 1 L) B (normalized L f x)}
  let V := fun x t => ENNReal.ofReal (exp ((record (max 1 L) (normalized L f) x t).1:ℝ))
  have hg := (normalize_lip hL hf).continuous.measurable
  have hd : MeasurableSet D := measurableSet_lt measurable_const (measurable_const.mul hg)
  have hv : Measurable (Function.uncurry V) :=
    (measurable_of_countable (fun p : ℕ × Bool => ENNReal.ofReal (exp (p.1:ℝ)))).comp
      (record_m _ hg)
  have hm : Measurable (D.indicator (fun x => ∫⁻ t, V x t ∂frontLaw (Double d))) :=
    hv.lintegral_prod_right'.indicator hd
  refine le_trans ?_ ((record_moment (normalize_lip hL hf) (le_max_left 1 L) hB).trans
    (le_of_eq (by norm_num)))
  refine le_of_eq (Eq.trans ?_ ((pair_transfer d).lintegral_comp hm))
  refine lintegral_congr fun z => ?_
  have e : WithLp.toLp 2 z ∈ D ↔ z ∈ Search.high L B f := high_eq L B f (WithLp.toLp 2 z)
  by_cases h : z ∈ Search.high L B f
  · rw [indicator_of_mem h,indicator_of_mem (e.mpr h)]
    have hv' : Measurable (V (WithLp.toLp 2 z)) := hv.comp ((measurable_const
      (a:=WithLp.toLp 2 z)).prodMk (measurable_id : Measurable (id : Front (Double d) → _)))
    exact (decode_law _).lintegral_comp hv'
  rw [indicator_of_notMem h,indicator_of_notMem (mt e.mp h)]

theorem search_law (hL : 0 ≤ L) (hf : Lip L f) (B : ℝ) {T : Set (E d × E d)}
    (hT : MeasurableSet T) :
    seed {u | (R L B f u).2 = true ∧ (R L B f u).1 ∈ T} =
      ∫⁻ z in Search.high L B f ∩ T, ENNReal.ofReal (exp (H f z) * Search.q (Y L f) z) ∂base d := by
  let g := normalized L f
  let s := max 1 L
  let U := (WithLp.ofLp (p:=2)) ⁻¹' T
  have hg : Measurable g := (normalize_lip hL hf).continuous.measurable
  have hu : MeasurableSet U := (WithLp.prod_continuous_ofLp 2 _ _).measurable hT
  have ha : MeasurableSet {t | ok s B g t ∧ out g t ∈ U} := (ok_m s B hg).inter ((out_m hg) hu)
  have he : {u | (R L B f u).2 = true ∧ (R L B f u).1 ∈ T} =
      backSeed d ⁻¹' {t | ok s B g t ∧ out g t ∈ U} := by
    ext u
    simp [R, release, Code.answer,U, s, g]
  rw [he, backSeed, Search.seed, (decode_law (backLaw (Double d))).measure_preimage ha.nullMeasurableSet, reverse_law _ _ hg hu]
  have hm : MeasurableSet {x | high s B (g x) ∧ x ∈ U} :=
    (measurableSet_lt measurable_const (measurable_const.mul hg)).inter hu
  have hH : Measurable (height s g) := measurable_const.mul hg
  have hi : Measurable (Search.H f) := by
    have eh : Search.H f = height s g ∘ WithLp.toLp 2 := funext fun z =>
      (height_eq L f (WithLp.toLp 2 z)).symm
    rw [eh]
    exact hH.comp (pair_transfer d).measurable
  have hd : MeasurableSet (Search.high L B f ∩ T) :=
    (measurableSet_lt measurable_const hi).inter hT
  have hF : Measurable (fun z => flag (high s B (g z) ∧ z ∈ U) *
      ENNReal.ofReal (exp (height s g z)) * ENNReal.ofReal (probability s g z)) :=
    ((flag_m hm).mul hH.exp.ennreal_ofReal).mul (probability_m s hg).ennreal_ofReal
  rw [← (pair_transfer d).lintegral_comp hF, ← lintegral_indicator hd]
  refine lintegral_congr fun z => ?_
  have hx : (high s B (g (WithLp.toLp 2 z)) ∧ WithLp.toLp 2 z ∈ U) ↔
      z ∈ Search.high L B f ∩ T := and_congr (high_eq L B f (WithLp.toLp 2 z)) Iff.rfl
  have hb : height s g (WithLp.toLp 2 z) = H f z := height_eq _ _ _
  by_cases hz : z ∈ Search.high L B f ∩ T
  · rw [flag_yes (hx.mpr hz),one_mul,hb,indicator_of_mem hz, probability_eq hL hf,
      ENNReal.ofReal_mul (exp_pos _).le]
  rw [flag_no (mt hx.mp hz),zero_mul,zero_mul,indicator_of_notMem hz]

end GaussianTilts.Latency
