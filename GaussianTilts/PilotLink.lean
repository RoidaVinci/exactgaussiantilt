module

public import GaussianTilts.PilotRandom

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section

namespace GaussianTilts.Pilot

/-! Sequential composition with fresh randomness and a uniform conditional
Lʳ charge. No independence between the query count and its output is required. -/
open Allocation

abbrev pairSeed := seedLaw.prod seedLaw
def pairDecode := Program.decode pairSeed
theorem pairDecode_law : MeasurePreserving pairDecode seedLaw pairSeed := Program.decode_law _
@[fun_prop] theorem pairDecode_m : Measurable pairDecode := pairDecode_law.measurable

variable {d : ℕ} {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y]
  [MeasurableSpace Z] {f : Space d → ℝ} {r C D : ℝ}
  {p : Randomized d X Y} {q : Randomized d (X × Y) Z}

def link (p : Randomized d X Y) (q : Randomized d (X × Y) Z) : Randomized d X Z :=
  (p.pre (fun x : X × ℝ => (x.1,(pairDecode x.2).1)) (by fun_prop)).bind
    (q.pre (fun z => ((z.1.1,z.2),(pairDecode z.1.2).2)) (by fun_prop))

theorem second_cost {c : ℝ × ℝ → ℕ} (hc : Measurable c) (hr : 1 ≤ r)
    (h : ∀ s, queryCost seedLaw (fun t => c (s,t)) r ≤ ENNReal.ofReal D) :
    queryCost pairSeed c r ≤ ENNReal.ofReal D := by
  have hp : 0 < r := by linarith
  rw [← ENNReal.rpow_le_rpow_iff hp, queryCost_pow _ _ hp, queryMoment]
  have hm : Measurable fun z => (c z:ℝ≥0∞)^r :=
    (measurable_of_countable (fun n : ℕ => (n:ℝ≥0∞)^r)).comp hc
  rw [pairSeed,lintegral_prod _ hm.aemeasurable]
  have h' (s : ℝ) := ENNReal.rpow_le_rpow (h s) hp.le
  refine (lintegral_mono (g := fun _ => (ENNReal.ofReal D)^r) fun s => ?_).trans_eq (by simp)
  have hs := h' s
  rw [queryCost_pow _ _ hp] at hs
  exact hs

theorem link_cost {c : ℝ → ℕ} {v : ℝ × ℝ → ℕ} (hc : Measurable c) (hv : Measurable v)
    (hr : 1 ≤ r) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (h₁ : queryCost seedLaw c r ≤ ENNReal.ofReal C)
    (h₂ : ∀ s, queryCost seedLaw (fun t => v (s,t)) r ≤ ENNReal.ofReal D) :
    queryCost seedLaw (fun t => c (pairDecode t).1 + v (pairDecode t)) r ≤
      ENNReal.ofReal (C+D) := by
  have hm : Measurable (fun z : ℝ × ℝ => c z.1 + v z) := (hc.comp measurable_fst).add hv
  refine (queryCost_comp pairDecode_law hm r).trans_le ?_
  rw [ENNReal.ofReal_add hC hD]
  refine (queryCost_add pairSeed (hc.comp measurable_fst) hv hr).trans ?_
  exact add_le_add ((queryCost_comp measurePreserving_fst hc r).trans_le h₁)
    (second_cost hv hr h₂)

namespace Execution

def link (U : Execution p f r C) (V : Execution q f r D) (hr : 1 ≤ r) :
    Execution (Pilot.link p q) f r (C+D) where
  out z := V.out ((z.1,U.value z.1 (pairDecode z.2).1),(pairDecode z.2).2)
  cost z := U.charge z.1 (pairDecode z.2).1 +
    V.cost ((z.1,U.value z.1 (pairDecode z.2).1),(pairDecode z.2).2)
  ready := {z | (z.1,(pairDecode z.2).1) ∈ U.ready ∧
    ((z.1,U.value z.1 (pairDecode z.2).1),(pairDecode z.2).2) ∈ V.ready}
  out_m := by
    have := U.out_m
    have := V.out_m
    unfold value
    fun_prop
  cost_m := by
    have := U.out_m
    have := U.cost_m
    have := V.cost_m
    unfold value charge
    fun_prop
  ready_m := by
    have := U.out_m
    refine MeasurableSet.inter (U.ready_m.preimage ?_) (V.ready_m.preimage ?_)
    · fun_prop
    · unfold value
      fun_prop
  ae_ready x := by
    have h : ∀ᵐ z ∂pairSeed, (x,z.1) ∈ U.ready ∧ ((x,U.value x z.1),z.2) ∈ V.ready := by
      apply (Measure.ae_prod_iff_ae_ae _).mpr
      · filter_upwards [U.ae_ready x] with s hs
        exact (V.ae_ready (x,U.value x s)).mono fun _ ht => ⟨hs,ht⟩
      · refine MeasurableSet.inter (U.ready_m.preimage ?_) (V.ready_m.preimage ?_) <;> fun_prop
    exact pairDecode_law.quasiMeasurePreserving.ae h
  runs z hz := by
    unfold Pilot.link
    refine Program.Runs.bind (y := U.value z.1 (pairDecode z.2).1) ?_ ?_
    · exact U.runs _ hz.1
    · exact V.runs _ hz.2
  bound x := by
    refine link_cost (C := C) (D := D) (c := U.charge x) (U.charge_m x)
      (v := fun z => V.charge (x,U.value x z.1) z.2) ?_ hr
      U.nonneg V.nonneg (U.bound x) (fun s => V.bound (x,U.value x s))
    have := V.cost_m
    unfold charge
    fun_prop
  nonneg := add_nonneg U.nonneg V.nonneg

@[simp] theorem link_value (U : Execution p f r C) (V : Execution q f r D)
    (hr : 1 ≤ r) (x : X) (t : ℝ) :
    (U.link V hr).value x t = V.value (x,U.value x (pairDecode t).1) (pairDecode t).2 := rfl

theorem link_mean (U : Execution p f r C) (V : Execution q f r D)
    (hr : 1 ≤ r) (x : X) {g : Z → ℝ} (hg : BM g) :
    (∫ t, g ((U.link V hr).value x t) ∂seedLaw) =
      ∫ s, ∫ t, g (V.value (x,U.value x s) t) ∂seedLaw ∂seedLaw := by
  let F : ℝ × ℝ → ℝ := fun z => g (V.value (x,U.value x z.1) z.2)
  have hF : BM F := hg.comp (V.out_m.comp
    ((measurable_const.prodMk ((U.value_m _).comp measurable_fst)).prodMk measurable_snd))
  change (∫ t, F (pairDecode t) ∂seedLaw) = _
  rw [← integral_map pairDecode_m.aemeasurable hF.meas.aestronglyMeasurable,
    pairDecode_law.map_eq, integral_prod _ (hF.int pairSeed)]

theorem link_failure (U : Execution p f r C) (V : Execution q f r D)
    (hr : 1 ≤ r) (x : X) {s : Set Y} {t : Set Z}
    (hs : MeasurableSet s) (ht : MeasurableSet t) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ y ∉ s, seedLaw.real {u | V.value (x,y) u ∈ t} ≤ δ) :
    seedLaw.real {u | (U.link V hr).value x u ∈ t} ≤
      seedLaw.real {u | U.value x u ∈ s} + δ := by
  have hI : BM (t.indicator (1 : Z → ℝ)) := by
    refine ⟨measurable_const.indicator ht, 1, fun z => ?_⟩
    by_cases hz : z ∈ t <;> simp [hz]
  have hJ : BM (s.indicator (1 : Y → ℝ)) := by
    refine ⟨measurable_const.indicator hs, 1, fun z => ?_⟩
    by_cases hz : z ∈ s <;> simp [hz]
  have he (A : Type) [MeasurableSpace A] {v : ℝ → A} (hv : Measurable v)
      {a : Set A} (ha : MeasurableSet a) :
      (∫ u, a.indicator (1 : A → ℝ) (v u) ∂seedLaw) = seedLaw.real {u | v u ∈ a} := by
    rw [← integral_indicator_one (μ := seedLaw) (s := {u | v u ∈ a}) (ha.preimage hv)]
    simp [indicator]
  rw [← he _ ((U.link V hr).value_m x) ht, ← he _ (U.value_m x) hs, U.link_mean V hr x hI]
  let G : ℝ × ℝ → ℝ := fun z => t.indicator (1 : Z → ℝ) (V.value (x,U.value x z.1) z.2)
  have hG : BM G := hI.comp (V.out_m.comp
    ((measurable_const.prodMk ((U.value_m _).comp measurable_fst)).prodMk measurable_snd))
  have hj := (hJ.comp (U.value_m x)).int seedLaw
  have hle := integral_mono ((hG.int pairSeed).integral_prod_left) (hj.add (integrable_const δ))
  refine (hle ?_).trans_eq ?_
  · intro u
    change (∫ w, t.indicator (1 : Z → ℝ) (V.value (x,U.value x u) w) ∂seedLaw) ≤
      s.indicator (1 : Y → ℝ) (U.value x u) + δ
    rw [he _ (V.value_m _) ht]
    by_cases hu : U.value x u ∈ s
    · simp only [indicator_of_mem hu,Pi.one_apply]
      exact measureReal_le_one.trans (le_add_of_nonneg_right hδ)
    · simp only [indicator_of_notMem hu,zero_add]
      exact h _ hu
  · simp only [Pi.add_apply, integral_add hj (integrable_const δ), integral_const,
      probReal_univ, one_smul]

end Execution
end GaussianTilts.Pilot
