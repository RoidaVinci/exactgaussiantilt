module
public import GaussianTilts.BalancedRouteSplit

@[expose] public section

/-! Joint measurability of the route and its potential observations. -/

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal BigOperators
noncomputable section
namespace GaussianTilts.Paper.Balanced.Wrapper

open Arc

variable {d : ℕ} {f : E d → ℝ}

open Classical

theorem switch {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    [Countable Y] [MeasurableSingletonClass Y] {j : Ω → Y} {F : Y → Ω → X}
    (hj : Measurable j) (hF : ∀ i, Measurable (F i)) : Measurable (fun x => F (j x) x) :=
  (show Measurable (Function.uncurry F) from measurable_from_prod_countable_right hF).comp
    (hj.prodMk measurable_id)

theorem H_meas (hf : Measurable f) : Measurable (H f) := by
  unfold H Arc.gap
  simp only [Fintype.expect_eq_sum_div_card]
  fun_prop

theorem high_meas (hf : Measurable f) : MeasurableSet {z | high f z} :=
  measurableSet_lt measurable_const (H_meas hf)

theorem path_meas (i : ℕ) : Measurable (fun r : Route d => path r i) := by
  induction i with
  | zero =>
    exact ((measurable_of_countable (fun j : Fin (intervals d) => (j:ℕ))).comp
      measurable_fst).prodMk measurable_const
  | succ i ih =>
    have hm : Measurable (fun r : Route d => r.2 i) := (measurable_pi_apply i).comp
      (measurable_snd (α := Fin (intervals d)))
    exact ((measurable_of_countable (Function.uncurry child)).comp
      (ih.fst.prodMk hm.snd.fst)).prodMk
      (ih.snd.add ((measurable_const (a := step fast d i)).smul hm.snd.snd))

theorem patch_meas (i : ℕ) :
    Measurable (fun z : Route d × Draw d (halfCount fast i) => patch z.1 i z.2) := by
  have hm : Measurable (fun r : Route d => r.2 i) := (measurable_pi_apply i).comp
    (measurable_snd (α := Fin (intervals d)))
  exact measurable_fst.fst.prodMk ((refresh_measurable (Y := Layer fast d) i).comp
    ((measurable_snd.prodMk (hm.snd.comp measurable_fst)).prodMk measurable_fst.snd))

theorem track_meas : Measurable (track (d := d)) := by
  exact measurable_fst.fst.prodMk (switch (F := fun a (x : Scene d) => x.1.2 a) measurable_snd.fst
    fun a => (measurable_pi_apply a).comp measurable_fst.snd)

theorem plane_meas (i : ℕ) : Measurable (fun x : Scene d => plane x i) :=
  (path_meas i).comp measurable_snd.snd

theorem current_meas (i : ℕ) : Measurable (fun x : Scene d => current x i) :=
  ((measurable_pi_apply i).comp measurable_snd.snd.snd).fst

theorem limit_meas : Measurable (limit (d := d)) := by
  unfold limit radius
  fun_prop

theorem length_meas : Measurable (length (d := d)) :=
  (limit_meas.comp track_meas).add measurable_const

theorem entries_meas (hf : Measurable f) (i : ℕ) : Measurable (fun x => entries f x i) :=
  switch (F := fun j x => readings fast f (track x) i j (plane x i).2 (current x i))
    (plane_meas i).fst (fun j => readings_map fast hf track_meas i j (plane_meas i).snd
      (current_meas i))

theorem value_meas (hf : Measurable f) (i : ℕ) : Measurable (fun x => value f x i) :=
  payment_map fast i (current_meas i).fst (entries_meas hf i)

theorem stat_meas (hf : Measurable f) (i : ℕ) : Measurable (fun x => testStat f x i) :=
  statistic_map (current_meas i).fst (entries_meas hf i)

theorem weightAt_meas (hf : Measurable f) (i : ℕ) (b : Bool) :
    Measurable (fun x => weightAt f x i b) :=
  likelihood_map (halfCount_pos fast i) (current_meas i).fst (entries_meas hf i) _

theorem trigger_meas (hf : Measurable f) (i : ℕ) : MeasurableSet {x | trigger f x i} :=
  passes_set track_meas i (stat_meas hf i)

theorem gate_meas (hf : Measurable f) (i : ℕ) : MeasurableSet {x | gate f x i} :=
  measurableSet_lt measurable_const (stat_meas hf i)

theorem reach_meas (hf : Measurable f) (i : ℕ) : MeasurableSet {x | reach f x i} := by
  induction i with
  | zero => simp [reach]
  | succ i ih =>
    simp only [reach_step]
    exact ih.inter (trigger_meas hf i)

theorem fee_meas (hf : Measurable f) : Measurable (fee f) :=
  switch (F := fun n x => ∑ i ∈ Finset.range n, if reach f x i then size fast i else 0)
    length_meas (fun _ => Finset.measurable_sum _ (fun i _ =>
      Measurable.ite (reach_meas hf i) measurable_const measurable_const))

theorem output_meas (hf : Measurable f) : Measurable (output f) := by
  rw [show output f = fun x => partialValue f x (length x) by ext x; exact (partial_full _ _).symm]
  exact switch (j := length) (F := fun n x => partialValue f x n)
    length_meas (fun _ => Finset.measurable_sum _ (fun i _ =>
      Measurable.ite (reach_meas hf i) (value_meas hf i) measurable_const))

end GaussianTilts.Paper.Balanced.Wrapper
