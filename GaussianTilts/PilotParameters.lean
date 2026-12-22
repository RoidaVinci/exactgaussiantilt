module

public import GaussianTilts.ProgramCompile

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section

namespace GaussianTilts.Pilot

/-! A single adaptive policy may be applied to a family of potential
functions indexed by any measurable parameter. Joint measurability is
proved at the level of transcripts, including the exceptional divergent set. -/

namespace Parameters

variable {d : ℕ} {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {Z : Type} [MeasurableSpace Z]
  (P : Policy d Z) {g : X → Space d → ℝ} {t : X → ℝ}
  (hg : Measurable (Function.uncurry g)) (ht : Measurable t)

include hg ht in
theorem hist (n : ℕ) :
    Measurable (fun x => P.hist (g x) (t x) n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    refine Measurable.of_eval fun i => ?_
    simp only [Policy.hist, Function.update_apply]
    by_cases hi : i = n
    · simp only [ite_eq_left hi]
      exact hg.comp (measurable_id.prodMk ((P.measurable_point n).comp (ht.prodMk ih)))
    · simp only [ite_eq_right hi]
      exact ih.eval

include hg ht in
theorem state (n : ℕ) :
    Measurable (fun x => P.state (g x) (t x) n) :=
  ht.prodMk (hist P hg ht n)

include hg ht in
theorem probe (n : ℕ) :
    Measurable (fun x => P.probe (g x) (t x) n) :=
  (P.measurable_point n).comp (state P hg ht n)

include hg ht in
theorem done (n : ℕ) :
    MeasurableSet {x | P.done (g x) (t x) n} :=
  state P hg ht n (P.measurable_stop n)

include hg ht in
theorem terminates :
    MeasurableSet {x | P.Terminates (g x) (t x)} := by
  simp only [Policy.Terminates, Set.ofPred_exists]
  exact MeasurableSet.iUnion (done P hg ht)

include hg ht in
theorem count :
    Measurable (fun x => P.count (g x) (t x)) := by
  classical
  unfold Policy.count
  exact measurable_find _ fun n =>
    (done P hg ht n).union (terminates P hg ht).compl

include hg ht in
theorem out :
    Measurable (fun x => P.out (g x) (t x)) := by
  have hm : Measurable (fun z : X × ℕ =>
      P.report z.2 (P.state (g z.1) (t z.1) z.2)) :=
    measurable_from_prod_countable_left (fun n =>
      (P.measurable_report n).comp (state P hg ht n))
  exact hm.comp (measurable_id.prodMk (count P hg ht))

end Parameters
end GaussianTilts.Pilot
