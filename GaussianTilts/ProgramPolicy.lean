module

public import GaussianTilts.ProgramTranslate

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts

/-! A Policy is callable as an ordinary subroutine. On a partial transcript
the wrapper examines only its available prefixes, zero padding after each
prefix just as Policy.hist does. -/

namespace Policy
variable {d : ℕ} {Y : Type} [MeasurableSpace Y] (P : Policy d Y)

def truncate (n : ℕ) (h : Replies) : Replies := fun i => if i < n then h i else 0

theorem measurable_truncate (n : ℕ) : Measurable (truncate n) := by
  refine Measurable.of_eval fun i => ?_
  by_cases hi : i < n
  · simp only [truncate,ite_eq_left hi]
    exact measurable_pi_apply i
  · simp only [truncate,ite_eq_right hi]
    exact measurable_const

theorem hist_eq (f : Space d → ℝ) (t : ℝ) (n j : ℕ) :
    P.hist f t n j = if j < n then f (P.probe f t j) else 0 := by
  induction n with
  | zero => simp [hist]
  | succ n ih =>
    rw [hist,Function.update_apply]
    by_cases h : j = n
    · subst j
      rw [ite_eq_left rfl,ite_eq_left (Nat.lt_succ_self n)]
      rfl
    · rw [ite_eq_right h,ih]
      by_cases hj : j < n
      · rw [ite_eq_left hj,ite_eq_left (by omega)]
      · rw [ite_eq_right hj,ite_eq_right (by omega)]

def ended (u : ℝ × ℕ × Replies) (n : ℕ) :=
  n ≤ u.2.1 ∧ P.stop n (u.1,truncate n u.2.2)
def someEnd (u : ℝ × ℕ × Replies) := ∃ n, P.ended u n

theorem measurable_ended (n : ℕ) : MeasurableSet {u | P.ended u n} :=
  (measurableSet_le measurable_const measurable_snd.fst).inter
    ((P.measurable_stop n).preimage
      (measurable_fst.prodMk ((measurable_truncate n).comp measurable_snd.snd)))

theorem measurable_someEnd : MeasurableSet {u | P.someEnd u} := by
  simp only [someEnd,Set.ofPred_exists]
  exact MeasurableSet.iUnion P.measurable_ended

theorem exists_end (u : ℝ × ℕ × Replies) :
    ∃ n, P.ended u n ∨ ¬ P.someEnd u := by
  by_cases h : P.someEnd u
  · obtain ⟨n,hn⟩ := h
    exact ⟨n,Or.inl hn⟩
  · exact ⟨0,Or.inr h⟩

open Classical in
def firstEnd (u : ℝ × ℕ × Replies) := Nat.find (P.exists_end u)

theorem measurable_firstEnd : Measurable P.firstEnd := by
  classical
  exact measurable_find P.exists_end fun n =>
    (P.measurable_ended n).union P.measurable_someEnd.compl

def pointAt (u : ℝ × ℕ × Replies) := P.point u.2.1 (u.1,truncate u.2.1 u.2.2)
def reportAt (u : ℝ × ℕ × Replies) := P.report (P.firstEnd u) (u.1,truncate (P.firstEnd u) u.2.2)

theorem measurable_pointAt : Measurable P.pointAt := by
  have hm : Measurable (fun v : ℕ × (ℝ × Replies) =>
      P.point v.1 (v.2.1,truncate v.1 v.2.2)) :=
    measurable_from_prod_countable_right fun n =>
      (P.measurable_point n).comp (measurable_fst.prodMk
        ((measurable_truncate n).comp measurable_snd))
  exact hm.comp (measurable_snd.fst.prodMk (measurable_fst.prodMk measurable_snd.snd))

theorem measurable_reportAt : Measurable P.reportAt := by
  have hm : Measurable (fun v : ℕ × (ℝ × Replies) =>
      P.report v.1 (v.2.1,truncate v.1 v.2.2)) :=
    measurable_from_prod_countable_right fun n =>
      (P.measurable_report n).comp (measurable_fst.prodMk
        ((measurable_truncate n).comp measurable_snd))
  exact hm.comp (P.measurable_firstEnd.prodMk (measurable_fst.prodMk measurable_snd.snd))

open Classical in
def asProgram : Program (Space d) ℝ Y where
  step u := if P.someEnd u then .inr (P.firstEnd u,P.reportAt u) else .inl (P.pointAt u)
  measurable_step := Measurable.ite P.measurable_someEnd
    (measurable_inr.comp (P.measurable_firstEnd.prodMk P.measurable_reportAt))
    (measurable_inl.comp P.measurable_pointAt)

variable {P} {f : Space d → ℝ} {t : ℝ} {i n : ℕ} {h : Replies}

theorem truncate_eq (hh : Program.Agrees f (P.probe f t) i h) (hn : n ≤ i) :
    truncate n h = P.hist f t n := by
  funext j
  rw [P.hist_eq,truncate]
  by_cases hj : j < n
  · rw [ite_eq_left hj,ite_eq_left hj,hh _ (hj.trans_le hn)]
  · rw [ite_eq_right hj,ite_eq_right hj]

theorem firstEnd_eq (ht : P.Terminates f t) (hi : P.count f t ≤ i)
    (hh : Program.Agrees f (P.probe f t) (P.count f t) h) :
    P.someEnd (t,i,h) ∧ P.firstEnd (t,i,h) = P.count f t := by
  classical
  have hend : P.ended (t,i,h) (P.count f t) := by
    refine ⟨hi,?_⟩
    change P.stop _ (t,truncate _ h)
    rw [truncate_eq hh le_rfl]
    exact P.done_count f t ht
  have he : P.someEnd (t,i,h) := ⟨_,hend⟩
  have hle := Nat.find_min' (P.exists_end (t,i,h)) (Or.inl hend)
  refine ⟨he,le_antisymm hle (P.count_le f t ?_)⟩
  have hs := ((Nat.find_spec (P.exists_end (t,i,h))).resolve_right (not_not_intro he)).2
  change P.stop _ (t,truncate _ h) at hs
  rw [truncate_eq hh hle] at hs
  exact hs

theorem runs_asProgram (ht : P.Terminates f t) :
    P.asProgram.Runs f t (P.out f t) (P.count f t) := by
  classical
  refine ⟨P.probe f t,?_,?_⟩
  · intro i hi h hh
    have he : ¬P.someEnd (t,i,h) := by
      rintro ⟨n,hn,hs⟩
      change n ≤ i at hn
      change P.stop _ (t,truncate _ h) at hs
      rw [truncate_eq hh hn] at hs
      exact (hi.not_ge (le_trans (P.count_le f t hs) hn))
    simp only [Program.call,asProgram,ite_eq_right he,pointAt,truncate_eq hh le_rfl]
    rfl
  · intro i hi h hh
    obtain ⟨he,hc⟩ := firstEnd_eq ht hi hh
    simp only [Program.call,asProgram,ite_eq_left he,hc,reportAt,truncate_eq hh le_rfl]
    rfl

end Policy

end GaussianTilts
