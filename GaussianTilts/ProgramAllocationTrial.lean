module

public import GaussianTilts.ProgramRoutines
public import GaussianTilts.ProgramReplay

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts

/-! The actual query program for one allocation trial. All finite orientation
and slot sums are functions of stored data. Only the three primitives can
access the scalar oracle. -/

namespace Allocation
open Program

variable {A Z F R : Type*} [MeasurableSpace A] [MeasurableSpace Z]
  [MeasurableSpace F] [MeasurableSpace R]

abbrev LevelTape (R F : Type*) (j : ℕ) := (R × (Slot j → F)) × ℝ

def pack (t : Tape R F) : Σ j, LevelTape R F j := ⟨t.1.1,t.1.2,t.2⟩
def unpack (j : ℕ) (v : LevelTape R F j) : Tape R F := (⟨j,v.1⟩,v.2)

theorem pack_measurable : Measurable (pack (R := R) (F := F)) :=
  measurable_sigma_prod fun i => (sigma_embedding (LevelTape R F) i).measurable

theorem unpack_measurable (j : ℕ) : Measurable (unpack (R := R) (F := F) j) :=
  ((draw_mk_measurable j).comp measurable_fst).prodMk measurable_snd

abbrev AtSuccess (R F Z : Type*) (j : ℕ) := LevelTape R F j × (Z × ℝ)
abbrev Stored (R F Z : Type*) (j : ℕ) := AtSuccess R F Z j × (ℝ × Block j)

def storedPass (k j : ℕ) (v : Stored R F Z j) :=
  unmark (acceptOrbit k) (fun i => v.2.2 i / v.2.1) (v.1.2.2 / v.2.1)

theorem storedPass_measurable (k j : ℕ) : Measurable (storedPass (R := R) (F := F) (Z := Z) k j) :=
  measurable_unmark acceptOrbit_measurable
    (Measurable.of_eval fun i =>
      ((measurable_pi_apply i).comp measurable_snd.snd).div measurable_snd.fst)
    (measurable_fst.snd.snd.div measurable_snd.fst)

open Classical in
def decideStored (k j : ℕ) (v : Stored R F Z j) : Unit ⊕ Z :=
  if v.1.1.2 ∈ Set.Ioc 0 (storedPass k j v) then .inr v.1.2.1 else .inl ()

theorem decideStored_measurable (k j : ℕ) :
    Measurable (decideStored (R := R) (F := F) (Z := Z) k j) :=
  Measurable.ite
    ((measurableSet_lt measurable_const measurable_fst.fst.snd).inter
      (measurableSet_le measurable_fst.fst.snd (storedPass_measurable k j)))
    (measurable_inr.comp measurable_fst.snd.fst) measurable_const

namespace Routines
variable [Nonempty A] (D : Routines A Z F R)

/-- All n slots are drawn, then one is overwritten inside the finite
slot average. Charging the redundant slot avoids a random-cost convention. -/
def fresh (j : ℕ) (i : Slot j) : Program A (AtSuccess R F Z j) ℝ :=
  D.forward.clean.pre (fun v => (v.2.1,v.1.1.2 i))
    (measurable_snd.fst.prodMk ((measurable_pi_apply i).comp measurable_fst.fst.snd))

def evaluate (j : ℕ) : Program A (AtSuccess R F Z j) (ℝ × Block j) :=
  (D.target.pre (fun v => v.2.1) measurable_snd.fst).pair (collect (D.fresh j))

def onSuccess (k j : ℕ) : Program A (AtSuccess R F Z j) (Unit ⊕ Z) :=
  (D.evaluate j).map (decideStored k j) (decideStored_measurable k j)

def onFailure (A R F Z : Type*) [MeasurableSpace A] [MeasurableSpace Z]
    [MeasurableSpace F] [MeasurableSpace R] (j : ℕ) :
    Program A (LevelTape R F j × Unit) (Unit ⊕ Z) :=
  Program.pure A (fun _ => .inl ()) measurable_const

def level (k j : ℕ) : Program A (LevelTape R F j) (Unit ⊕ Z) :=
  (D.reverse.pre (fun v => v.1.1) measurable_fst.fst).bind
    (Program.cases (onFailure A R F Z j) (D.onSuccess k j))

def trial (k : ℕ) : Program A (Tape R F) (Unit ⊕ Z) :=
  (Program.sigma (D.level k)).pre pack pack_measurable

def sampler (r : ℝ) : Program A (RunTape R F) Z :=
  (D.trial (order r)).repeatTrials

variable {D} {f : A → ℝ} {M : Operations Z F R} {j : ℕ} {t : LevelTape R F j}

theorem evaluate_runs (ht : D.target.RunsLE f (M.state t.1.1) (M.T (M.state t.1.1)) 2)
    (hf : ∀ i, D.forward.clean.RunsLE f (M.state t.1.1,t.1.2 i)
      (M.S (M.state t.1.1) (t.1.2 i)) (M.forwardWork (M.state t.1.1) (t.1.2 i))) :
    (D.evaluate j).RunsLE f (t,M.exposed t.1.1)
      (M.T (M.state t.1.1),values (M.S (M.state t.1.1)) t.1.2)
      (2 + M.fillWork (M.state t.1.1) j t.1.2) := by
  let x := (t,M.exposed t.1.1)
  have ht' : (D.target.pre (fun v : AtSuccess R F Z j => v.2.1)
      measurable_snd.fst).RunsLE f x (M.T (M.state t.1.1)) 2 := ht
  have hf' : ∀ i, (D.fresh j i).RunsLE f x (M.S (M.state t.1.1) (t.1.2 i))
      (M.forwardWork (M.state t.1.1) (t.1.2 i)) := hf
  exact ht'.pair (runsLE_collect hf')

theorem success_answer (M : Operations Z F R) (k : ℕ) (ht : t.1.1 ∈ M.ok) :
    decideStored k j ((t,M.exposed t.1.1),M.T (M.state t.1.1),values (M.S (M.state t.1.1)) t.1.2) =
      answer (M.event k) M.output (unpack j t) := by
  classical
  unfold answer
  have he : unpack j t ∈ M.event k ↔ t.2 ∈ Set.Ioc 0 (M.pass k j (M.exposed t.1.1) t.1.2) := by
    change t.2 ∈ Set.Ioc 0 (M.ok.indicator (fun w => M.pass k j (M.exposed w) t.1.2)
      t.1.1) ↔ _
    rw [Set.indicator_of_mem ht]
  simp only [he]
  rfl

theorem failure_answer (M : Operations Z F R) (k : ℕ) (ht : t.1.1 ∉ M.ok) :
    answer (M.event k) M.output (unpack j t) = .inl () := by
  have hn : unpack j t ∉ M.event k := by
    change t.2 ∉ Set.Ioc 0 (M.ok.indicator (fun w => M.pass k j (M.exposed w) t.1.2)
      t.1.1)
    rw [Set.indicator_of_notMem ht,Set.Ioc_self]
    exact Set.notMem_empty _
  exact ite_eq_right hn

theorem level_runs (k : ℕ) (hr : D.reverse.RunsLE f t.1.1 (M.result t.1.1) (M.reverseWork t.1.1))
    (ht : t.1.1 ∈ M.ok → D.target.RunsLE f (M.state t.1.1) (M.T (M.state t.1.1)) 2)
    (hf : t.1.1 ∈ M.ok → ∀ i, D.forward.clean.RunsLE f (M.state t.1.1,t.1.2 i)
      (M.S (M.state t.1.1) (t.1.2 i)) (M.forwardWork (M.state t.1.1) (t.1.2 i))) :
    (D.level k j).RunsLE f t (answer (M.event k) M.output (unpack j t)) (M.work (unpack j t)) := by
  have hr' : (D.reverse.pre (fun v : LevelTape R F j => v.1.1) measurable_fst.fst).RunsLE f t
      (M.result t.1.1) (M.reverseWork t.1.1) := hr
  change (D.level k j).RunsLE _ _ _ (M.reverseWork t.1.1 +
    M.ok.indicator (fun w => 2 + M.fillWork (M.state w) j t.1.2) t.1.1)
  unfold level
  by_cases hw : t.1.1 ∈ M.ok
  · rw [Operations.result,ite_eq_left hw] at hr'
    rw [Set.indicator_of_mem hw, ← success_answer M k hw]
    exact hr'.bind ((evaluate_runs (t := t) (M := M) (ht hw) (hf hw)).map
      (decideStored_measurable k j))
  · rw [Operations.result,ite_eq_right hw] at hr'
    rw [Set.indicator_of_notMem hw,failure_answer M k hw]
    exact hr'.bind (runs_pure A f (measurable_const (a := (Sum.inl () : Unit ⊕ Z)))
      (t,())).le

end Routines
end Allocation

end GaussianTilts
