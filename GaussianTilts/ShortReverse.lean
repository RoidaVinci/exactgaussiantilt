module

public import GaussianTilts.ShortCentral
public import GaussianTilts.ShortRare

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts

namespace ShortStep
open Step
open Allocation (Operations Result queryCost)
variable {d m : ℕ} {n r C : ℝ} {f : Space d → ℝ}
  {U V : Type} [MeasurableSpace U] [MeasurableSpace V]
  {η : Measure U} {ν : Measure V}
  {p : Pilot.Randomized d (Space d × Space d) ℝ}
  {D : Local.Code (Space d) (Space d) d U V}
  {M : Space d → Operations (Space d) U V}

def reverse (p : Pilot.Randomized d (Space d × Space d) ℝ)
    (D : Local.Code (Space d) (Space d) d U V) (m : ℕ) (n : ℝ) :
    Program (Space d) (Space d × BackTape d ℝ m U V) (Result (Space d)) :=
  Program.cases (centralProgram p D m n) (rare p D m n)

def splitSet {X A B : Type} [MeasurableSpace X] [MeasurableSpace A] [MeasurableSpace B] (l : Set (X × A)) (r : Set (X × B)) : Set (X × (A ⊕ B)) :=
  (MeasurableEquiv.prodSumDistrib X A B) ⁻¹' {t | Sum.elim (· ∈ l) (· ∈ r) t}

theorem splitSet_m {X A B : Type} [MeasurableSpace X] [MeasurableSpace A] [MeasurableSpace B]
    {l : Set (X × A)} {r : Set (X × B)} (hl : MeasurableSet l) (hr : MeasurableSet r) :
    MeasurableSet (splitSet l r) :=
  ((measurableSet_sum_iff (s := {t | Sum.elim (· ∈ l) (· ∈ r) t})).mpr ⟨hl,hr⟩).preimage (MeasurableEquiv.prodSumDistrib X A B).measurable

theorem splitFunc_m {X A B Y : Type} [MeasurableSpace X] [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace Y] {l : X → A → Y} {r : X → B → Y}
    (hl : Measurable (Function.uncurry l)) (hr : Measurable (Function.uncurry r)) :
    Measurable (fun t : X × (A ⊕ B) => Sum.elim (l t.1) (r t.1) t.2) :=
  Program.measurable_cases (e := Prod.snd) (l := fun t => l t.1.1 t.2)
    (r := fun t => r t.1.1 t.2) measurable_snd
    (hl.comp (measurable_fst.fst.prodMk measurable_snd))
    (hr.comp (measurable_fst.fst.prodMk measurable_snd))

variable (H : Pilot.Execution p f r C)

def reverseWork (M : Space d → Operations (Space d) U V) (x : Space d) :
    BackTape d ℝ m U V → ℕ :=
  Sum.elim (centralWork H M x) (rareWork H M x)

variable [IsProbabilityMeasure η] (E : Local.Execution D f M η ν)

def revReady (m : ℕ) :=
  splitSet (cenReady H E m) (rareReady H E m)

omit [IsProbabilityMeasure η] in
theorem revReady_m (m : ℕ) : MeasurableSet (revReady H E m) :=
  splitSet_m (cenReady_m H E m) (rareReady_m H E m)

theorem revFull (m : ℕ) (n : ℝ) (x : Space d) :
    ∀ᵐ t ∂backLaw d seedLaw m η ν n, (x,t) ∈ revReady H E m := by
  have hm : MeasurableSet {t | (x,t) ∈ revReady H E m} :=
    (revReady_m H E m).preimage (measurable_const.prodMk measurable_id)
  apply Measure.ae_smul_measure
  refine ae_add_measure_iff.mpr ⟨?_,Measure.ae_smul_measure ?_ _⟩
  · exact (ae_map_iff measurable_inl.aemeasurable hm).mpr (cenFull H E m x)
  · exact (ae_map_iff measurable_inr.aemeasurable hm).mpr (rareFull H E m x)

omit [IsProbabilityMeasure η] in
theorem reverseRuns (n : ℝ) (x : Space d) (t : BackTape d ℝ m U V)
    (h : (x,t) ∈ revReady H E m) :
    (reverse p D m n).RunsLE f (x,t) ((Path.sensor H x).reverse n (M x) t)
      (reverseWork H M x t) := by
  cases t with
  | inl a =>
    obtain ⟨j,hj,hr⟩ := centralRuns H E n x a h
    exact ⟨j,hj,hr.cases_left _⟩
  | inr a =>
    obtain ⟨j,hj,hr⟩ := rareRuns H E n x a h
    exact ⟨j,hj,hr.cases_right _⟩

def reverseRun (m : ℕ) (n : ℝ) :
    Run (reverse p D m n) f (backLaw d seedLaw m η ν n)
      (fun x => (Path.sensor H x).reverse n (M x)) (reverseWork H M) where
  ms := splitFunc_m (centralRun H E m n).ms (rareRun H E m n).ms
  mw := splitFunc_m (centralRun H E m n).mw (rareRun H E m n).mw
  ready := revReady H E m
  mr := revReady_m H E m
  full := revFull H E m n
  runs := reverseRuns H E n

end ShortStep
end GaussianTilts
