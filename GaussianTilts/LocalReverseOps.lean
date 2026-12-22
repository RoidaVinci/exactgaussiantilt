module

public import GaussianTilts.LocalPlate
public import GaussianTilts.LocalForwardCost

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Local

/-! Decoding the reverse tape into the operations consumed by allocation.
A failed trial still has a measurable state and score, which are ignored. -/

open Allocation
variable {d i : ℕ} {β T : Type*} [MeasurableSpace β] [MeasurableSpace T]
  {ν : Measure β} {μ : Measure T} {l : Space d → β → ℝ}

theorem measurable_reverse {Y : Type*} [MeasurableSpace Y]
    {f : ReverseTape d T → Y} (h₁ : Measurable (fun p => f (.inl p)))
    (h₂ : ∀ i, Measurable (fun x => f (enter d i x))) : Measurable f := by
  have h : Measurable (fun q : Σ i, BranchTape d i T => f (.inr q)) := by
    intro s hs
    exact MeasurableSpace.measurableSet_iInf.mpr (fun i => h₂ i hs)
  exact h₁.sumElim h

theorem measurable_reverse_set {S : Set (ReverseTape d T)}
    (h₁ : MeasurableSet {p | Sum.inl p ∈ S})
    (h₂ : ∀ i, MeasurableSet {x | enter d i x ∈ S}) : MeasurableSet S :=
  measurableSet_setOfPred.mpr (measurable_reverse
    (f := fun x => x ∈ S) (measurableSet_setOfPred.mp h₁)
      (fun i => measurableSet_setOfPred.mp (h₂ i)))

namespace Source
variable (D : Source d β T)

def reversePair (l : Space d → β → ℝ) (δ : ℝ) : ReverseTape d T → Pair d :=
  Sum.elim id (fun x => (D.branchJoint l δ x.1 x.2).1)
def reverseScore (l : Space d → β → ℝ) (δ : ℝ) : ReverseTape d T → ℝ :=
  Sum.elim broadScore (fun x => D.branchScore l δ x.1 x.2)
def reverseOK (l : Space d → β → ℝ) (δ : ℝ) : Set (ReverseTape d T) :=
  {t | Sum.elim (fun p => ¬ inside p) (fun x => x.2 ∈ D.branchOK l δ x.1) t}
def reverseFirst : ReverseTape d T → ℕ :=
  Sum.elim (fun _ => 0) (fun x => D.branchFirst x.1 x.2)
def reverseSecond (l : Space d → β → ℝ) (δ : ℝ) : ReverseTape d T → ℕ :=
  Sum.elim (fun _ => 0) (fun x => D.branchSecond l δ x.1 x.2)
def reverseOther : ReverseTape d T → ℕ := Sum.elim (fun _ => 0) (fun x => workCap x.1)
def reverseWork (l : Space d → β → ℝ) (δ : ℝ) (t : ReverseTape d T) :=
  D.reverseFirst t + D.reverseSecond l δ t + reverseOther t

theorem reversePair_measurable (hl : Measurable (Function.uncurry l)) (δ : ℝ) :
    Measurable (D.reversePair l δ) :=
  measurable_reverse measurable_id (fun i => (D.branchJoint_measurable hl δ i).fst)

theorem reverseScore_measurable (hl : Measurable (Function.uncurry l)) (δ : ℝ) :
    Measurable (D.reverseScore l δ) :=
  measurable_reverse broadScore_measurable (fun i => D.branchScore_measurable hl δ i)

theorem reverseScore_pos (l : Space d → β → ℝ) (δ : ℝ) (t : ReverseTape d T) :
    0 < D.reverseScore l δ t := by
  rcases t with p|⟨i,x⟩
  · exact broadScore_pos p
  · exact D.branchScore_pos l δ i x

theorem reverseOK_measurable (hl : Measurable (Function.uncurry l)) (δ : ℝ) :
    MeasurableSet (D.reverseOK l δ) :=
  measurable_reverse_set (inside_measurable d).compl (fun i => D.branchOK_measurable hl δ i)

theorem reverseFirst_measurable : Measurable D.reverseFirst :=
  measurable_reverse measurable_const (fun i => D.branchFirst_measurable i)

theorem reverseSecond_measurable (hl : Measurable (Function.uncurry l)) (δ : ℝ) :
    Measurable (D.reverseSecond l δ) :=
  measurable_reverse measurable_const (fun i => D.branchSecond_measurable hl δ i)

theorem reverseOther_measurable : Measurable (reverseOther (d := d) (T := T)) :=
  measurable_reverse measurable_const (fun i =>
    show Measurable (fun _ : BranchTape d i T => workCap i) from measurable_const)

theorem reverseWork_measurable (hl : Measurable (Function.uncurry l)) (δ : ℝ) :
    Measurable (D.reverseWork l δ) :=
  (D.reverseFirst_measurable.add (D.reverseSecond_measurable hl δ)).add reverseOther_measurable

def ops (ν : Measure β) [SFinite ν] (δ : ℝ) (hl : Measurable (Function.uncurry l)) :
    Operations (Space d) (ForwardTape d T) (ReverseTape d T) where
  T w := Real.exp (normalizedLog ν l δ w - logCost)
  K := mass d
  S := D.forwardScore l δ
  state t := (D.reversePair l δ t).1
  score := D.reverseScore l δ
  ok := D.reverseOK l δ
  forwardWork := D.forwardWork l δ
  reverseWork := D.reverseWork l δ
  kLower := mass_ge d
  tPos _ := Real.exp_pos _
  sPos := D.forwardScore_pos l δ
  scorePos t _ := D.reverseScore_pos l δ t
  measurableT := ((normalizedLog_measurable ν hl δ).sub measurable_const).exp
  measurableS := D.forwardScore_measurable hl δ
  measurableState := (D.reversePair_measurable hl δ).fst
  measurableScore := D.reverseScore_measurable hl δ
  measurableOK := D.reverseOK_measurable hl δ
  measurableForwardWork := D.forwardWork_measurable hl δ
  measurableReverseWork := D.reverseWork_measurable hl δ

end Source
end GaussianTilts.Local
