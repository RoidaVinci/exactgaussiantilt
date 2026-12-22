module

public import GaussianTilts.LocalReverseCost
public import GaussianTilts.LocalContract

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Local

/-! Joint measurability in a random external prefix. Attaching the prefix
as a deterministic tag to each latent tape reuses the unparameterized
measurability proofs. No independence assumption is made on its law. -/

open Allocation

variable {d : ℕ} {A X β T : Type*} [MeasurableSpace A] [MeasurableSpace X]
  [MeasurableSpace β] [MeasurableSpace T]
  {oracle : Program A (X × Space d × β) ℝ} {draw : Program A (X × Space d × T) β}
  {f : A → ℝ} {ν : Measure β} {μ : Measure T} {l : X → Space d → β → ℝ}
  {δ ξ r B : ℝ}

theorem joint_reverse_measurable {Y : Type*} [MeasurableSpace Y]
    {g : X × ReverseTape d T → Y}
    (h₁ : Measurable (fun x : X × Pair d => g (x.1,.inl x.2)))
    (h₂ : ∀ i, Measurable (fun x : X × BranchTape d i T => g (x.1,enter d i x.2))) :
    Measurable g := by
  have h₃ : Measurable (fun x : (Σ i, BranchTape d i T) × X => g (x.2,.inr x.1)) :=
    Program.measurable_sigma_prod fun i => (h₂ i).comp measurable_swap
  have h₄ : Measurable (fun x : X × (Σ i, BranchTape d i T) => g (x.1,.inr x.2)) :=
    h₃.comp measurable_swap
  convert (h₁.sumElim h₄).comp (MeasurableEquiv.prodSumDistrib X (Pair d)
    (Σ i, BranchTape d i T)).measurable using 1
  funext z
  rcases z with ⟨x,p|b⟩ <;> rfl

theorem joint_reverse_set {S : Set (X × ReverseTape d T)}
    (h₁ : MeasurableSet {x : X × Pair d | (x.1,Sum.inl x.2) ∈ S})
    (h₂ : ∀ i, MeasurableSet {x : X × BranchTape d i T | (x.1,enter d i x.2) ∈ S}) :
    MeasurableSet S :=
  measurableSet_setOfPred.mpr (joint_reverse_measurable (g := fun x => x ∈ S)
    (measurableSet_setOfPred.mp h₁) (fun i => measurableSet_setOfPred.mp (h₂ i)))

def tagField (l : X → Space d → β → ℝ) (u : Space d) (xv : X × β) := l xv.1 u xv.2

def tagForward (x : X) (t : ForwardTape d T) : ForwardTape d (X × T) :=
  (t.1,t.2.1,(x,t.2.2.1),t.2.2.2)

def tagBranch {i : ℕ} (x : X) (t : BranchTape d i T) : BranchTape d i (X × T) :=
  (t.1,t.2.1,(x,t.2.2.1),colsOf t,signsOf t,(x,(tailOf t).1),(tailOf t).2)

theorem tagForward_measurable :
    Measurable (fun x : X × Space d × ForwardTape d T =>
      (x.2.1,tagForward x.1 x.2.2)) :=
  measurable_snd.fst.prodMk (measurable_snd.snd.fst.prodMk
    (measurable_snd.snd.snd.fst.prodMk ((measurable_fst.prodMk
      measurable_snd.snd.snd.snd.fst).prodMk measurable_snd.snd.snd.snd.snd)))

theorem tagBranch_measurable (i : ℕ) :
    Measurable (fun x : X × BranchTape d i T => tagBranch x.1 x.2) :=
  measurable_snd.fst.prodMk (measurable_snd.snd.fst.prodMk
    ((measurable_fst.prodMk measurable_snd.snd.snd.fst).prodMk
      (measurable_snd.snd.snd.snd.fst.prodMk (measurable_snd.snd.snd.snd.snd.fst.prodMk
        ((measurable_fst.prodMk measurable_snd.snd.snd.snd.snd.snd.fst).prodMk
          measurable_snd.snd.snd.snd.snd.snd.snd)))))

namespace Request
variable (D : Request oracle draw f ν μ l δ ξ r B)

def tagSource : Source d (X × β) (X × T) where
  draw u xt := (xt.1,(D.source xt.1).draw u xt.2)
  work u xt := (D.source xt.1).work u xt.2
  measurableDraw := measurable_snd.fst.prodMk (D.measurableDraw.comp
    (measurable_snd.fst.prodMk (measurable_fst.prodMk measurable_snd.snd)))
  measurableWork := D.measurableWork.comp
    (measurable_snd.fst.prodMk (measurable_fst.prodMk measurable_snd.snd))

include D in
theorem tagField_measurable : Measurable (Function.uncurry (tagField l)) :=
  D.measurableL.comp (measurable_snd.fst.prodMk (measurable_fst.prodMk measurable_snd.snd))

abbrev model [SFinite ν] (x : X) :=
  (D.source x).ops ν δ (D.regular x).measurable

theorem score_measurable [SFinite ν] :
    Measurable (fun x : X × Space d × ForwardTape d T => (D.model x.1).S x.2.1 x.2.2) :=
  (D.tagSource.forwardScore_measurable D.tagField_measurable δ).comp
    (f := fun x : X × Space d × ForwardTape d T => (x.2.1,tagForward x.1 x.2.2))
    tagForward_measurable

theorem forwardWork_measurable [SFinite ν] :
    Measurable (fun x : X × Space d × ForwardTape d T =>
      (D.model x.1).forwardWork x.2.1 x.2.2) :=
  (D.tagSource.forwardWork_measurable D.tagField_measurable δ).comp
    (f := fun x : X × Space d × ForwardTape d T => (x.2.1,tagForward x.1 x.2.2))
    tagForward_measurable

theorem forwardOtherWork_measurable :
    Measurable (fun x : X × Space d × ForwardTape d T =>
      (D.source x.1).forwardOtherWork (l x.1) δ x.2.1 x.2.2) :=
    (D.tagSource.forwardOtherWork_measurable D.tagField_measurable δ).comp
    (f := fun x : X × Space d × ForwardTape d T => (x.2.1,tagForward x.1 x.2.2))
    tagForward_measurable

theorem extra_measurable [IsProbabilityMeasure μ] :
    Measurable (fun x : X × Space d => (D.source x.1).extra μ (l x.1) δ r x.2) := by
  exact curried_cost_measurable (ρ := forwardLaw d μ)
    (c := fun x : X × Space d => (D.source x.1).forwardOtherWork (l x.1) δ x.2)
    (D.forwardOtherWork_measurable.comp (f := fun x : (X × Space d) × ForwardTape d T =>
      (x.1.1,x.1.2,x.2))
      (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)))
    (zero_lt_one.trans_le D.order)

theorem branchPair_measurable (i : ℕ) :
    Measurable (fun x : X × BranchTape d i T =>
      ((D.source x.1).branchJoint (l x.1) δ i x.2).1) :=
  (D.tagSource.branchJoint_measurable D.tagField_measurable δ i).fst.comp
    (f := fun x : X × BranchTape d i T => tagBranch x.1 x.2)
    (tagBranch_measurable i)

theorem state_measurable [SFinite ν] :
    Measurable (fun x : X × ReverseTape d T => (D.model x.1).state x.2) :=
  joint_reverse_measurable measurable_snd.fst (fun i => (D.branchPair_measurable i).fst)

theorem reverseScore_measurable [SFinite ν] :
    Measurable (fun x : X × ReverseTape d T => (D.model x.1).score x.2) :=
  joint_reverse_measurable (broadScore_measurable.comp measurable_snd) (fun i =>
    (D.tagSource.branchScore_measurable D.tagField_measurable δ i).comp
      (f := fun x : X × BranchTape d i T => tagBranch x.1 x.2) (tagBranch_measurable i))

theorem reverseOK_measurable [SFinite ν] :
    MeasurableSet {x : X × ReverseTape d T | x.2 ∈ (D.model x.1).ok} :=
  joint_reverse_set (measurable_snd (inside_measurable d).compl)
    (fun i => tagBranch_measurable i
      (D.tagSource.branchOK_measurable D.tagField_measurable δ i))

theorem reverseWork_measurable [SFinite ν] :
    Measurable (fun x : X × ReverseTape d T => (D.model x.1).reverseWork x.2) :=
  joint_reverse_measurable measurable_const (fun i =>
    (D.tagSource.branchWork_measurable D.tagField_measurable δ i).comp
      (f := fun x : X × BranchTape d i T => tagBranch x.1 x.2) (tagBranch_measurable i))

theorem result_measurable [SFinite ν] :
    Measurable (fun x : X × ReverseTape d T => (D.model x.1).result x.2) :=
  Measurable.ite D.reverseOK_measurable (measurable_inr.comp
    (D.state_measurable.prodMk D.reverseScore_measurable)) measurable_const

end Request
end GaussianTilts.Local
