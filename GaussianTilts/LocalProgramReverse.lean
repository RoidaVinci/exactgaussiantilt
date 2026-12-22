module

public import GaussianTilts.LocalProgramBranch

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Local

/-! The tagged reverse tape chooses a branch before any queries are
issued. Failure is an explicit report and is charged too. -/

open Allocation

variable {d : ℕ} {A X β T : Type*} [MeasurableSpace A] [MeasurableSpace X]
  [MeasurableSpace β] [MeasurableSpace T]
  {oracle : Program A (X × Space d × β) ℝ} {draw : Program A (X × Space d × T) β}
  {f : A → ℝ} {ν : Measure β} {μ : Measure T} {l : X → Space d → β → ℝ}
  {δ ξ r B : ℝ}
namespace Compile
variable (oracle δ)

abbrev InteriorReverse (d : ℕ) (T : Type*) := Σ i : ℕ, BranchTape d i T

def attach (z : X × InteriorReverse d T) : Σ i : ℕ, BranchInput X d i T :=
  ⟨z.2.1,z.1,z.2.2⟩

theorem attach_measurable : Measurable (attach (X := X) (d := d) (T := T)) := by
  have h : Measurable (fun z : InteriorReverse d T × X => attach (z.2,z.1)) :=
    Program.measurable_sigma_prod fun i =>
      (Program.sigma_embedding (fun i => BranchInput X d i T) i).measurable.comp measurable_swap
  exact h.comp measurable_swap

def broadResult (z : X × Pair d) := report z.2 (broadScore z.2) (¬inside z.2)

theorem broadResult_measurable : Measurable (broadResult (X := X) (d := d)) :=
  report_measurable measurable_snd (broadScore_measurable.comp measurable_snd)
    (measurable_snd (inside_measurable d).compl)

def exterior (A : Type*) [MeasurableSpace A] :
    Program A (X × Pair d) (Result (Space d)) :=
  Program.pure A broadResult broadResult_measurable

variable (draw)

def byLevel : Program A (X × InteriorReverse d T) (Result (Space d)) :=
  (Program.sigma (branch oracle draw δ)).pre attach attach_measurable

def reverse : Program A (X × ReverseTape d T) (Result (Space d)) :=
  Program.cases (exterior A) (byLevel oracle draw δ)

def code : LocalCode A X d T where
  forward := forward oracle draw δ
  reverse := reverse oracle draw δ

end Compile

open Compile
namespace Request
variable [Nonempty A] (D : Request oracle draw f ν μ l δ ξ r B)
include D

theorem runs_byLevel (x : X) (i : ℕ) (t : BranchTape d i T)
    (hr : (x,t) ∈ D.branchReady i) :
    (byLevel oracle draw δ).RunsLE f (x,⟨i,t⟩)
      (report ((D.source x).branchJoint (l x) δ i t).1 ((D.source x).branchScore (l x) δ i t)
        (t ∈ (D.source x).branchOK (l x) δ i))
      ((D.source x).branchWork (l x) δ i t) := by
  obtain ⟨n,hn,h⟩ := D.runs_branch x i t hr
  refine ⟨n,hn,Program.Runs.pre attach_measurable ?_⟩
  exact Program.runs_sigma (branch oracle draw δ) (i := i) (d := (x,t)) h

theorem runs_reverse [SFinite ν] (x : X) (t : ReverseTape d T) (hr : (x,t) ∈ D.reverseReady) :
    (reverse oracle draw δ).RunsLE f (x,t) ((D.model x).result t)
      ((D.model x).reverseWork t) := by
  rcases t with p|⟨i,t⟩
  · have he : (exterior A).Runs f (x,p) (broadResult (x,p)) 0 :=
      Program.runs_pure A f broadResult_measurable (x,p)
    exact ⟨0, Nat.zero_le _, he.cases_left (byLevel oracle draw δ)⟩
  · obtain ⟨n,hn,h⟩ := D.runs_byLevel x i t hr
    exact ⟨n,hn,h.cases_right (exterior A)⟩

end Request
end GaussianTilts.Local
