module

public import GaussianTilts.LocalProgramExchange

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Local

/-! Interior reverse program, including the proposal draw, the signs,
the reconstructed Gaussian pair and the independent exchange call. -/

open Allocation

variable {d : ℕ} {A X β T : Type*} [MeasurableSpace A] [MeasurableSpace X]
  [MeasurableSpace β] [MeasurableSpace T]
  {oracle : Program A (X × Space d × β) ℝ} {draw : Program A (X × Space d × T) β}
  {f : A → ℝ} {ν : Measure β} {μ : Measure T} {l : X → Space d → β → ℝ}
  {δ ξ r B : ℝ}
namespace Compile
variable (oracle δ)

abbrev BranchInput (X : Type*) (d i : ℕ) (T : Type*) := X × BranchTape d i T
abbrev RawInput (X : Type*) (d i : ℕ) (β T : Type*) :=
  (BranchInput X d i T × β) × (Fin (rows i) → ℝ)

def branchLatentInput (i : ℕ) (z : BranchInput X d i T) :=
  (z.1,proposalCenter z.2.2.1 i,z.2.2.2.1)

def signalInput (i : ℕ) (z : BranchInput X d i T × β) :
    ColumnInput X d β (rows i) :=
  (z.1.1,proposalCenter z.1.2.2.1 i,z.2,colsOf z.1.2)

def rawToTail (i j : ℕ) (z : RawInput X d i β T) : TailInput X d β T :=
  let x := z.1.1.2
  let ε := drawSigns z.2 (signsOf x)
  (z.1.1.1,recover (angle d i j) x.2.1 ε (colsOf x),z.1.2,score (coeff i) z.2 ε,tailOf x)

theorem branchLatentInput_measurable (i : ℕ) :
    Measurable (branchLatentInput (X := X) (d := d) (T := T) i) :=
  measurable_fst.prodMk (((proposalCenter_cont i).measurable.comp
    measurable_snd.snd.fst).prodMk measurable_snd.snd.snd.fst)

theorem signalInput_measurable (i : ℕ) :
    Measurable (signalInput (X := X) (d := d) (β := β) (T := T) i) :=
  measurable_fst.fst.prodMk (((proposalCenter_cont i).measurable.comp
    measurable_fst.snd.snd.fst).prodMk
      (measurable_snd.prodMk measurable_fst.snd.snd.snd.snd.fst))

theorem rawToTail_measurable (i j : ℕ) :
    Measurable (rawToTail (X := X) (d := d) (β := β) (T := T) i j) := by
  have ha : Measurable (fun z : RawInput X d i β T => z.1.1.2) := measurable_fst.fst.snd
  have hs : Measurable (fun z : RawInput X d i β T => drawSigns z.2 (signsOf z.1.1.2)) :=
    drawSigns_measurable measurable_snd ha.snd.snd.snd.snd.fst
  have hp := (recover_measurable (angle d i j)).comp
    (ha.snd.fst.prodMk (hs.prodMk ha.snd.snd.snd.fst))
  exact measurable_fst.fst.fst.prodMk (hp.prodMk (measurable_fst.snd.prodMk
    ((score_measurable_comp (coeff i) measurable_snd hs).prodMk ha.snd.snd.snd.snd.snd)))

variable (draw)

def branchTrial (i j : ℕ) : Program A (BranchInput X d i T) (Result (Space d)) :=
  (draw.pre (branchLatentInput i) (branchLatentInput_measurable i)).bind
    (((signals oracle δ (halfWidth d i) (bias i) (rows i)).pre
      (signalInput i) (signalInput_measurable i)).bind
        ((tailTrial oracle draw δ i j).pre (rawToTail i j) (rawToTail_measurable i j)))

def branch (i : ℕ) : Program A (BranchInput X d i T) (Result (Space d)) :=
  Program.select (fun x => x.2.1) measurable_snd.fst (branchTrial oracle draw δ i)

theorem branch_cap (i a b : ℕ) :
    a + (2*rows i + (b + 4 + (i+1)*(2*rows i))) ≤ a+b+workCap i := by
  unfold workCap
  nlinarith [Nat.zero_le (i*rows i)]

theorem branchScore_raw (L : Source d β T) (l : Space d → β → ℝ) (δ : ℝ)
    (i : ℕ) (t : BranchTape d i T) :
    let u := rawSignal l δ i t.2.1 (L.initialDraw i t) (colsOf t)
    L.branchScore l δ i t = score (coeff i) u (drawSigns u (signsOf t)) :=
  jointScore_raw l δ i t.1 t.2.1 (L.initialDraw i t) (colsOf t) (signsOf t)

end Compile

open Compile
namespace Request
variable [Nonempty A] (D : Request oracle draw f ν μ l δ ξ r B)
include D

theorem runs_branchTrial (x : X) (i : ℕ) (t : BranchTape d i T)
    (hr : (x,t) ∈ D.branchReady i) :
    (branchTrial oracle draw δ i t.1).RunsLE f (x,t)
      (report ((D.source x).branchJoint (l x) δ i t).1 ((D.source x).branchScore (l x) δ i t)
        (t ∈ (D.source x).branchOK (l x) δ i))
      ((D.source x).branchWork (l x) δ i t) := by
  let L := D.source x
  let v := L.initialDraw i t
  let u := rawSignal (l x) δ i t.2.1 v (colsOf t)
  let p := (L.branchJoint (l x) δ i t).1
  let s := score (coeff i) u (drawSigns u (signsOf t))
  have ht := D.runs_tailTrial i t.1 x p v s (tailOf t) hr.2
  have hw := D.runs_signals (halfWidth d i) (bias i) x (proposalCenter t.2.1 i) v (colsOf t)
  have hs : L.branchScore (l x) δ i t = s := branchScore_raw L (l x) δ i t
  change (branchTrial oracle draw δ i t.1).RunsLE f (x,t)
    (report p (L.branchScore (l x) δ i t) (t ∈ L.branchOK (l x) δ i))
    (L.branchFirst i t + L.branchSecond (l x) δ i t + workCap i)
  rw [hs]
  unfold branchTrial
  refine Program.RunsLE.mono ?_ (branch_cap _ _ _)
  refine Program.RunsLE.bind (y := v) ?_ (Program.RunsLE.bind (y := u) ?_ ?_)
  · exact D.runsDraw x (proposalCenter t.2.1 i) t.2.2.1 hr.1
  · exact hw
  · refine Program.RunsLE.pre (rawToTail_measurable i t.1) ?_
    exact ht

theorem runs_branch (x : X) (i : ℕ) (t : BranchTape d i T)
    (hr : (x,t) ∈ D.branchReady i) :
    (branch oracle draw δ i).RunsLE f (x,t)
      (report ((D.source x).branchJoint (l x) δ i t).1 ((D.source x).branchScore (l x) δ i t)
        (t ∈ (D.source x).branchOK (l x) δ i))
      ((D.source x).branchWork (l x) δ i t) := by
  obtain ⟨n,hn,h⟩ := D.runs_branchTrial x i t hr
  exact ⟨n,hn,Program.runs_select (u := fun z : BranchInput X d i T => z.2.1)
    measurable_snd.fst (branchTrial oracle draw δ i) h⟩

end Request
end GaussianTilts.Local
