module

public import GaussianTilts.LocalProgramSearch

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Local

/-! The compiled forward routine. It draws the latent variable at the
ancestor center, adaptively locates the first stop, and reads fresh
columns to evaluate the score there. -/

variable {d : ℕ} {A X β T : Type*} [MeasurableSpace A] [MeasurableSpace X]
  [MeasurableSpace β] [MeasurableSpace T]
  {oracle : Program A (X × Space d × β) ℝ} {draw : Program A (X × Space d × T) β}
  {f : A → ℝ} {ν : Measure β} {μ : Measure T} {l : X → Space d → β → ℝ}
  {δ ξ r B : ℝ}
namespace Compile
variable (oracle δ)

abbrev SelectedInput (X : Type*) (d : ℕ) (β : Type*) :=
  SearchInput X d β × Sheets d

def scoreInput (i : ℕ) (z : SelectedInput X d β × ℕ) : ArcInput X d β i :=
  (z.1.1.1,z.1.1.2.1,z.1.1.2.2.1,sheetAt z.1.2 i)

theorem scoreInput_measurable (i : ℕ) :
    Measurable (scoreInput (X := X) (d := d) (β := β) i) :=
  measurable_fst.fst.fst.prodMk (measurable_fst.fst.snd.fst.prodMk
    (measurable_fst.fst.snd.snd.fst.prodMk ((sheetAt_measurable d i).comp measurable_fst.snd)))

def selected (j : ℕ) : Program A (SelectedInput X d β) ℝ :=
  ((search oracle δ (lastLevel d) j (lastLevel d) 0).pre Prod.fst measurable_fst).bind
    (Program.select Prod.snd measurable_snd fun i =>
      (scoreValue oracle δ i (pathIndex (lastLevel d) j i)).pre
        (scoreInput i) (scoreInput_measurable i))

abbrev ForwardInput (X : Type*) (d : ℕ) (T : Type*) := X × Space d × ForwardTape d T

def forwardPair (z : ForwardInput X d T) := (z.2.1,z.2.2.1)
def forwardInterval (z : ForwardInput X d T) := z.2.2.2.1
def forwardLatentInput (z : ForwardInput X d T) :=
  (z.1,initialCenter (forwardPair z) (lastLevel d) (forwardInterval z),z.2.2.2.2.1)
def selectedInput (z : ForwardInput X d T × β) : SelectedInput X d β :=
  ((z.1.1,forwardPair z.1,z.2,z.1.2.2.2.2.2.1),z.1.2.2.2.2.2.2)

theorem forwardPair_measurable : Measurable (forwardPair (X := X) (d := d) (T := T)) :=
  measurable_snd.fst.prodMk measurable_snd.snd.fst

theorem forwardInterval_measurable :
    Measurable (forwardInterval (X := X) (d := d) (T := T)) := measurable_snd.snd.snd.fst

theorem forwardLatentInput_measurable :
    Measurable (forwardLatentInput (X := X) (d := d) (T := T)) :=
  measurable_fst.prodMk ((initialCenter_measurable (lastLevel d)
    forwardPair_measurable forwardInterval_measurable).prodMk measurable_snd.snd.snd.snd.fst)

theorem selectedInput_measurable :
    Measurable (selectedInput (X := X) (d := d) (β := β) (T := T)) :=
  (measurable_fst.fst.prodMk ((forwardPair_measurable.comp measurable_fst).prodMk
    (measurable_snd.prodMk measurable_fst.snd.snd.snd.snd.snd.fst))).prodMk
      measurable_fst.snd.snd.snd.snd.snd.snd

variable (draw)

def interior : Program A (ForwardInput X d T) ℝ :=
  (draw.pre forwardLatentInput forwardLatentInput_measurable).bind
    (Program.select (fun z => forwardInterval z.1) (forwardInterval_measurable.comp measurable_fst)
      (fun j => (selected oracle δ j).pre selectedInput selectedInput_measurable))

def forward : Program A (ForwardInput X d T) ℝ :=
  Program.branch {z | inside (forwardPair z)}
    (forwardPair_measurable (inside_measurable d)) (interior oracle draw δ)
    (Program.pure A (fun z => broadScore (forwardPair z))
      (broadScore_measurable.comp forwardPair_measurable))

theorem selected_cap (i : ℕ) : (i+1)*(2*rows i) + 2*rows i ≤ workCap i := by
  rw [workCap]
  nlinarith [Nat.zero_le (i*rows i)]

end Compile

open Compile
namespace Request
variable [Nonempty A] (D : Request oracle draw f ν μ l δ ξ r B)
include D

theorem runs_selected (j : ℕ) (x : X) (p : Pair d) (v : β) (a : Tests d) (b : Sheets d) :
    (selected oracle δ j).RunsLE f ((x,p,v,a),b) (selectedScore (l x) δ p j v a b)
      (workCap (firstStop (l x) δ p (lastLevel d) j v a)) := by
  let i := firstStop (l x) δ p (lastLevel d) j v a
  have hs := D.runs_find j x p v a (s := i) rfl
  have hc := D.runs_scoreValue i (pathIndex (lastLevel d) j i) x p v (sheetAt b i)
  unfold selected
  refine Program.RunsLE.mono (Program.RunsLE.bind (y := i) ?_ ?_) (selected_cap i)
  · exact hs
  · exact hc

theorem runs_interior (x : X) (w : Space d) (t : ForwardTape d T)
    (hr : (x,w,t) ∈ D.forwardReady) :
    (interior oracle draw δ).RunsLE f (x,w,t)
      ((D.source x).interiorScore (l x) δ (w,t.1) t.2)
      ((D.source x).interiorWork (l x) δ (w,t.1) t.2) := by
  let p := (w,t.1)
  let v := (D.source x).point p t.2
  have hd := D.runsDraw x (initialCenter p (lastLevel d) t.2.1) t.2.2.1 hr
  have hs := D.runs_selected t.2.1 x p v t.2.2.2.1 t.2.2.2.2
  unfold Compile.interior Source.interiorWork
  refine Program.RunsLE.bind (y := v) ?_ ?_
  · exact hd
  · exact hs

theorem runs_forward [SFinite ν] (x : X) (w : Space d) (t : ForwardTape d T)
    (hr : (x,w,t) ∈ D.forwardReady) :
    (forward oracle draw δ).RunsLE f (x,w,t) ((D.model x).S w t)
      ((D.model x).forwardWork w t) := by
  change Program.RunsLE _ _ _ ((D.source x).forwardScore (l x) δ w t)
    ((D.source x).forwardWork (l x) δ w t)
  unfold forward Source.forwardScore Source.forwardWork Source.forwardLatentWork Source.forwardOtherWork
  by_cases h : inside (w,t.1)
  · rw [ite_eq_left h,ite_eq_left h,ite_eq_left h]
    exact branch_yes h (D.runs_interior x w t hr)
  · rw [ite_eq_right h,ite_eq_right h,ite_eq_right h]
    refine branch_no h ?_
    exact (Program.runs_pure A f (g := fun z : ForwardInput X d T => broadScore (forwardPair z))
      (broadScore_measurable.comp forwardPair_measurable) _).le

end Request
end GaussianTilts.Local
