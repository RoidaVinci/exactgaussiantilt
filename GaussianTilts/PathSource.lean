module

public import GaussianTilts.PathPilot

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section

namespace GaussianTilts.Path

/-! Programs supplied to the local record. A short step calls the recursive
sampler on its translated latent oracle. A terminal step uses a singleton
latent space, with no queries or randomization in the latent draw. -/

open Allocation Pilot

variable {d : ℕ} {B s h n ξ r D : ℝ} {f : Space d → ℝ} {P : Sampler d}

def latentProgram (P : Sampler d) (B s h : ℝ) :
    Program (Space d) (Space d × Space d × ℝ) (Space d) :=
  (derivedProgram P (suffixPoint B s h) (suffixPoint_m d B s h)).pre
    (fun z => ((z.1,z.2.1),z.2.2)) (by fun_prop)

def potentialProgram (d : ℕ) (B s h : ℝ) :
    Program (Space d) (Space d × Space d × Space d) ℝ :=
  Program.query (fun z => shift B (s+h) (move B h z.1 z.2.1) z.2.2) (by fun_prop)

theorem potential_runs (f : Space d → ℝ) (B s h : ℝ) (x w v : Space d) :
    (potentialProgram d B s h).RunsLE f (x,w,v) (l f B s h x w v) 1 := by
  unfold potentialProgram
  exact (Program.runs_query f _ _).le

def latentReady (P : Sampler d) (f : Space d → ℝ) (B s h : ℝ) :=
  {z : Space d × Space d × ℝ | P.Terminates (l f B s h z.1 z.2.1) z.2.2}

theorem latent_param (hf : Measurable f) (B s h : ℝ) :
    Measurable (Function.uncurry (fun z : Space d × Space d × ℝ =>
      l f B s h z.1 z.2.1)) :=
  (l_joint hf _ _ _).comp
    (measurable_fst.fst.prodMk (measurable_fst.snd.fst.prodMk measurable_snd))

theorem latentReady_m (P : Sampler d) (hf : Measurable f) (B s h : ℝ) :
    MeasurableSet (latentReady P f B s h) :=
  Parameters.terminates P (latent_param hf _ _ _) measurable_snd.snd

theorem latentDraw_m (P : Sampler d) (hf : Measurable f) (B s h : ℝ) :
    Measurable (fun z : Space d × Space d × ℝ =>
      P.out (l f B s h z.1 z.2.1) z.2.2) :=
  Parameters.out P (latent_param hf _ _ _) measurable_snd.snd

theorem latentWork_m (P : Sampler d) (hf : Measurable f) (B s h : ℝ) :
    Measurable (fun z : Space d × Space d × ℝ =>
      P.count (l f B s h z.1 z.2.1) z.2.2) :=
  Parameters.count P (latent_param hf _ _ _) measurable_snd.snd

def latentSource (P : Sampler d) (hf : Measurable f) (B s h : ℝ) (x : Space d) :
    Local.Source d (Space d) ℝ where
  draw w t := P.out (l f B s h x w) t
  work w t := P.count (l f B s h x w) t
  measurableDraw := by
    change Measurable (fun z : Space d × ℝ => P.out (l f B s h x z.1) z.2)
    exact (latentDraw_m P hf B s h).comp (f := fun z : Space d × ℝ => (x,z)) (measurable_const.prodMk measurable_id)
  measurableWork := by
    change Measurable (fun z : Space d × ℝ => P.count (l f B s h x z.1) z.2)
    exact (latentWork_m P hf B s h).comp (f := fun z : Space d × ℝ => (x,z)) (measurable_const.prodMk measurable_id)

theorem latent_runs (hf : Measurable f) (x w : Space d) (t : ℝ)
    (ht : (x,w,t) ∈ latentReady P f B s h) :
    (latentProgram P B s h).RunsLE f (x,w,t)
      ((latentSource P hf B s h x).draw w t) ((latentSource P hf B s h x).work w t) := by
  have hu : P.asProgram.Runs (l f B s h x w) t (P.out (l f B s h x w) t)
      (P.count (l f B s h x w) t) := Policy.runs_asProgram ht
  have hv := Program.Runs.pre (w := ((x,w),t)) measurable_snd hu
  exact (hv.translate (f := f) (queryPoint_m (suffixPoint_m d B s h))
    measurable_snd (fun _ => rfl)).le

namespace Segment
variable (H : Segment B s h n)
include H

theorem latent_full (hf : IsObserved B ξ f) (hP : ExactOn P (B-s-h) ξ r D)
    (x w : Space d) :
    ∀ᵐ t ∂seedLaw, (x,w,t) ∈ latentReady P f B s h :=
  (hP _ (H.after hf x w)).1

theorem latent_exact (hf : IsObserved B ξ f) (hP : ExactOn P (B-s-h) ξ r D)
    (x : Space d) :
    (latentSource P hf.1 B s h x).Exact (gaussian d) seedLaw (l f B s h x) := by
  intro w
  have ho := H.after hf x w
  exact ⟨P.out_measurable ho.1,(hP _ ho).2.1⟩

theorem latent_cost (hf : IsObserved B ξ f) (hP : ExactOn P (B-s-h) ξ r D) (hr : 1 ≤ r)
    (x w : Space d) :
    queryCost seedLaw ((latentSource P hf.1 B s h x).work w) r ≤
      ENNReal.ofReal (D * scale (B-s-h)) :=
  (queryCost_eq seedLaw (P.count_measurable (H.after hf x w).1)
    (zero_lt_one.trans_le hr)).trans_le (hP _ (H.after hf x w)).2.2

end Segment

def noSource (d : ℕ) : Local.Source d Unit Unit where
  draw _ _ := ()
  work _ _ := 0
  measurableDraw := measurable_const
  measurableWork := measurable_const

theorem noSource_exact (l : Space d → Unit → ℝ) :
    (noSource d).Exact (Measure.dirac ()) (Measure.dirac ()) l := by
  intro w
  have he : l w = fun _ => l w () := by funext a; cases a; rfl
  rw [he,tilted_const]
  exact MeasurePreserving.id _

theorem noSource_cost (hr : 1 ≤ r) (w : Space d) :
    queryCost (Measure.dirac ()) ((noSource d).work w) r ≤ ENNReal.ofReal 0 := by
  change queryCost (Measure.dirac ()) (fun _ => 0) r ≤ _
  rw [queryCost_const _ _ (zero_lt_one.trans_le hr)]
  simp

def noProgram (A X : Type) [MeasurableSpace A] [MeasurableSpace X] (d : ℕ) :
    Program A (X × Space d × Unit) Unit := Program.pure A (fun _ => ()) measurable_const

theorem no_runs {A X : Type} [MeasurableSpace A] [MeasurableSpace X] [Nonempty A]
    (f : A → ℝ) (x : X) (w : Space d) (t : Unit) :
    (noProgram A X d).RunsLE f (x,w,t) ((noSource d).draw w t) ((noSource d).work w t) :=
  (Program.runs_pure A f measurable_const _).le

def terminalProgram (d : ℕ) (B h : ℝ) :
    Program (Space d) (Space d × Space d × Unit) ℝ :=
  Program.query (fun z => move B h z.1 z.2.1) (by fun_prop)

theorem terminal_runs (f : Space d → ℝ) (B h : ℝ) (x w : Space d) (v : Unit) :
    (terminalProgram d B h).RunsLE f (x,w,v) (terminal f B h x w v) 1 := by
  unfold terminalProgram
  exact (Program.runs_query f _ _).le

end GaussianTilts.Path
