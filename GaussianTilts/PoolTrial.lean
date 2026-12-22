module

public import GaussianTilts.PoolTarget
public import GaussianTilts.ProgramRepeat

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Paper.Balanced.Wrapper

namespace Try

variable {p : Plan} {b : Budget} {d j : ℕ} {F R : Type}
  [MeasurableSpace F] [MeasurableSpace R]
  {D : Routines d F R} {M : Data d F R} {f : E d → ℝ} {μ : Measure F} {ν : Measure R}

abbrev Tape (p : Plan) (d : ℕ) (F R : Type) := Start.Tape d F R × p.Ticket F

abbrev Input (p : Plan) (d : ℕ) (F : Type) := p.Ticket F × Signal d

def combine {X : Type} (x y : X) (g : Play.Trial p d F → X) (u : Input p d F) :=
  Sum.elim (fun _ => x) (Sum.elim (fun _ => y) (fun m => g (u.1,m))) u.2

theorem combine_m {X : Type} [MeasurableSpace X] (x y : X)
    {g : Play.Trial p d F → X} (hg : Measurable g) : Measurable (combine x y g) := by
  have h : Measurable (fun t : p.Ticket F × (E d ⊕ Mark d) =>
      Sum.elim (fun _ => y) (fun m => g (t.1,m)) t.2) :=
    Program.measurable_cases (W:=p.Ticket F × (E d ⊕ Mark d)) (e:=Prod.snd)
      (l:=fun _ => y) (r:=fun t => g (t.1.1,t.2)) measurable_snd measurable_const
      (hg.comp (measurable_fst.fst.prodMk measurable_snd))
  exact Program.measurable_cases (W:=Input p d F) (e:=Prod.snd) (l:=fun _ => x)
    (r:=fun t => Sum.elim (fun _ => y) (fun m => g (t.1.1,m)) t.2)
    measurable_snd measurable_const (h.comp (measurable_fst.fst.prodMk measurable_snd))

def value : Signal d → E d :=
  Sum.elim (fun _ => 0) (Sum.elim id (fun m => m.1.1))

theorem value_m (d : ℕ) : Measurable (value (d:=d)) :=
  measurable_const.sumElim (measurable_id.sumElim measurable_fst.fst)

def grant (hp : p.Valid) (M : Data d F R) := combine false true (Play.won hp M)

def bill (p : Plan) (M : Data d F R) := combine 0 0 (Play.paid p M)

def result (u : Play.Trial p d F × Bool) : Unit ⊕ E d :=
  if u.2 then .inr u.1.2.1.1 else .inl ()

theorem result_m (p : Plan) (d : ℕ) : Measurable (result (p:=p) (d:=d) (F:=F)) :=
  Measurable.ite (measurableSet_eq_fun measurable_snd measurable_const)
    (measurable_inr.comp measurable_fst.snd.fst.fst) measurable_const

def finish (hp : p.Valid) (D : Routines d F R) :
    Program (Query d) (Input p d F) (Unit ⊕ E d) :=
  Program.cases (Program.pure _ (fun _ => .inl ()) measurable_const)
    (Program.cases (Program.pure _ (fun t => .inr t.2) (measurable_inr.comp measurable_snd))
      ((Play.play hp D).map _ (result_m p d)))

theorem finish_run (hp : p.Valid) (h : Implements D f M μ ν) (u : Input p d F) :
    (finish hp D).RunsLE (f ∘ point) u
      (if grant hp M u then .inr (value u.2) else .inl ()) (bill p M u) := by
  rcases u with ⟨t,s|s|s⟩
  · change (Program.pure (Query d) (X:=p.Ticket F × Unit) (Y:=Unit ⊕ E d)
      (fun _ => .inl ()) measurable_const).RunsLE _ (t,s) (.inl ()) 0
    exact (Program.runs_pure _ _ _ _).le
  · change (Program.pure (Query d) (X:=p.Ticket F × E d) (Y:=Unit ⊕ E d)
      (fun u => .inr u.2) (measurable_inr.comp measurable_snd)).RunsLE _ (t,s) (.inr s) 0
    exact (Program.runs_pure _ _ _ _).le
  · exact (Play.play_run hp h (t,s)).map (result_m p d)

def program (hp : p.Valid) (D : Routines d F R) :
    Program (Query d) (Tape p d F R) (Unit ⊕ E d) :=
  ((Start.beginTrial hp D).pre Prod.fst measurable_fst).bind
    ((finish hp D).pre (fun t => (t.1.2,t.2)) (measurable_fst.snd.prodMk measurable_snd))

def input (hp : p.Valid) (M : Data d F R) (f : E d → ℝ) (t : Tape p d F R) :=
  (t.2,Start.output hp M f t.1)

def event (hp : p.Valid) (M : Data d F R) (f : E d → ℝ) :=
  {t | grant hp M (input hp M f t) = true}

def out (hp : p.Valid) (M : Data d F R) (f : E d → ℝ) (t : Tape p d F R) :=
  value (input hp M f t).2

def extra (hp : p.Valid) (M : Data d F R) (f : E d → ℝ) (t : Tape p d F R) :=
  bill p M (input hp M f t)

def cost (hp : p.Valid) (M : Data d F R) (f : E d → ℝ) (t : Tape p d F R) :=
  Start.cost hp M f t.1 + extra hp M f t

theorem input_m (hp : p.Valid) (M : Data d F R) (hf : Measurable f) :
    Measurable (input hp M f) :=
  measurable_snd.prodMk ((Start.output_m hp M hf).comp measurable_fst)

theorem event_m (hp : p.Valid) (M : Data d F R) (hf : Measurable f) :
    MeasurableSet (event hp M f) :=
  measurableSet_eq_fun ((combine_m false true (Play.won_m hp M)).comp (input_m hp M hf))
    measurable_const

theorem out_m (hp : p.Valid) (M : Data d F R) (hf : Measurable f) :
    Measurable (out hp M f) :=
  (value_m d).comp (input_m hp M hf).snd

theorem extra_m (hp : p.Valid) (M : Data d F R) (hf : Measurable f) :
    Measurable (extra hp M f) :=
  (combine_m 0 0 (Play.paid_m p M)).comp (input_m hp M hf)

theorem cost_m (hp : p.Valid) (M : Data d F R) (hf : Measurable f) :
    Measurable (cost hp M f) :=
  ((Start.cost_m hp M hf).comp measurable_fst).add (extra_m hp M hf)

theorem runs (hp : p.Valid) (h : Implements D f M μ ν) (t : Tape p d F R) :
    (program hp D).RunsLE (f ∘ point) t
      (Program.answer (event hp M f) (out hp M f) t) (cost hp M f t) := by
  have hu : Program.answer (event hp M f) (out hp M f) t =
      (if grant hp M (input hp M f t) then .inr (out hp M f t) else .inl ()) := by
    simp only [Program.answer,event,mem_ofPred_eq]
    split <;> simp_all
  rw [hu]
  exact (Program.RunsLE.pre measurable_fst (w:=t) (Start.runs hp h t.1)).bind
    (finish_run hp h (input hp M f t))

end Try

end GaussianTilts.Paper.Balanced.Wrapper
