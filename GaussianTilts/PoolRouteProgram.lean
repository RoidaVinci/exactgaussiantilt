module

public import GaussianTilts.PoolExchange

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Paper.Balanced.Wrapper

abbrev Signal (d : ℕ) := Unit ⊕ E d ⊕ Mark d

namespace Leave

variable {p : Plan} {b : Budget} {d j : ℕ} {F R : Type}
  [MeasurableSpace F] [MeasurableSpace R]
  {D : Routines d F R} {M : Data d F R} {f : E d → ℝ} {μ : Measure F} {ν : Measure R}

abbrev Ordinary (d : ℕ) (F : Type) := Deck d × F
abbrev ordinaryLaw (d : ℕ) (μ : Measure F) := (drawLaw d).prod μ

def calls (d : ℕ) : Program (Query d) (Deck d) Values :=
  Program.collect fun i => Program.query (fun v => .inl (v.1 i))
    (measurable_inl.comp ((measurable_pi_apply i).comp measurable_fst))

theorem calls_run (f : E d → ℝ) (v : Deck d) :
    (calls d).RunsLE (f ∘ point) v (values f v.1) 17 := by
  have he : (∑ _ : Index, (1:ℕ)) = 17 := by simp [Index]
  rw [← he]
  exact Program.runsLE_collect fun i =>
    (Program.runs_query (f ∘ point) (a:=fun v : Deck d => Sum.inl (v.1 i)) _ v).le

def inspect (hp : p.Valid) (d : ℕ) := (calls d).map _ (choose_m hp d)

theorem inspect_run (hp : p.Valid) (f : E d → ℝ) (v : Deck d) :
    (inspect hp d).RunsLE (f ∘ point) v (selected hp f v) 17 :=
  (calls_run f v).map _

def plainProgram (D : Routines d F R) : Program (Query d) (F × (Pool d × ℝ)) (Signal d) :=
  (D.forward.pre (fun u => (u.2.1,u.1)) (measurable_snd.fst.prodMk measurable_fst)).map
    (fun t => .inr (.inr (t.1.2.1,t.1.2.2,t.2))) (measurable_inr.comp
      (measurable_inr.comp (measurable_fst.snd.fst.prodMk
        (measurable_fst.snd.snd.prodMk measurable_snd))))

def directProgram (d : ℕ) (F : Type) [MeasurableSpace F] :
    Program (Query d) (F × E d) (Signal d) :=
  Program.pure _ (fun t => .inr (.inl t.2)) (measurable_inr.comp
    (measurable_inl.comp measurable_snd))

def rejectProgram (d : ℕ) (F : Type) [MeasurableSpace F] :
    Program (Query d) (F × Unit) (Signal d) :=
  Program.pure _ (fun _ => .inl ()) measurable_const

def process (D : Routines d F R) : Program (Query d) (F × Route d) (Signal d) :=
  Program.cases (rejectProgram d F) (Program.cases (directProgram d F) (plainProgram D))

def returnTo (M : Data d F R) (t : F × Route d) : Signal d :=
  Sum.elim (fun _ => .inl ()) (fun r => .inr
    (Sum.elim Sum.inl (fun y => .inr (y.1,y.2,M.S y.1 t.1)) r)) t.2

def bill (M : Data d F R) (t : F × Route d) : ℕ :=
  Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) (fun y => M.c y.1 t.1)) t.2

theorem returnTo_m (M : Data d F R) : Measurable (returnTo M) := by
  have h : Measurable (fun t : F × (E d ⊕ Pool d × ℝ) =>
      Sum.elim Sum.inl (fun y => Sum.inr (y.1,y.2,M.S y.1 t.1)) t.2) := by
    exact Program.measurable_cases (W:=F × (E d ⊕ Pool d × ℝ)) (e:=Prod.snd)
      (l:=fun t => Sum.inl t.2) (r:=fun t => Sum.inr (t.2.1,t.2.2,M.S t.2.1 t.1.1))
      measurable_snd (measurable_inl.comp measurable_snd) (measurable_inr.comp
        (measurable_snd.fst.prodMk (measurable_snd.snd.prodMk
          (M.measurableS.comp (measurable_snd.fst.prodMk measurable_fst.fst)))))
  exact Program.measurable_cases (W:=F × Route d) (Z:=Signal d) (e:=Prod.snd)
    (l:=fun _ => .inl ()) (r:=fun t => .inr (Sum.elim Sum.inl
      (fun y => Sum.inr (y.1,y.2,M.S y.1 t.1.1)) t.2)) measurable_snd measurable_const
    (measurable_inr.comp (h.comp (measurable_fst.fst.prodMk measurable_snd)))

theorem bill_m (M : Data d F R) : Measurable (bill M) := by
  have h : Measurable (fun t : F × (E d ⊕ Pool d × ℝ) =>
      Sum.elim (fun _ => 0) (fun y => M.c y.1 t.1) t.2) :=
    Program.measurable_cases (W:=F × (E d ⊕ Pool d × ℝ)) (Z:=ℕ) (e:=Prod.snd)
      (l:=fun _ => 0) (r:=fun t => M.c t.2.1 t.1.1) measurable_snd measurable_const
      (M.measurableC.comp (measurable_snd.fst.prodMk measurable_fst.fst))
  exact Program.measurable_cases (W:=F × Route d) (Z:=ℕ) (e:=Prod.snd)
    (l:=fun _ => 0) (r:=fun t => Sum.elim (fun _ => 0)
      (fun y => M.c y.1 t.1.1) t.2) measurable_snd measurable_const
    (h.comp (measurable_fst.fst.prodMk measurable_snd))

theorem process_run (h : Implements D f M μ ν) (t : F × Route d) :
    (process D).RunsLE (f ∘ point) t (returnTo M t) (bill M t) := by
  rcases t with ⟨u,x|x|x⟩
  · change (rejectProgram d F).RunsLE _ (u,x) (.inl ()) 0
    exact (Program.runs_pure _ _ _ _).le
  · change (directProgram d F).RunsLE _ (u,x) (.inr (.inl x)) 0
    exact (Program.runs_pure _ _ _ _).le
  · change (plainProgram D).RunsLE _ (u,x) (.inr (.inr (x.1,x.2,M.S x.1 u))) (M.c x.1 u)
    have he : (D.forward.pre (fun t : F × Pool d × ℝ => (t.2.1,t.1))
        (measurable_snd.fst.prodMk measurable_fst)).RunsLE (f ∘ point)
        (u,x) (M.S x.1 u) (M.c x.1 u) := h.forward x.1 u
    exact he.map _

def ordinary (hp : p.Valid) (D : Routines d F R) :
    Program (Query d) (Ordinary d F) (Signal d) :=
  ((inspect hp d).pre Prod.fst measurable_fst).bind
    ((process D).pre (fun p => (p.1.2,p.2)) (measurable_fst.snd.prodMk measurable_snd))

def output (hp : p.Valid) (M : Data d F R) (f : E d → ℝ) (t : Ordinary d F) :=
  returnTo M (t.2,selected hp f t.1)

def extra (hp : p.Valid) (M : Data d F R) (f : E d → ℝ) (t : Ordinary d F) :=
  bill M (t.2,selected hp f t.1)

theorem output_m (hp : p.Valid) (M : Data d F R) (hf : Measurable f) :
    Measurable (output hp M f) :=
  (returnTo_m M).comp (measurable_snd.prodMk ((selected_m hp hf).comp measurable_fst))

theorem extra_m (hp : p.Valid) (M : Data d F R) (hf : Measurable f) :
    Measurable (extra hp M f) :=
  (bill_m M).comp (measurable_snd.prodMk ((selected_m hp hf).comp measurable_fst))

theorem ordinary_run (hp : p.Valid) (h : Implements D f M μ ν) (t : Ordinary d F) :
    (ordinary hp D).RunsLE (f ∘ point) t (output hp M f t) (17+extra hp M f t) := by
  exact (Program.RunsLE.pre measurable_fst (w:=t) (inspect_run hp f t.1)).bind
    (process_run h (t.2,selected hp f t.1))

end Leave

end GaussianTilts.Paper.Balanced.Wrapper
