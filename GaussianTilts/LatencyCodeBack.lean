module

public import GaussianTilts.LatencyCodeForward
public import GaussianTilts.LatencyReturn

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Latency.Code

open Program (decode decode_measurable)

abbrev BackInput (l : Lot) (E : Type) := E × BackAux E l
abbrev Stage (l : Lot) (E : Type) := BackInput l E × Replies l
abbrev Data (l : Lot) (E : Type) := Stage l E × ℝ
abbrev Verified (l : Lot) (E : Type) := Data l E × Bool × Fin l.N

variable {Q E : Type} [MeasurableSpace Q] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] {g : E → ℝ}
  {f : Q → ℝ} {P : Program Q E ℝ}

def estimate (l : Lot) (p : Stage l E) :=
  Local.mix (mode l p.1.2.2.1 (tilted l p.2 p.1.2.2.2.2.1)) p.1.2.2.2.1

theorem estimate_m (l : Lot) : Measurable (estimate (E:=E) l) :=
  mix_m measurable_fst.snd.snd.fst
    (tilt_m measurable_snd measurable_fst.snd.snd.snd.snd.fst) measurable_fst.snd.snd.snd.fst

def valid (s B : ℝ) (l : Lot) (p : Verified l E) : Prop :=
  high s B p.1.2 ∧ tag s p.1.2 l.j = l ∧ p.2.1 = true ∧
    p.2.2 = p.1.1.1.2.2.1 ∧
    take l (2*s*p.1.2) (tilted l p.1.1.2 p.1.1.1.2.2.2.2.1) p.1.1.2 p.1.1.1.2.2.2.2.2

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem valid_m (s B : ℝ) (l : Lot) : MeasurableSet {p : Verified l E | valid s B l p} := by
  have ht : Measurable (fun p : Verified l E => 2*s*p.1.2) :=
    measurable_const.mul measurable_fst.snd
  have hk : Measurable (fun p : Verified l E => tag s p.1.2 l.j) :=
    (tag_m s).comp (measurable_fst.snd.prodMk measurable_const)
  have h := take_m (l:=l) ht
    (tilt_m measurable_fst.fst.snd measurable_fst.fst.fst.snd.snd.snd.snd.fst)
    measurable_fst.fst.snd measurable_fst.fst.fst.snd.snd.snd.snd.snd
  exact (measurableSet_lt measurable_const ht).inter ((hk (measurableSet_singleton l)).inter
    ((measurable_snd.fst (measurableSet_singleton true)).inter
      ((measurableSet_eq_fun measurable_snd.snd measurable_fst.fst.fst.snd.snd.fst).inter h)))

open scoped Classical in
def emit (s B : ℝ) (l : Lot) (p : Verified l E) : E × Bool :=
  (estimate l p.1.1, if valid s B l p then true else false)

theorem emit_m (s B : ℝ) (l : Lot) : Measurable (emit (E:=E) s B l) := by
  classical
  unfold emit
  refine Measurable.prodMk ((estimate_m l).comp measurable_fst.fst) ?_
  exact Measurable.ite (valid_m s B l) measurable_const measurable_const

def coarseBack (P : Program Q E ℝ) (l : Lot) : Program Q (Data l E) Bool :=
  (inspect P l.j).pre (fun p => (estimate l p.1,p.2,p.1.1.1))
    (((estimate_m l).comp measurable_fst).prodMk
      (measurable_snd.prodMk measurable_fst.fst.fst))

def fineBack (P : Program Q E ℝ) (l : Lot) : Program Q (Data l E) (Fin l.N) :=
  (choose P l).pre (fun p => (estimate l p.1,p.2,p.1.1.2.1))
    (((estimate_m l).comp measurable_fst).prodMk
      (measurable_snd.prodMk measurable_fst.fst.snd.fst))

def controls (s B : ℝ) (P : Program Q E ℝ) (l : Lot) : Program Q (Data l E) (E × Bool) :=
  ((coarseBack P l).pair (fineBack P l)).map (emit s B l) (emit_m s B l)

def backReads (P : Program Q E ℝ) (l : Lot) : Program Q (BackInput l E) (Replies l) :=
  (readoutP P l).pre (fun p => (p.2.2.1,p.2.2.2.1))
    (measurable_snd.snd.fst.prodMk measurable_snd.snd.snd.fst)

def backOne (s B : ℝ) (P : Program Q E ℝ) (l : Lot) : Program Q (BackInput l E) (E × Bool) :=
  (backReads P l).bind ((P.pre (estimate l) (estimate_m l)).bind (controls s B P l))

def reverseAt (s B : ℝ) (P : Program Q E ℝ) (l : Lot) : Program Q (Back E) (E × Bool) :=
  (backOne s B P l).pre (fun p => (p.2.1,decode (backAuxLaw E l) p.2.2))
    (measurable_snd.fst.prodMk ((decode_measurable _).comp measurable_snd.snd))

def reverse (s B : ℝ) (P : Program Q E ℝ) : Program Q (Back E) (E × Bool) :=
  Program.select Prod.fst measurable_fst (reverseAt s B P)

open scoped Classical in
def answer (s B : ℝ) (g : E → ℝ) (t : Back E) : E × Bool :=
  (out g t, if ok s B g t then true else false)

theorem answer_m (s B : ℝ) (hg : Measurable g) : Measurable (answer s B g) := by
  classical
  unfold answer
  exact (out_m hg).prodMk (Measurable.ite (ok_m s B hg) measurable_const measurable_const)

end GaussianTilts.Latency.Code
