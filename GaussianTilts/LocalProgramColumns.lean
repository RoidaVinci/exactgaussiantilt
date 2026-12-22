module

public import GaussianTilts.LocalReady

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Local

/-! Actual scalar-oracle code for the central differences and the two
functions of them. The same array of responses is reused for drawing
the reverse signs and for reporting the reverse score. -/

variable {d : ℕ} {A X β T : Type*} [MeasurableSpace A] [MeasurableSpace X]
  [MeasurableSpace β] [MeasurableSpace T]
  {oracle : Program A (X × Space d × β) ℝ} {draw : Program A (X × Space d × T) β}
  {f : A → ℝ} {ν : Measure β} {μ : Measure T} {l : X → Space d → β → ℝ}
  {δ ξ r B : ℝ}

variable {m : ℕ}

namespace Compile
variable (oracle δ)

abbrev ColumnInput (X : Type*) (d : ℕ) (β : Type*) (m : ℕ) :=
  X × Space d × β × MatrixSample d m

def column (h : ℝ) (b : Fin m) : Program A (ColumnInput X d β m) ℝ :=
  let w := h * Real.sqrt m
  let plus := fun a : ColumnInput X d β m => (a.1,a.2.1+w • (a.2.2.2 b),a.2.2.1)
  let minus := fun a : ColumnInput X d β m => (a.1,a.2.1-w • (a.2.2.2 b),a.2.2.1)
  have hw : Measurable (fun a : ColumnInput X d β m => w • (a.2.2.2 b)) :=
    ((PiLp.continuous_apply _ _ b).measurable.comp
      (f := fun z : ColumnInput X d β m => z.2.2.2) measurable_snd.snd.snd).const_smul w
  have hplus : Measurable plus :=
    measurable_fst.prodMk ((measurable_snd.fst.add hw).prodMk measurable_snd.snd.fst)
  have hminus : Measurable minus :=
    measurable_fst.prodMk ((measurable_snd.fst.sub hw).prodMk measurable_snd.snd.fst)
  ((oracle.pre plus hplus).pair (oracle.pre minus hminus)).post
    (fun z => (z.1-z.2)/(2*δ*w)) ((measurable_fst.sub measurable_snd).div_const _)

def columns (h : ℝ) (m : ℕ) : Program A (ColumnInput X d β m) (Fin m → ℝ) :=
  Program.collect (column oracle δ h)

def scale (t : ℝ) (z : Fin m → ℝ) (b : Fin m) := t*z b/Real.sqrt m

theorem scale_measurable (t : ℝ) : Measurable (scale (m := m) t) :=
  Measurable.of_eval fun b => ((show Measurable (fun z : Fin m → ℝ => z b) from measurable_pi_apply b).const_mul t).div_const (Real.sqrt m)

def signals (h t : ℝ) (m : ℕ) : Program A (ColumnInput X d β m) (Fin m → ℝ) :=
  (columns oracle δ h m).post (scale t) (scale_measurable t)

abbrev ArcInput (X : Type*) (d : ℕ) (β : Type*) (i : ℕ) :=
  X × Pair d × β × Fresh d i

def arcColumns (i j : ℕ) (a : ArcInput X d β i) : ColumnInput X d β (rows i) :=
  (a.1,center a.2.1 i j,a.2.2.1,
    fresh (angle d i j) a.2.1 a.2.2.2.1 a.2.2.2.2)

theorem arcColumns_measurable (i j : ℕ) :
    Measurable (arcColumns (X := X) (d := d) (β := β) i j) :=
  measurable_fst.prodMk (((center_cont i j).measurable.comp measurable_snd.fst).prodMk
    (measurable_snd.snd.fst.prodMk ((fresh_measurable (m := rows i) (angle d i j)).comp
      (f := fun z : ArcInput X d β i => (z.2.1,z.2.2.2))
      (measurable_snd.fst.prodMk measurable_snd.snd.snd))))

def testValue (i j : ℕ) : Program A (ArcInput X d β i) ℝ :=
  ((columns oracle δ (halfWidth d i) (rows i)).pre (arcColumns i j)
    (arcColumns_measurable i j)).map (fun z => ∑ b, mode z.1.2.2.2.1 b * z.2 b) (by
      refine Finset.measurable_fun_sum _ (fun b _ => ?_)
      exact ((show Measurable (fun s : Signs (rows i) => mode s b) from
        Measurable.of_discrete).comp measurable_fst.snd.snd.snd.fst).mul
          ((measurable_pi_apply b).comp measurable_snd))

def scoreValue (i j : ℕ) : Program A (ArcInput X d β i) ℝ :=
  ((signals oracle δ (halfWidth d i) (bias i) (rows i)).pre (arcColumns i j)
    (arcColumns_measurable i j)).map (fun z => score (coeff i) z.2 z.1.2.2.2.1)
      (score_measurable_comp _ measurable_snd measurable_fst.snd.snd.snd.fst)

end Compile

open Compile
namespace Request
variable [Nonempty A] (D : Request oracle draw f ν μ l δ ξ r B)
include D

theorem runs_column (h : ℝ) (x : X) (u : Space d) (v : β)
    (V : MatrixSample d m) (b : Fin m) :
    (column oracle δ h b).RunsLE f (x,u,v,V) (response (l x) δ h u v V b) 2 := by
  let w := h * Real.sqrt m
  have hp := D.runsOracle x (u+w • V b) v
  have hn := D.runsOracle x (u-w • V b) v
  unfold column
  refine Program.RunsLE.post (g := fun z : ℝ × ℝ => (z.1-z.2)/(2*δ*w))
    (y := (l x (u+w • V b) v,l x (u-w • V b) v)) ?_
    ((measurable_fst.sub measurable_snd).div_const _)
  refine Program.RunsLE.pair (n := 1) (m := 1) ?_ ?_
  · exact hp
  · exact hn

theorem runs_columns (h : ℝ) (x : X) (u : Space d) (v : β) (V : MatrixSample d m) :
    (columns oracle δ h m).RunsLE f (x,u,v,V) (response (l x) δ h u v V) (2*m) := by
  have hh := Program.runsLE_collect (p := column oracle δ h)
    (y := response (l x) δ h u v V) (w := fun _ => 2) (D.runs_column h x u v V)
  simpa only [columns, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm m]
    using hh

theorem runs_signals (h t : ℝ) (x : X) (u : Space d) (v : β) (V : MatrixSample d m) :
    (signals oracle δ h t m).RunsLE f (x,u,v,V) (signal (l x) δ h t u v V) (2*m) :=
  (D.runs_columns h x u v V).post (scale_measurable t)

theorem runs_testValue (i j : ℕ) (x : X) (p : Pair d) (v : β) (a : Fresh d i) :
    (testValue oracle δ i j).RunsLE f (x,p,v,a)
      (arcTest (l x) δ p i j v a.1 a.2) (2*rows i) := by
  have hp := D.runs_columns (halfWidth d i) x (center p i j) v
    (fresh (angle d i j) p a.1 a.2)
  unfold testValue
  exact (Program.RunsLE.pre (arcColumns_measurable i j) (w := (x,p,v,a)) hp).map _

theorem runs_scoreValue (i j : ℕ) (x : X) (p : Pair d) (v : β) (a : Fresh d i) :
    (scoreValue oracle δ i j).RunsLE f (x,p,v,a)
      (arcScore (l x) δ p i j v a.1 a.2) (2*rows i) := by
  have hp := D.runs_signals (halfWidth d i) (bias i) x (center p i j) v
    (fresh (angle d i j) p a.1 a.2)
  unfold scoreValue
  exact (Program.RunsLE.pre (arcColumns_measurable i j) (w := (x,p,v,a)) hp).map _

end Request
end GaussianTilts.Local
