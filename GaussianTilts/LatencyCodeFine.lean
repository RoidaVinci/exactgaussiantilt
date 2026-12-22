module

public import GaussianTilts.LatencyCodeCoarse

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Latency.Code

variable {Q E : Type} [MeasurableSpace Q] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] {g : E → ℝ}
  {f : Q → ℝ} {P : Program Q E ℝ}

abbrev Fine (l : Lot) (E : Type) := E × ℝ × Grid l E
abbrev Matrix (l : Lot) (E : Type) := Fin l.N × Cloud l E

def one (P : Program Q E ℝ) (l : Lot) (i : Fin (l.N+1)) (j : Fin l.N) :
    Program Q (Fine l E) ℝ :=
  P.pre (fun p => smooth (vertex l i.val) p.1 (p.2.2 i j))
    (by unfold smooth; fun_prop)

def row (P : Program Q E ℝ) (l : Lot) (i : Fin (l.N+1)) : Program Q (Fine l E) ℝ :=
  (Program.collect (one P l i)).post (fun a => (∑ j, a j)/l.N) (by fun_prop)

def choose (P : Program Q E ℝ) (l : Lot) : Program Q (Fine l E) (Fin l.N) :=
  (Program.collect (row P l)).map (fun p => select l p.1.2.1 p.2)
    ((select_m l).comp (measurable_fst.snd.fst.prodMk measurable_snd))

def point (l : Lot) (t : Fin l.m) (b : Bool) (p : Matrix l E) :=
  Local.mix (readout l p.1 t b) p.2

theorem point_m (l : Lot) (t : Fin l.m) (b : Bool) : Measurable (point (E:=E) l t b) :=
  measurable_from_prod_countable_right fun i =>
    (Local.continuous_mix (readout l i t b)).measurable

def column (P : Program Q E ℝ) (l : Lot) (t : Fin l.m) : Program Q (Matrix l E) (Bool → ℝ) :=
  Program.collect fun b => P.pre (point l t b) (point_m l t b)
def readoutP (P : Program Q E ℝ) (l : Lot) :=
  Program.collect (column P l)

variable [Nonempty Q]

theorem row_runs (H : Reads P f g) (l : Lot) (z : E) (h : ℝ) (A : Grid l E)
    (i : Fin (l.N+1)) :
    (row P l i).RunsLE f (z,h,A) (table l g z A i) (2*l.N) := by
  let u := fun j => g (smooth (vertex l i.val) z (A i j))
  have a (j : Fin l.N) : (one P l i j).RunsLE f (z,h,A) (u j) 2 :=
    H (smooth (vertex l i.val) z (A i j))
  have b := Program.runsLE_collect (p:=one P l i) (w:=fun _ => 2) (y:=u) a
  rw [show (∑ _ : Fin l.N, (2:ℕ)) = 2*l.N by simp [Nat.mul_comm]] at b
  exact b.post (g:=fun v => (∑ j, v j)/l.N) (by fun_prop)

theorem choose_runs (H : Reads P f g) (l : Lot) (z : E) (A : Grid l E) :
    (choose P l).RunsLE f (z,g z,A) (chosen l g z A) (2*((l.N+1)*l.N)) := by
  have a := Program.runsLE_collect (p:=row P l) (w:=fun _ => 2*l.N)
    (y:=table l g z A) (row_runs H l z (g z) A)
  rw [show (∑ _ : Fin (l.N+1), 2*l.N) = 2*((l.N+1)*l.N) by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring] at a
  exact a.map (g:=fun p => select l p.1.2.1 p.2)
    ((select_m l).comp (measurable_fst.snd.fst.prodMk measurable_snd))

theorem column_runs (H : Reads P f g) (l : Lot) (i : Fin l.N) (V : Cloud l E) (t : Fin l.m) :
    (column P l t).RunsLE f (i,V) (queries l i g V t) 4 := by
  have a (b : Bool) : (P.pre (point l t b) (point_m l t b)).RunsLE f (i,V)
      (queries l i g V t b) 2 := H (point l t b (i,V))
  have h := Program.runsLE_collect (p:=fun b => P.pre (point l t b) (point_m l t b))
    (w:=fun _ => 2) (y:=queries l i g V t) a
  rw [show (∑ _ : Bool, (2:ℕ)) = 4 by decide] at h
  exact h

theorem readout_runs (H : Reads P f g) (l : Lot) (i : Fin l.N) (V : Cloud l E) :
    (readoutP P l).RunsLE f (i,V) (queries l i g V) (4*l.m) := by
  have h := Program.runsLE_collect (p:=column P l) (w:=fun _ => 4) (y:=queries l i g V)
    (column_runs H l i V)
  rw [show (∑ _ : Fin l.m, (4:ℕ)) = 4*l.m by simp [Nat.mul_comm]] at h
  exact h

end GaussianTilts.Latency.Code
