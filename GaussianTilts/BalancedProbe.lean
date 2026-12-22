module
public import GaussianTilts.BalancedPromote

@[expose] public section

/-! One scalar call per column. Both the marked draw and the ordinary forward step use this same program and the radius determined by the level. -/

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal BigOperators
noncomputable section
namespace GaussianTilts.Paper.Balanced.Wrapper

open Arc

variable {d : ℕ} {f : E d → ℝ}

abbrev Panel (d i : ℕ) := E d × Columns d (halfCount fast i)
abbrev Row (i : ℕ) := E (2 * halfCount fast i)

def request (i : ℕ) (j : Fin (2 * halfCount fast i)) (p : Panel d i) : Query d :=
  .inr (i,p.1,p.2 j)

theorem request_meas (i : ℕ) (j : Fin (2 * halfCount fast i)) :
    Measurable (request (d := d) i j) := by
  exact measurable_inr.comp (measurable_const.prodMk (measurable_fst.prodMk
    ((PiLp.continuous_apply 2 (fun _ => E d) j).measurable.comp measurable_snd)))

theorem requested_point (hd : 0 < d) (i : ℕ) (j : Fin (2 * halfCount fast i)) (p : Panel d i) :
    point (request i j p) = p.1 + Arc.scale fast d i • p.2 j ∧
      0.001 / √(d:ℝ) ≤ Arc.scale fast d i ∧ Arc.scale fast d i ≤ 0.0016 / √(d:ℝ) :=
  ⟨rfl,(scales.2 d hd i).1,(scales.2 d hd i).2.1⟩

def readOne (i : ℕ) (j : Fin (2 * halfCount fast i)) : Program (Query d) (Panel d i) ℝ :=
  (Program.query (request i j) (request_meas i j)).post
    (fun x => x / (width d i * √(size fast i : ℝ))) (measurable_id.div_const _)

def readPanel (i : ℕ) : Program (Query d) (Panel d i) (Row i) :=
  (Program.collectFin (2 * halfCount fast i) (readOne i)).post
    (WithLp.toLp 2) (PiLp.continuous_toLp 2 _).measurable

def result (f : E d → ℝ) (i : ℕ) (p : Panel d i) : Row i :=
  WithLp.toLp 2 (fun j => probe fast f i p.1 (p.2 j))

theorem readOne_runs (f : E d → ℝ) (i : ℕ) (j : Fin (2 * halfCount fast i))
    (p : Panel d i) :
    (readOne i j).Runs (f ∘ point) p (probe fast f i p.1 (p.2 j)) 1 :=
  (Program.runs_query (f ∘ point) (request_meas i j) p).post
    (g := fun x => x / (width d i * √(size fast i : ℝ))) (measurable_id.div_const _)

theorem readPanel_runs (f : E d → ℝ) (i : ℕ) (p : Panel d i) :
    (readPanel i).Runs (f ∘ point) p (result f i p) (size fast i) := by
  have h := Program.runs_collectFin (p := readOne i)
    (y := fun j => probe fast f i p.1 (p.2 j)) (w := fun _ => 1)
    (fun j => readOne_runs f i j p)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at h
  exact h.post (PiLp.continuous_toLp 2 _).measurable

def ordinaryPanel (i : ℕ) (x : Scene d) : Panel d i :=
  (center (track x) i (plane x i).1 (plane x i).2,
   projected (current x i).1 (tangent (track x) i (plane x i).1) (current x i).2)

theorem ordinaryPanel_meas (i : ℕ) : Measurable (ordinaryPanel (d := d) i) := by
  have he := (plane_meas (d := d) i).fst
  have hc : Measurable (fun x : Scene d => center (track x) i (plane x i).1 (plane x i).2) :=
    switch (j := fun x : Scene d => (plane x i).1)
      (F := fun j x => center (track x) i j (plane x i).2) he (fun _ => by
        have := track_meas (d := d)
        have := plane_meas (d := d) i
        unfold center position
        fun_prop)
  have ht : Measurable (fun x : Scene d => tangent (track x) i (plane x i).1) :=
    switch (j := fun x : Scene d => (plane x i).1)
      (F := fun j x => tangent (track x) i j) he
      (fun j => (Local.speed_cont _).measurable.comp track_meas)
  refine hc.prodMk ?_
  exact switch (j := fun x : Scene d => (current x i).1)
    (F := fun ε x => projected ε (tangent (track x) i (plane x i).1) (current x i).2)
    (current_meas i).fst (fun ε =>
      (Local.continuous_reconstruct (weight ε)).measurable.comp
        ((current_meas i).snd.prodMk ht))

def markedPanel (i : ℕ) (p : Branch d i) : Panel d i :=
  (precenter p.1.1.2 i p.1.2.1.1,p.1.2.2.1)

theorem markedPanel_meas (i : ℕ) : Measurable (markedPanel (d := d) i) :=
  (((measurable_const (a := cos (width d i))).smul measurable_fst.snd.fst.fst).add
    ((path_meas i).snd.comp measurable_fst.fst.snd)).prodMk measurable_fst.snd.snd.fst

def ordinaryRead (i : ℕ) : Program (Query d) (Scene d) (Row i) :=
  (readPanel i).pre (ordinaryPanel i) (ordinaryPanel_meas i)

def markedRead (i : ℕ) : Program (Query d) (Branch d i) (Row i) :=
  (readPanel i).pre (markedPanel i) (markedPanel_meas i)

theorem ordinaryRead_runs (f : E d → ℝ) (i : ℕ) (x : Scene d) :
    (ordinaryRead i).Runs (f ∘ point) x (entries f x i) (size fast i) :=
  readPanel_runs f i (ordinaryPanel i x)

theorem markedRead_runs (f : E d → ℝ) (i : ℕ) (p : Branch d i) :
    (markedRead i).Runs (f ∘ point) p (paid f i p.1) (size fast i) :=
  readPanel_runs f i (markedPanel i p)

end GaussianTilts.Paper.Balanced.Wrapper
