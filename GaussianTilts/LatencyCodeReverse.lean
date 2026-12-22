module

public import GaussianTilts.LatencyCodeBack

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Latency.Code

variable {Q E : Type} [MeasurableSpace Q] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] {g : E → ℝ}
  {f : Q → ℝ} {P : Program Q E ℝ}

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem labels_match {s : ℝ} (l : Lot) (hg : Continuous g) {z : E} (hz : 0 < g z) (G : E) :
    label s g z G = l ↔ tag s (g z) l.j = l ∧ event g z G l.j = true := by
  rw [event_iff hg hz]
  constructor
  · intro a
    have h : first g z G = l.j := congrArg Lot.j a
    exact ⟨h ▸ a,h⟩
  rintro ⟨a,h⟩
  rw [label,h]
  exact a

def memory (l : Lot) (g : E → ℝ) (G : E) (a : BackAux E l) : Stage l E :=
  ((G,a),queries l a.2.1 g a.2.2.1)

def proofData (l : Lot) (g : E → ℝ) (G : E) (a : BackAux E l) : Verified l E :=
  ((memory l g G a,g (result l g a)),event g (result l g a) G l.j,
    chosen l g (result l g a) a.1)

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem valid_iff {s B : ℝ} (hs : 1 ≤ s) (hB : 100000000000000000 ≤ B)
    (l : Lot) (hg : Continuous g) (G : E) (a : BackAux E l) :
    valid s B l (proofData l g G a) ↔ keep s B l g G a := by
  let z := result l g a
  change (high s B (g z) ∧ tag s (g z) l.j = l ∧ event g z G l.j = true ∧
    chosen l g z a.1 = a.2.1 ∧ award l a.2.1 g (height s g) a.2.2.1 a.2.2.2.1 a.2.2.2.2) ↔
    ((high s B (g z) ∧ label s g z G = l) ∧ chosen l g z a.1 = a.2.1) ∧
      award l a.2.1 g (height s g) a.2.2.1 a.2.2.2.1 a.2.2.2.2
  by_cases hz : high s B (g z)
  · rw [labels_match l hg (high_basic hs hB hz l.j).1]
    tauto
  exact iff_of_false (fun h => hz h.1) (fun h => hz h.1.1.1)

variable [Nonempty Q]

theorem controls_runs (s B : ℝ) (H : Reads P f g) (l : Lot) (G : E) (a : BackAux E l) :
    (controls s B P l).RunsLE f (memory l g G a,g (result l g a))
      (emit s B l (proofData l g G a)) (2*(l.j+1)+2*((l.N+1)*l.N)) := by
  let z := result l g a
  have u : (coarseBack P l).RunsLE f (memory l g G a,g z)
      (event g z G l.j) (2*(l.j+1)) := inspect_runs H z G l.j
  have v : (fineBack P l).RunsLE f (memory l g G a,g z)
      (chosen l g z a.1) (2*((l.N+1)*l.N)) := choose_runs H l z a.1
  exact (u.pair v).map (emit_m s B l)

theorem back_runs (s B : ℝ) (H : Reads P f g) (l : Lot) (G : E) (a : BackAux E l) :
    (backOne s B P l).RunsLE f (G,a) (emit s B l (proofData l g G a)) l.charge := by
  have u : (backReads P l).RunsLE f (G,a) (queries l a.2.1 g a.2.2.1) (4*l.m) :=
    readout_runs H l a.2.1 a.2.2.1
  have v : (P.pre (estimate l) (estimate_m l)).RunsLE f (memory l g G a)
      (g (result l g a)) 2 := H (result l g a)
  rw [show l.charge = 4*l.m+(2+(2*(l.j+1)+2*((l.N+1)*l.N))) by unfold Lot.charge; omega]
  exact u.bind (v.bind (controls_runs s B H l G a))

theorem reverse_runs {s B : ℝ} (hs : 1 ≤ s) (hB : 100000000000000000 ≤ B)
    (H : Reads P f g) (hg : Continuous g) (t : Back E) :
    (reverse s B P).RunsLE f t (answer s B g t) t.1.charge := by
  let a := Program.decode (backAuxLaw E t.1) t.2.2
  have he : answer s B g t = emit s B t.1 (proofData t.1 g t.2.1 a) := by
    apply Prod.ext
    · rfl
    have hv : valid s B t.1 (proofData t.1 g t.2.1 a) ↔ ok s B g t :=
      valid_iff hs hB t.1 hg t.2.1 a
    by_cases hk : ok s B g t
    · simp only [answer,emit,hk,hv.mpr hk,ite_true]
    · simp only [answer,emit,ite_eq_right hk,ite_eq_right (mt hv.mp hk)]
  rw [he]
  exact back_runs s B H t.1 t.2.1 a

end GaussianTilts.Latency.Code
