module

public import GaussianTilts.LatencyCodeVerify

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Latency.Code

abbrev Known (E : Type) := (E × Front E) × ℝ

def initial (p : Known E) : Input E := (p.1.1,p.2,p.1.2.1)

theorem initial_m {E : Type} [MeasurableSpace E] : Measurable (initial (E:=E)) :=
  measurable_fst.fst.prodMk (measurable_snd.prodMk measurable_fst.snd.fst)

def fail (v : Bool × Bool) := v.1 && !v.2

variable {Q E : Type} [MeasurableSpace Q] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] {g : E → ℝ}
  {f : Q → ℝ} {P : Program Q E ℝ}

def arm (P : Program Q E ℝ) (l : Lot) : Program Q (Known E × ℕ) Bool :=
  (auxiliary P l).pre (fun p => (p.1.1.1,p.1.2,p.1.1.2.2))
    (measurable_fst.fst.fst.prodMk (measurable_fst.snd.prodMk measurable_fst.fst.snd.snd))

def armAt (s : ℝ) (P : Program Q E ℝ) : Program Q (Known E × ℕ) Bool :=
  Program.select (fun p => tag s p.1.2 p.2)
    ((tag_m s).comp (measurable_fst.snd.prodMk measurable_snd)) (arm P)

def report (s : ℝ) (P : Program Q E ℝ) : Program Q (Known E × ℕ) (ℕ × Bool) :=
  (armAt s P).map (fun p => (p.1.2,p.2)) (measurable_fst.snd.prodMk measurable_snd)

variable [Nonempty Q]

def full (s : ℝ) (P : Program Q E ℝ) : Program Q (E × Front E) (ℕ × Bool) :=
  (P.pre Prod.fst measurable_fst).bind (((search P).pre initial initial_m).bind (report s P))

def bounded (s : ℝ) (P : Program Q E ℝ) (j : ℕ) : Program Q (Known E) Bool :=
  (((inspect P j).pre initial initial_m).pair
    ((armAt s P).pre (fun p => (p,j)) (measurable_id.prodMk measurable_const))).post
      fail (measurable_of_countable _)

def test (s : ℝ) (P : Program Q E ℝ) (j : ℕ) : Program Q (E × Front E) Bool :=
  (P.pre Prod.fst measurable_fst).bind (bounded s P j)

theorem arm_runs (s : ℝ) (H : Reads P f g) (z : E) (t : Front E) (j : ℕ) :
    (armAt s P).RunsLE f (((z,t),g z),j) (verdict (tag s (g z) j) g z t.2)
      (fee (tag s (g z) j)) :=
  auxiliary_runs H (tag s (g z) j) z t.2

theorem report_runs (s : ℝ) (H : Reads P f g) (z : E) (t : Front E) (j : ℕ) :
    (report s P).RunsLE f (((z,t),g z),j) (j,verdict (tag s (g z) j) g z t.2)
      (fee (tag s (g z) j)) :=
  (arm_runs s H z t j).map (g:=fun p => (p.1.2,p.2))
    (measurable_fst.snd.prodMk measurable_snd)

theorem charge_eq (l : Lot) : l.charge = 2 + (2*(l.j+1) + fee l) := by
  unfold fee Lot.charge
  omega

theorem full_runs (s : ℝ) (H : Reads P f g) (hg : Continuous g) {z : E} (hz : 0 < g z)
    (t : Front E) :
    (full s P).RunsLE f (z,t) (record s g z t) (label s g z t.1).charge := by
  have a : (P.pre Prod.fst measurable_fst).RunsLE f (z,t) (g z) 2 := H z
  have b : ((search P).pre initial initial_m).RunsLE f ((z,t),g z)
      (first g z t.1) (2*(first g z t.1+1)) :=
    search_runs H hg hz t.1
  rw [charge_eq]
  exact a.bind (b.bind (report_runs s H z t (first g z t.1)))

theorem bounded_runs (s : ℝ) (H : Reads P f g) (z : E) (t : Front E) (j : ℕ) :
    (bounded s P j).RunsLE f ((z,t),g z)
      (fail (event g z t.1 j,verdict (tag s (g z) j) g z t.2))
      (2*(j+1)+fee (tag s (g z) j)) := by
  have a : ((inspect P j).pre initial initial_m).RunsLE f ((z,t),g z)
      (event g z t.1 j) (2*(j+1)) := inspect_runs H z t.1 j
  have b : ((armAt s P).pre (fun p => (p,j)) (measurable_id.prodMk measurable_const)).RunsLE
      f ((z,t),g z) (verdict (tag s (g z) j) g z t.2) (fee (tag s (g z) j)) :=
    arm_runs s H z t j
  exact (a.pair b).post (measurable_of_countable fail)

theorem test_runs (s : ℝ) (H : Reads P f g) (hg : Continuous g) {z : E} (hz : 0 < g z)
    (t : Front E) (j : ℕ) :
    (test s P j).RunsLE f (z,t) (decide (record s g z t = (j,false)))
      (tag s (g z) j).charge := by
  have a : (P.pre Prod.fst measurable_fst).RunsLE f (z,t) (g z) 2 := H z
  have e : decide (record s g z t = (j,false)) =
      fail (event g z t.1 j,verdict (tag s (g z) j) g z t.2) := by
    apply Bool.eq_iff_iff.mpr
    by_cases h : first g z t.1 = j <;> simp [fail,event_iff hg hz,record,label,h]
  rw [e,charge_eq]
  exact a.bind (bounded_runs s H z t j)

end GaussianTilts.Latency.Code
