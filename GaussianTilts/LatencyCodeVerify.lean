module

public import GaussianTilts.LatencyCodeFine

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Latency.Code

open Local (Signs reconstruct)
open Program (decode decode_measurable)

variable {Q E : Type} [MeasurableSpace Q] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] {g : E → ℝ}
  {f : Q → ℝ} {P : Program Q E ℝ}

abbrev Test (l : Lot) (E : Type) := E × ℝ × Aux E l

def project (l : Lot) (p : Test l E × Fin l.N) : Matrix l E :=
  (p.2, reconstruct (mode l p.2 p.1.2.2.2.1) p.1.2.2.2.2 p.1.1)

set_option maxHeartbeats 500000 in
theorem project_m (l : Lot) : Measurable (project (E:=E) l) := by
  have a : Measurable (fun p : (Fin l.N × Signs l.m) × (Cloud l E × E) =>
      reconstruct (mode l p.1.1 p.1.2) p.2.1 p.2.2) :=
    measurable_from_prod_countable_right fun q =>
      (Local.continuous_reconstruct (mode l q.1 q.2)).measurable
  have b : Measurable (fun p : Test l E × Fin l.N =>
      ((p.2,p.1.2.2.2.1),(p.1.2.2.2.2,p.1.1))) :=
    (measurable_snd.prodMk measurable_fst.snd.snd.snd.fst).prodMk
      (measurable_fst.snd.snd.snd.snd.prodMk measurable_fst.fst)
  unfold project
  refine measurable_snd.prodMk ?_
  simpa only [Function.comp_def] using a.comp b

open scoped Classical in
def check (l : Lot) (p : (Test l E × Fin l.N) × Replies l) :=
  if accepts l p.1.1.2.2.2.1 p.2 then true else false

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem check_m (l : Lot) : Measurable (check (E:=E) l) := by
  classical
  unfold check
  refine Measurable.ite ?_ measurable_const measurable_const
  exact measurableSet_le measurable_const
    ((ratio_m l).comp (measurable_fst.fst.snd.snd.snd.fst.prodMk measurable_snd))

def compare (P : Program Q E ℝ) (l : Lot) : Program Q (Test l E × Fin l.N) Bool :=
  ((readoutP P l).pre (project l) (project_m l)).map (check l) (check_m l)

def verify (P : Program Q E ℝ) (l : Lot) : Program Q (Test l E) Bool :=
  ((choose P l).pre (fun p => (p.1,p.2.1,p.2.2.1))
    (measurable_fst.prodMk (measurable_snd.fst.prodMk measurable_snd.snd.fst))).bind (compare P l)

def auxiliary (P : Program Q E ℝ) (l : Lot) : Program Q (E × ℝ × ℝ) Bool :=
  (verify P l).pre (fun p => (p.1,p.2.1,decode (auxLaw E l) p.2.2))
    (measurable_fst.prodMk (measurable_snd.fst.prodMk
      ((decode_measurable _).comp measurable_snd.snd)))

def fee (l : Lot) := 2*((l.N+1)*l.N)+4*l.m

variable [Nonempty Q]

theorem compare_runs (H : Reads P f g) (l : Lot) (z : E) (a : Aux E l) (i : Fin l.N) :
    (compare P l).RunsLE f ((z,g z,a),i)
      (check l (((z,g z,a),i),replies l i g z a.2.1 a.2.2)) (4*l.m) := by
  have h : ((readoutP P l).pre (project l) (project_m l)).RunsLE f ((z,g z,a),i)
      (replies l i g z a.2.1 a.2.2) (4*l.m) :=
    readout_runs H l i (reconstruct (mode l i a.2.1) a.2.2 z)
  exact h.map (check_m l)

theorem auxiliary_runs (H : Reads P f g) (l : Lot) (z : E) (u : ℝ) :
    (auxiliary P l).RunsLE f (z,g z,u) (verdict l g z u) (fee l) := by
  let a := decode (auxLaw E l) u
  have h : ((choose P l).pre (fun p : Test l E => (p.1,p.2.1,p.2.2.1))
      (measurable_fst.prodMk (measurable_snd.fst.prodMk measurable_snd.snd.fst))).RunsLE
      f (z,g z,a) (chosen l g z a.1) (2*((l.N+1)*l.N)) :=
    choose_runs H l z a.1
  exact h.bind (compare_runs H l z a (chosen l g z a.1))

end GaussianTilts.Latency.Code
