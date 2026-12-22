module

public import GaussianTilts.LatencyLift
public import GaussianTilts.LatencyLottery

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Latency

open Local (Signs mix)
open Program (decode decode_law decode_measurable)

abbrev BackAux (E : Type) (l : Lot) :=
  Grid l E × Fin l.N × Cloud l E × ℝ × unitInterval
abbrev Back (E : Type) := Lot × E × ℝ

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] {g : E → ℝ}

def backAuxLaw (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] (l : Lot) : Measure (BackAux E l) :=
  (fineLaw E l).prod ((slotLaw l).prod
    ((stdGaussian (Cloud l E)).prod (seedLaw.prod volume)))

instance (l : Lot) : IsProbabilityMeasure (backAuxLaw E l) := by
  unfold backAuxLaw
  infer_instance

instance (l : Lot) : StandardBorelSpace (BackAux E l) := by
  have : StandardBorelSpace (Grid l E) := inferInstance
  have : StandardBorelSpace (Cloud l E) := inferInstance
  have : StandardBorelSpace (Cloud l E × ℝ × unitInterval) := inferInstance
  unfold BackAux
  infer_instance

abbrev backLaw (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [FiniteDimensional ℝ E] :=
  lottery.prod (frontLaw E)

def height (s : ℝ) (g : E → ℝ) (z : E) := 2*s*g z

def gate (s B : ℝ) (l : Lot) (g : E → ℝ) (G : E) (z : E) : Prop :=
  high s B (g z) ∧ label s g z G = l

def result (l : Lot) (g : E → ℝ) (a : BackAux E l) :=
  proposed l a.2.1 g a.2.2.1 a.2.2.2.1

def keep (s B : ℝ) (l : Lot) (g : E → ℝ) (G : E) (a : BackAux E l) : Prop :=
  (gate s B l g G (result l g a) ∧ chosen l g (result l g a) a.1 = a.2.1) ∧
    award l a.2.1 g (height s g) a.2.2.1 a.2.2.2.1 a.2.2.2.2

def out (g : E → ℝ) (t : Back E) :=
  result t.1 g (decode (backAuxLaw E t.1) t.2.2)
def ok (s B : ℝ) (g : E → ℝ) (t : Back E) :=
  keep s B t.1 g t.2.1 (decode (backAuxLaw E t.1) t.2.2)

attribute [local irreducible] mode tilted queries

variable {Ω : Type} [MeasurableSpace Ω] {l : Lot}

theorem mix_m {i : Ω → Fin l.N} {w : Ω → Signs l.m} {V : Ω → Cloud l E}
    (hi : Measurable i) (hw : Measurable w) (hV : Measurable V) :
    Measurable (fun x => mix (mode l (i x) (w x)) (V x)) := by
  have h : Measurable (fun p : (Fin l.N × Signs l.m) × Cloud l E =>
      mix (mode l p.1.1 p.1.2) p.2) :=
    measurable_from_prod_countable_right fun p =>
      (Local.continuous_mix (mode l p.1 p.2)).measurable
  simpa only [Function.comp_def] using h.comp ((hi.prodMk hw).prodMk hV)

theorem ask_m (hg : Measurable g) {i : Ω → Fin l.N} {V : Ω → Cloud l E}
    (hi : Measurable i) (hV : Measurable V) :
    Measurable (fun x => queries l (i x) g (V x)) := by
  have h : Measurable (fun p : Fin l.N × Cloud l E => queries l p.1 g p.2) :=
    measurable_from_prod_countable_right fun j => queries_m l j hg
  simpa only [Function.comp_def] using h.comp (hi.prodMk hV)

theorem tilt_m {a : Ω → Replies l} {u : Ω → ℝ} (ha : Measurable a) (hu : Measurable u) :
    Measurable (fun x => tilted l (a x) (u x)) := by
  simpa only [Function.comp_def, Function.uncurry_apply_pair] using
    (tilted_m l).comp (ha.prodMk hu)

theorem take_m {h : Ω → ℝ} {w : Ω → Signs l.m} {a : Ω → Replies l} {u : Ω → unitInterval}
    (hh : Measurable h) (hw : Measurable w) (ha : Measurable a) (hu : Measurable u) :
    MeasurableSet {x | take l (h x) (w x) (a x) (u x)} := by
  have hr : Measurable (fun x => ratio l (w x) (a x)) := (ratio_m l).comp (hw.prodMk ha)
  exact (measurableSet_le measurable_const hr).inter (measurableSet_le
    (measurable_subtypeVal.comp hu) (hh.exp.div (measurable_const.mul hr)))

theorem result_m (l : Lot) (hg : Measurable g) : Measurable (result l g) := by
  have h := ask_m (l:=l) (Ω:=BackAux E l) hg measurable_snd.fst measurable_snd.snd.fst
  exact mix_m measurable_snd.fst (tilt_m h measurable_snd.snd.snd.fst) measurable_snd.snd.fst

theorem gate_m (s B : ℝ) (l : Lot) (hg : Measurable g) :
    MeasurableSet {p : E × E | gate s B l g p.2 p.1} :=
  (measurableSet_lt measurable_const (measurable_const.mul (hg.comp measurable_fst))).inter
    ((label_m s hg) (measurableSet_singleton l))

theorem keep_m (s B : ℝ) (l : Lot) (hg : Measurable g) :
    MeasurableSet {p : E × BackAux E l | keep s B l g p.1 p.2} := by
  have hi : Measurable (fun p : E × BackAux E l => p.2.2.1) := measurable_snd.snd.fst
  have hq := ask_m (l:=l) hg hi measurable_snd.snd.snd.fst
  have hw := tilt_m hq measurable_snd.snd.snd.snd.fst
  have hr : Measurable (fun p : E × BackAux E l => result l g p.2) :=
    (result_m l hg).comp measurable_snd
  have he := measurableSet_eq_fun ((chosen_m l hg).comp (hr.prodMk measurable_snd.fst)) hi
  have ha := take_m (l:=l) ((measurable_const (a:=2*s)).mul (hg.comp hr)) hw hq
    measurable_snd.snd.snd.snd.snd
  exact (((gate_m s B l hg).preimage (hr.prodMk measurable_fst)).inter he).inter ha

theorem out_m (hg : Measurable g) : Measurable (out g) :=
  measurable_from_prod_countable_right fun l =>
    (result_m l hg).comp ((decode_measurable (backAuxLaw E l)).comp measurable_snd)

theorem measurable_slices {ι : Type} [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [Countable ι] {P : ι × Ω → Prop} (h : ∀ i, MeasurableSet {x | P (i,x)}) :
    MeasurableSet {p | P p} := by
  have hm : Measurable (fun p => flag (P p)) :=
    measurable_from_prod_countable_right fun i => flag_m (h i)
  have he : {p | P p} = (fun p => flag (P p)) ⁻¹' {1} := by
    ext p
    by_cases hp : P p <;> simp [hp,flag]
  exact he.symm ▸ hm (measurableSet_singleton 1)

theorem ok_m (s B : ℝ) (hg : Measurable g) : MeasurableSet {t | ok s B g t} := by
  refine measurable_slices fun l => ?_
  exact (keep_m s B l hg).preimage
    (measurable_fst.prodMk ((decode_measurable (backAuxLaw E l)).comp measurable_snd))

end GaussianTilts.Latency
