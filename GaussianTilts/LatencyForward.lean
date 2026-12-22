module

public import GaussianTilts.LatencyAux
public import Mathlib.MeasureTheory.Function.Floor

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Latency

def high (s B h : ℝ) := B*s^2 < 2*s*h
def tag (s h : ℝ) (j : ℕ) : Lot := ⟨⌈2*s*h⌉₊,j⟩

theorem tag_m (s : ℝ) : Measurable (Function.uncurry (tag s)) := by
  have m := (measurable_of_countable (fun p : ℕ × ℕ => Lot.mk p.1 p.2))
  exact m.comp (((measurable_const (a:=2*s)).mul measurable_fst).nat_ceil.prodMk measurable_snd)

theorem high_basic {s B h : ℝ} (hs : 1 ≤ s) (hB : 100000000000000000 ≤ B) (hh : high s B h)
    (j : ℕ) : 0 < h ∧ 16 ≤ h ∧ 1 ≤ 2*s*h ∧
      100000000000000000*s^2 ≤ ((tag s h j).k:ℝ) := by
  have a : 0 < s := by linarith
  have b := (mul_le_mul_of_nonneg_right hB (sq_nonneg s)).trans_lt hh
  have c : 16 ≤ h := by nlinarith [mul_le_mul_of_nonneg_right hs a.le]
  exact ⟨by linarith, c, by nlinarith, b.le.trans (Nat.le_ceil _)⟩

abbrev Front (E : Type) := E × ℝ

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] {g : E → ℝ}

abbrev frontLaw (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [FiniteDimensional ℝ E] :=
  (stdGaussian E).prod seedLaw

def label (s : ℝ) (g : E → ℝ) (z G : E) := tag s (g z) (first g z G)
def record (s : ℝ) (g : E → ℝ) (z : E) (t : Front E) : ℕ × Bool :=
  (first g z t.1, verdict (label s g z t.1) g z t.2)

theorem label_m (s : ℝ) (hg : Measurable g) : Measurable (Function.uncurry (label s g)) :=
  (tag_m s).comp ((hg.comp measurable_fst).prodMk (first_m hg))

attribute [local irreducible] verdict first
set_option maxHeartbeats 500000 in
theorem record_m (s : ℝ) (hg : Measurable g) :
    Measurable (Function.uncurry (record s g)) := by
  have m : Measurable (fun p : Lot × E × ℝ => verdict p.1 g p.2.1 p.2.2) :=
    measurable_from_prod_countable_right (fun l => verdict_m l hg)
  have w : Measurable (fun p : E × Front E => (p.1,p.2.1)) :=
    measurable_fst.prodMk measurable_snd.fst
  unfold Function.uncurry record
  refine Measurable.prodMk ?_ ?_
  · exact (first_m hg).comp w
  · exact m.comp (((label_m s hg).comp w).prodMk (measurable_fst.prodMk measurable_snd.snd))

theorem record_bound (hg : LipschitzWith 1 g) (hc : (∫ G, g G ∂stdGaussian E) = 0)
    {s B : ℝ} (hs : 1 ≤ s) (hB : 100000000000000000 ≤ B)
    {z : E} (hz : high s B (g z)) (j : ℕ) :
    (frontLaw E).real {t | record s g z t = (j,false)} ≤ exp (-burden (tag s (g z) j) s) := by
  obtain ⟨hh,_,hw,hk⟩ := high_basic hs hB hz j
  refine le_trans (measureReal_mono ?_) (failure_bound (tag s (g z) j) hg hc hs hh hw rfl hk)
  intro t ht
  simp only [Set.mem_ofPred_eq, record, label, Prod.mk.injEq] at ht ⊢
  refine ⟨ht.1, ?_⟩
  simpa only [ht.1] using ht.2

set_option maxHeartbeats 500000 in
theorem record_moment (hg : LipschitzWith 1 g)
    {s B : ℝ} (hs : 1 ≤ s) (hB : 100000000000000000 ≤ B) :
    (∫⁻ z, {z | high s B (g z)}.indicator
      (fun z => ∫⁻ t, ENNReal.ofReal (exp ((record s g z t).1:ℝ)) ∂frontLaw E) z ∂stdGaussian E)
        ≤ ENNReal.ofReal 4 := by
  have hm : MeasurableSet {z | high s B (g z)} :=
    measurableSet_lt measurable_const (measurable_const.mul hg.continuous.measurable)
  have hf : Measurable (fun p : E × E => ENNReal.ofReal (exp (first g p.1 p.2:ℝ))) :=
    (measurable_of_countable (fun j : ℕ => ENNReal.ofReal (exp j))).comp
      (first_m hg.continuous.measurable)
  have w := level_moment hg hm (fun z h => (high_basic hs hB h 0).2.1)
  rw [lintegral_prod _ (hf.indicator (measurable_fst hm)).aemeasurable] at w
  refine le_trans (le_of_eq (lintegral_congr fun z => ?_)) w
  by_cases hz : high s B (g z)
  · rw [indicator_of_mem (show z ∈ {z | high s B (g z)} from hz)]
    have hc : Measurable (fun t : Front E => ENNReal.ofReal (exp (first g z t.1:ℝ))) :=
      hf.comp (measurable_const.prodMk measurable_fst)
    unfold record
    rw [frontLaw, lintegral_prod _ hc.aemeasurable]
    simp [Set.indicator, hz]
  · simp [Set.indicator,hz]

end GaussianTilts.Latency
