module

public import GaussianTilts.LatencyGaussian

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Latency

/-- Select any qualifying increment. The finite mask
is a separate argument to isolate all tie breaking. -/
def pick (l : Lot) (v : Fin l.N → Bool) : Fin l.N :=
  if h : ∃ i, v i = true then h.choose else 0

theorem pick_spec (l : Lot) (v : Fin l.N → Bool) (h : ∃ i, v i = true) :
    v (pick l v) = true := by simp [pick, h, h.choose_spec]

abbrev Values (l : Lot) := Fin (l.N+1) → ℝ

def mask (l : Lot) (h : ℝ) (a : Values l) (i : Fin l.N) :=
  if 12 * err l h ≤ a i.succ - a i.castSucc then true else false
def select (l : Lot) (h : ℝ) (a : Values l) := pick l (mask l h a)

theorem select_m (l : Lot) : Measurable (Function.uncurry (select l)) := by
  have hm : Measurable (Function.uncurry (mask l)) := by
    refine Measurable.of_eval fun i => ?_
    change Measurable (fun p : ℝ × Values l =>
      if 12 * err l p.1 ≤ p.2 i.succ - p.2 i.castSucc then true else false)
    refine Measurable.ite (measurableSet_le ?_ ?_) measurable_const measurable_const
    · unfold err margin
      fun_prop
    · fun_prop
  exact (measurable_of_countable (pick l)).comp hm

/-- Deterministic telescoping over the contiguous grid of estimates. -/
theorem telescope (l : Lot) (h : ℝ) (a : Values l)
    (ha : 12 * margin h l.j ≤ a (Fin.last l.N) - a 0) :
    12 * err l h ≤ a (select l h a).succ - a (select l h a).castSucc := by
  have hex : ∃ i, mask l h a i = true := by
    by_contra! hno
    have bad (i : Fin l.N) : a i.succ - a i.castSucc < 12*err l h := by
      simpa [mask] using hno i
    have u : ∀ i : Fin (l.N+1), 0 < i.val →
        a i - a 0 < 12*err l h * i.val := by
      intro i
      induction i using Fin.induction with
      | zero => simp
      | succ i ih =>
        intro _
        rw [Fin.val_succ]
        push_cast
        by_cases hi : 0 < i.val
        · specialize ih hi
          rw [Fin.val_castSucc] at ih
          linarith [bad i]
        · have h0 : i.castSucc = 0 := Fin.ext (by simpa using Nat.eq_zero_of_not_pos hi)
          have hb := bad i
          rw [h0] at hb
          rw [Nat.eq_zero_of_not_pos hi, Nat.cast_zero, zero_add, mul_one]
          exact hb
    have hlast := u (Fin.last _) l.Npos
    rw [Fin.val_last, mul_assoc, err_mul] at hlast
    exact hlast.not_ge ha
  simpa [select, mask] using pick_spec l _ hex

abbrev Grid (l : Lot) (E : Type) := Fin (l.N+1) → Fin l.N → E

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {g : E → ℝ}

def table (l : Lot) (g : E → ℝ) (z : E) (G : Grid l E) : Values l :=
  fun i => pilot l g z (vertex l i.val) (G i)
def chosen (l : Lot) (g : E → ℝ) (z : E) (G : Grid l E) :=
  select l (g z) (table l g z G)

theorem table_m (l : Lot) (hg : Measurable g) :
    Measurable (Function.uncurry (table l g)) := by
  unfold Function.uncurry table pilot smooth
  fun_prop
theorem chosen_m (l : Lot) (hg : Measurable g) :
    Measurable (Function.uncurry (chosen l g)) :=
  (select_m l).comp ((hg.comp measurable_fst).prodMk (table_m l hg))

def fineLaw (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] (l : Lot) :=
  Measure.pi (fun _ : Fin (l.N+1) => rowLaw E l)

instance (l : Lot) : IsProbabilityMeasure (fineLaw E l) := by unfold fineLaw; infer_instance

def coarseGood (l : Lot) (g : E → ℝ) (z : E) : Prop :=
  14*margin (g z) l.j ≤ mean g z (corr (l.j+1)) - mean g z (corr l.j)

def good (l : Lot) (g : E → ℝ) (z : E) (i : Fin l.N) : Prop :=
  10*err l (g z) ≤ mean g z (right l i) - mean g z (left l i)

omit [BorelSpace E] in
theorem good_of_close (l : Lot) {z : E} (hc : coarseGood l g z)
    {G : Grid l E} (ha : ∀ i, |table l g z G i - mean g z (vertex l i.val)| ≤ err l (g z)) :
    good l g z (chosen l g z G) := by
  have hx := abs_le.mp (ha 0)
  have hy := abs_le.mp (ha (Fin.last _))
  simp only [Fin.val_zero, vertex_zero] at hx
  simp only [Fin.val_last, vertex_end] at hy
  have hh : 12 * margin (g z) l.j ≤ table l g z G (Fin.last _) - table l g z G 0 := by
    unfold coarseGood at hc
    have a : 0 ≤ err l (g z) := by linarith
    have b : err l (g z) ≤ margin (g z) l.j := by
      rw [← err_mul l]
      exact le_mul_of_one_le_right a (by exact_mod_cast l.Npos)
    linarith
  let i := chosen l g z G
  have u := abs_le.mp (ha i.castSucc)
  have v := abs_le.mp (ha i.succ)
  have w : 12*err l (g z) ≤ table l g z G i.succ - table l g z G i.castSucc :=
    telescope l _ _ hh
  unfold good left right
  change 10*err l (g z) ≤ mean g z (vertex l i.succ.val) - mean g z (vertex l i.castSucc.val)
  linarith

theorem bad_fine (l : Lot) (hg : LipschitzWith 1 g) {z : E} (hz : 0 < g z)
    (hc : coarseGood l g z) :
    (fineLaw E l).real {G | ¬ good l g z (chosen l g z G)} ≤
      2*((l.N:ℝ)+1)*exp (-(l.N:ℝ)*exponent l (g z)) := by
  let D := fun i : Fin (l.N+1) => {G : Fin l.N → E |
    err l (g z) < |pilot l g z (vertex l i.val) G - mean g z (vertex l i.val)|}
  have h : {G | ¬ good l g z (chosen l g z G)} ⊆ ⋃ i, Function.eval i ⁻¹' D i := by
    intro G hn
    by_contra hno
    apply hn
    apply good_of_close _ hc
    intro i
    exact le_of_not_gt fun hi => hno (mem_iUnion.mpr ⟨i, hi⟩)
  refine (measureReal_mono h).trans ((measureReal_iUnion_fintype_le _).trans ?_)
  have a (i : Fin (l.N+1)) (_ : i ∈ Finset.univ) :
      (fineLaw E l).real (Function.eval i ⁻¹' D i) ≤ 2*exp (-(l.N:ℝ)*exponent l (g z)) := by
    have hi : MeasurableSet (D i) := by
      have := hg.continuous.measurable
      unfold D pilot smooth
      exact measurableSet_lt measurable_const (by fun_prop)
    exact ((measurePreserving_eval (fun _ : Fin (l.N+1) => rowLaw E l) i).measureReal_preimage
      hi.nullMeasurableSet).trans_le (pilot_bound l hg (vertex_range l
        (Nat.le_of_lt_succ i.isLt)).1 z hz)
  refine (Finset.sum_le_sum a).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add_one]
  exact le_of_eq (by ring)

end GaussianTilts.Latency
