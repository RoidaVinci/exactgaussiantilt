module

public import GaussianTilts.LatencyFine
public import GaussianTilts.LatencyMarginal
public import GaussianTilts.LocalHyperbolic

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Latency

open Local (sign Signs density)

def prefer (l : Lot) (a : Replies l) : Signs l.m := fun t =>
  if a t true > a t false then true else false
def parameter (l : Lot) (w : Signs l.m) (t : Fin l.m) := sign (w t)
def ratio (l : Lot) (s : Signs l.m) (a : Replies l) :=
  density (parameter l (prefer l a)) s
def accepts (l : Lot) (s : Signs l.m) (a : Replies l) : Prop :=
  exp (l.m/4:ℝ) ≤ ratio l s a

theorem prefer_m (l : Lot) : Measurable (prefer l) := by
  refine Measurable.of_eval fun t => ?_
  exact Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop))
    measurable_const measurable_const
theorem ratio_m (l : Lot) : Measurable (Function.uncurry (ratio l)) :=
  (measurable_of_countable (fun x : Signs l.m × Signs l.m => density (parameter l x.2) x.1)).comp
    (measurable_fst.prodMk ((prefer_m l).comp measurable_snd))

theorem log_column (b w : Bool) :
    1/2 - 2*(if b ≠ w then (1:ℝ) else 0) ≤ sign b * sign w - log (cosh (sign w)) := by
  have h := Local.log_cosh_le (sign w)
  rw [Local.sign_sq] at h
  cases b <;> cases w <;> simp only [Local.sign_true, Local.sign_false,
    ne_eq, Bool.false_eq_true, Bool.true_eq_false, not_true_eq_false, not_false_eq_true,
    ite_true, ite_false] at * <;> linarith

theorem many_bad (l : Lot) (s : Signs l.m) (a : Replies l) (ha : ¬ accepts l s a) :
    (l.m:ℝ) ≤ 8 * ∑ t, if s t ≠ prefer l a t then (1:ℝ) else 0 := by
  have h := log_lt_log (Local.density_pos _ _) (lt_of_not_ge ha)
  rw [log_exp, Local.density_log] at h
  have u := Finset.sum_le_sum (s:=Finset.univ) (fun t _ => log_column (s t) (prefer l a t))
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum] at u
  unfold parameter at h
  linarith

open scoped Classical in
theorem fraction_bound {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {m : ℕ} (hm : 0 < m) (A : Set Ω) (B : Fin m → Set Ω) (hA : MeasurableSet A)
    (hB : ∀ i, MeasurableSet (B i)) {p : ℝ} (hb : ∀ i, μ.real (B i) ≤ p)
    (h : ∀ x ∈ A, (m:ℝ) ≤ 8 * ∑ i, if x ∈ B i then (1:ℝ) else 0) :
    μ.real A ≤ 8*p := by
  classical
  have u : ∀ x, (m:ℝ) * A.indicator (1:Ω → ℝ) x ≤
      8 * ∑ i, (B i).indicator (1:Ω → ℝ) x := by
    intro x
    by_cases hx : x ∈ A
    · rw [indicator_of_mem hx, Pi.one_apply, mul_one]
      simpa only [Set.indicator, Pi.one_apply] using h x hx
    rw [indicator_of_notMem hx, mul_zero]
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ =>
      indicator_nonneg (fun _ _ => by simp) _)
  have ib (i : Fin m) (_ : i ∈ Finset.univ) :
      Integrable ((B i).indicator (1:Ω → ℝ)) μ :=
    (integrable_const _).indicator (hB i)
  have v := integral_mono (((integrable_const _).indicator hA).const_mul _)
    ((integrable_finsetSum _ ib).const_mul _) u
  rw [integral_const_mul, integral_const_mul, integral_indicator_one hA, integral_finsetSum _ ib] at v
  simp_rw [integral_indicator_one (hB _)] at v
  have w := Finset.sum_le_sum (s:=Finset.univ) fun i _ => hb i
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at w
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < m by exact_mod_cast hm)
  linarith

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] {g : E → ℝ}

omit [BorelSpace E] in
theorem mismatch (l : Lot) {i : Fin l.N} {z : E} (hz : 0 < g z) (hi : good l g z i)
    (s : Signs l.m) (t : Fin l.m) (a : Replies l) (ha : s t ≠ prefer l a t) :
    err l (g z) < |a t true - mean g z (correlation l i s t true)| ∨
    err l (g z) < |a t false - mean g z (correlation l i s t false)| := by
  by_contra! h
  obtain ⟨u,v⟩ := h
  replace u := abs_le.mp u
  replace v := abs_le.mp v
  unfold good at hi
  cases h : s t <;> simp [correlation, prefer, h] at ha u v <;>
    linarith [err_pos l hz]

theorem bad_cloud (l : Lot) (hg : LipschitzWith 1 g) {z : E} (hz : 0 < g z)
    {i : Fin l.N} (hi : good l g z i) (s : Signs l.m) :
    (stdGaussian (Cloud l E)).real {V | ¬ accepts l s (replies l i g z s V)} ≤
      32*exp (-exponent l (g z)) := by
  let B := fun t => {V | s t ≠ prefer l (replies l i g z s V) t}
  have hm : Measurable (replies l i g z s) :=
    (queries_m l i hg.continuous.measurable).comp
      ((Local.continuous_reconstruct (mode l i s)).measurable.comp
        (measurable_id.prodMk measurable_const))
  have hb (t : Fin l.m) :
      (stdGaussian (Cloud l E)).real (B t) ≤ 4*exp (-exponent l (g z)) := by
    let D := fun b => {V | err l (g z) <
      |replies l i g z s V t b - mean g z (correlation l i s t b)|}
    have hd : B t ⊆ D true ∪ D false := fun V hV => mismatch l hz hi s t _ hV
    refine (measureReal_mono hd).trans ((measureReal_union_le _ _).trans ?_)
    exact (add_le_add (marginal l i hg hz s t true)
      (marginal l i hg hz s t false)).trans (le_of_eq (by ring))
  have hp : MeasurableSet {V | ¬ accepts l s (replies l i g z s V)} :=
    (measurableSet_le measurable_const
      ((ratio_m l).comp (measurable_const.prodMk hm))).compl
  have he (t : Fin l.m) : MeasurableSet (B t) :=
    (measurableSet_eq_fun measurable_const ((measurable_pi_apply t).comp
      ((prefer_m l).comp hm))).compl
  refine (fraction_bound l.mpos _ B hp he hb ?_).trans (le_of_eq (by ring))
  intro V hV
  apply (many_bad l s _ hV).trans_eq
  congr 1
  apply Finset.sum_congr rfl
  intro t _
  by_cases ht : s t = prefer l (replies l i g z s V) t <;> simp [B, ht]

end GaussianTilts.Latency
