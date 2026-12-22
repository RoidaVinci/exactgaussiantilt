module

public import GaussianTilts.LatencyColumns
public import GaussianTilts.LatencyGaussian

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Latency

open Local (Signs Columns mix reconstruct)

section Projection
variable {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {a b : ι → ℝ} {r : ℝ}

def orth (a b : ι → ℝ) (r : ℝ) (i : ι) := (b i - r*a i) / noise r

theorem orth_unit (ha : ∑ i, a i ^ 2 = 1) (hb : ∑ i, b i ^ 2 = 1)
    (hd : ∑ i, b i * a i = r) (hr : 0 ≤ r) (hr' : r < 1) :
    ∑ i, orth a b r i ^ 2 = 1 := by
  have h : 0 < 1-r^2 := by nlinarith
  have e : ∑ i, (b i - r*a i)^2 = 1 - r^2 := by
    calc
      _ = ∑ i, (b i^2 + r^2 * a i^2 - 2*r*(b i*a i)) :=
        Finset.sum_congr rfl fun i _ => by ring
      _ = _ := by
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
          ← Finset.mul_sum, ha, hb, hd]
        ring
  simp only [orth, div_pow, ← Finset.sum_div, e, noise, sq_sqrt h.le, div_self h.ne']

theorem orth_mix (hd : ∑ i, b i * a i = r) (hr : 0 ≤ r) (hr' : r < 1)
    (V : Columns ι E) (z : E) :
    mix b (reconstruct a V z) = smooth r z (mix (orth a b r) V) := by
  have h : 0 < noise r := sqrt_pos.mpr (by nlinarith)
  have u : noise r • mix (orth a b r) V = mix b V - r • mix a V := by
    simp only [mix, orth, Finset.smul_sum, smul_smul, mul_div_cancel₀ _ h.ne',
      sub_smul, Finset.sum_sub_distrib]
  rw [smooth, u, mix]
  change (∑ i, b i • (V i - a i • mix a V + a i • z)) = _
  simp only [smul_sub, smul_add, smul_smul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_smul, hd]
  rw [add_comm]
  rfl

end Projection

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] {g : E → ℝ}

abbrev Replies (l : Lot) := Fin l.m → Bool → ℝ

def queries (l : Lot) (i : Fin l.N) (g : E → ℝ) (V : Cloud l E) : Replies l :=
  fun t b => g (mix (readout l i t b) V)
def replies (l : Lot) (i : Fin l.N) (g : E → ℝ) (z : E) (s : Signs l.m) (V : Cloud l E) :=
  queries l i g (reconstruct (mode l i s) V z)

theorem queries_m (l : Lot) (i : Fin l.N) (hg : Measurable g) :
    Measurable (queries l i g) :=
  Measurable.of_eval fun t => Measurable.of_eval fun b =>
    hg.comp (Local.continuous_mix (readout l i t b)).measurable

theorem marginal (l : Lot) (i : Fin l.N) (hg : LipschitzWith 1 g)
    {z : E} (hz : 0 < g z) (s : Signs l.m) (t : Fin l.m) (b : Bool) :
    (stdGaussian (Cloud l E)).real {V |
      err l (g z) < |replies l i g z s V t b - mean g z (correlation l i s t b)|} ≤
      2*exp (-exponent l (g z)) := by
  let r := correlation l i s t b
  let a := mode l i s
  let d := readout l i t b
  have hr : corr l.j ≤ r ∧ r < 1 := correlation_range _ _ _ _ _
  have h0 := (corr_nonneg l.j).trans hr.1
  have hdot : ∑ n, d n * a n = r := correlation_dot _ _ _ _ _
  have hU := orth_unit (mode_unit l i s) (readout_unit l i t b) hdot h0 hr.2
  let B := {G | err l (g z) < |g (smooth r z G) - mean g z r|}
  have hm : MeasurableSet B := by
    have := hg.continuous.measurable
    unfold B smooth
    exact measurableSet_lt measurable_const (by fun_prop)
  have he : {V | err l (g z) < |replies l i g z s V t b - mean g z r|} =
      mix (orth a d r) ⁻¹' B := by
    ext V
    change err l (g z) < |g (mix d (reconstruct a V z)) - mean g z r| ↔ _
    rw [orth_mix hdot h0 hr.2]
    rfl
  rw [he, (Local.mix_law (E:=E) hU).measureReal_preimage hm.nullMeasurableSet]
  exact smooth_concentration hg hr.1 z (err_pos l hz)

end GaussianTilts.Latency
