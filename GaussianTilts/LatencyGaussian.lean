module

public import GaussianTilts.LatencyGrid
public import GaussianTilts.LocalExponential

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Latency

theorem deviation {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {u : Ω → ℝ} {c : ℝ≥0} (hu : HasSubgaussianMGF u c μ) {d : ℝ} (hd : 0 < d) :
    μ.real {x | d < |u x|} ≤ 2 * exp (-d^2/(2*c)) := by
  have h : {x | d < |u x|} ⊆ {x | d ≤ u x} ∪ {x | d ≤ -u x} := by
    intro x hx
    simp only [mem_ofPred_eq, mem_union, lt_abs] at hx ⊢
    grind
  refine (measureReal_mono h).trans ((measureReal_union_le _ _).trans ?_)
  rw [two_mul]
  exact add_le_add (hu.measure_ge_le hd.le) (hu.neg.measure_ge_le hd.le)

def variance (j : ℕ) : ℝ≥0 := ⟨4*decay j, by have := decay_pos j; positivity⟩

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {g : E → ℝ} {j : ℕ}

theorem scaled_gaussian {u : E → ℝ}
    (h : ∀ x y, dist (u x) (u y) ≤ 2*√(decay j) * dist x y) :
    HasSubgaussianMGF (fun x => u x - ∫ y, u y ∂stdGaussian E) (variance j)
      (stdGaussian E) := by
  let c := 2*√(decay j)
  have hc : 0 < c := mul_pos (by norm_num) (sqrt_pos.mpr (decay_pos j))
  have a : LipschitzWith 1 (fun x => u x / c) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos hc, div_le_iff₀ hc, NNReal.coe_one,
      one_mul, mul_comm, ← Real.dist_eq]
    exact h x y
  have b := (Local.gaussian_subgaussian_hilbert a).const_mul c
  have d : (⟨c^2,sq_nonneg c⟩ : ℝ≥0) * 1 = variance j := by
    ext
    simp only [mul_one, variance, c, mul_pow, sq_sqrt (decay_pos j).le]
    norm_num
  rw [← d]
  refine b.congr (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [integral_div, ← sub_div, mul_div_cancel₀ _ hc.ne']

theorem scaled_tail {u : E → ℝ}
    (h : ∀ x y, dist (u x) (u y) ≤ 2*√(decay j) * dist x y)
    {d : ℝ} (hd : 0 < d) :
    (stdGaussian E).real {x | d < |u x - ∫ y, u y ∂stdGaussian E|} ≤
      2*exp (-(d^2/(8*decay j))) := by
  convert deviation (scaled_gaussian h) hd using 3
  change -(d^2/(8*decay j)) = -d^2 / (2 * (4*decay j))
  ring

def noise (x : ℝ) := √(1-x^2)
def smooth (r : ℝ) (z G : E) := r • z + noise r • G
def mean (g : E → ℝ) (z : E) (r : ℝ) :=
  ∫ G, g (smooth r z G) ∂stdGaussian E

theorem noise_le {r : ℝ} (hr : corr j ≤ r) : noise r ≤ 2*√(decay j) := by
  have a := decay_pos j
  rw [noise, sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  rw [mul_pow, sq_sqrt a.le]
  unfold corr at hr
  nlinarith

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem smooth_lip (hg : LipschitzWith 1 g) {r : ℝ} (hr : corr j ≤ r) (z x y : E) :
    dist (g (smooth r z x)) (g (smooth r z y)) ≤ 2*√(decay j) * dist x y := by
  refine (hg.dist_le_mul _ _).trans ?_
  rw [NNReal.coe_one, one_mul, smooth, smooth, dist_add_left, dist_eq_norm, dist_eq_norm,
    ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ noise r from sqrt_nonneg _)]
  exact mul_le_mul_of_nonneg_right (noise_le hr) (norm_nonneg _)

theorem smooth_concentration (hg : LipschitzWith 1 g) {r : ℝ} (hr : corr j ≤ r)
    (z : E) {d : ℝ} (hd : 0 < d) :
    (stdGaussian E).real {G | d < |g (smooth r z G) - mean g z r|} ≤
      2*exp (-(d^2/(8*decay j))) :=
  scaled_tail (u := fun G => g (smooth r z G)) (smooth_lip hg hr z) hd

/-- Independent copies for a single fine vertex. -/
def rowLaw (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] (l : Lot) :=
  Measure.pi (fun _ : Fin l.N => stdGaussian E)

instance (l : Lot) : IsProbabilityMeasure (rowLaw E l) := by unfold rowLaw; infer_instance

def pilot (l : Lot) (g : E → ℝ) (z : E) (r : ℝ) (G : Fin l.N → E) :=
  (∑ i, g (smooth r z (G i))) / l.N

theorem pilot_bound (l : Lot) (hg : LipschitzWith 1 g) {r : ℝ} (hr : corr l.j ≤ r)
    (z : E) {h : ℝ} (hh : 0 < h) :
    (rowLaw E l).real {G | err l h < |pilot l g z r G - mean g z r|} ≤
      2*exp (-(l.N:ℝ)*exponent l h) := by
  let u := fun G => g (smooth r z G) - mean g z r
  have hm : Measurable u := by
    have := hg.continuous.measurable
    unfold u smooth
    fun_prop
  have hu : HasSubgaussianMGF u (variance l.j) (stdGaussian E) :=
    scaled_gaussian (u := fun G => g (smooth r z G)) (smooth_lip hg hr z)
  let X := fun i : Fin l.N => fun G : Fin l.N → E => u (G i)
  have hi : iIndepFun X (rowLaw E l) :=
    iIndepFun_pi (μ := fun _ : Fin l.N => stdGaussian E)
      (X := fun _ => u) (fun _ => hm.aemeasurable)
  have ha (i : Fin l.N) (_ : i ∈ Finset.univ) :
      HasSubgaussianMGF (X i) (variance l.j) (rowLaw E l) := by
    have a := measurePreserving_eval (fun _ : Fin l.N => stdGaussian E) i
    rw [← a.map_eq] at hu
    exact HasSubgaussianMGF.of_map a.measurable.aemeasurable hu
  have hb := HasSubgaussianMGF.sum_of_iIndepFun hi (s := Finset.univ)
    (c := fun _ => variance l.j) ha
  have n : (0:ℝ) < l.N := by exact_mod_cast l.Npos
  have w := decay_pos l.j
  have hc := deviation hb (mul_pos n (err_pos l hh))
  have hc' : (∑ _i : Fin l.N, variance l.j : ℝ≥0) = l.N * variance l.j := by simp
  rw [hc'] at hc
  refine (measureReal_mono ?_).trans (hc.trans ?_)
  · intro G hG
    change err l h < |(∑ i, g (smooth r z (G i)))/l.N - mean g z r| at hG
    change (l.N:ℝ)*err l h < |∑ i, (g (smooth r z (G i)) - mean g z r)|
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    convert mul_lt_mul_of_pos_left hG n using 1
    rw [← abs_of_pos n, ← abs_mul, abs_of_pos n, mul_sub, mul_div_cancel₀ _ n.ne']
  · apply le_of_eq
    congr 2
    rw [NNReal.coe_mul, NNReal.coe_natCast]
    change -((l.N:ℝ)*err l h)^2 / (2*((l.N:ℝ)*(4*decay l.j))) = _
    unfold exponent
    field_simp
    ring

end GaussianTilts.Latency
