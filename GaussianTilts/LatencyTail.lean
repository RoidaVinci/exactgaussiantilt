module

public import GaussianTilts.LatencyReflection

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Latency

theorem split_levels {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {D : Set Ω} (hD : MeasurableSet D) {f : Ω → ℕ} (hf : Measurable f) (u : ℕ → ℝ≥0∞) :
    (∫⁻ t, D.indicator (fun t => u (f t)) t ∂μ) =
      ∑' j, u j * μ (D ∩ {t | f t = j}) := by
  let v (j : ℕ) := (D ∩ {t | f t = j}).indicator (fun _ => u j)
  have hm (j : ℕ) : MeasurableSet (D ∩ {t | f t = j}) :=
    hD.inter (hf (measurableSet_singleton j))
  have hv (j : ℕ) : AEMeasurable (v j) μ :=
    (measurable_const.indicator (hm j)).aemeasurable
  have he (t : Ω) : D.indicator (fun t => u (f t)) t = ∑' j, v j t := by
    rw [tsum_eq_single (f t)]
    · by_cases ht : t ∈ D <;> simp [v,ht]
    · intro j hj
      simp [v, hj.symm]
  simp_rw [he]
  rw [lintegral_tsum hv]
  exact tsum_congr fun j => lintegral_indicator_const (hm j) _

theorem sum_geo_bound {u : ℕ → ℝ≥0∞} {c p : ℝ} (hc : 0 ≤ c) (hp : 0 ≤ p)
    (hp' : p < 1) (h : ∀ i : ℕ, u i ≤ ENNReal.ofReal (c*p^i)) :
    (∑' i, u i) ≤ ENNReal.ofReal (c/(1-p)) := by
  have hh := (hasSum_geometric_of_lt_one hp hp').mul_left c
  refine (tsum_le_tsum h).trans ?_
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => by positivity) hh.summable, hh.tsum_eq,
    ← div_eq_mul_inv]

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] {g : E → ℝ}

theorem level_prob (hg : LipschitzWith 1 g) {D : Set E} (hD : ∀ z ∈ D, 16 ≤ g z)
    (j : ℕ) :
    ((stdGaussian E).prod (stdGaussian E)).real
      (Prod.fst ⁻¹' D ∩ {p | first g p.1 p.2 = j}) ≤ 2*exp (-(8:ℝ)*j) := by
  cases j with
  | zero =>
    refine measureReal_le_one.trans ?_
    norm_num
  | succ j =>
    have h : (Prod.fst ⁻¹' D ∩ {p : E × E | first g p.1 p.2 = j+1}) ⊆
        {p | 8 < |g p.1 - probe g p.1 p.2 (j+1)|} := by
      rintro ⟨z,G⟩ ⟨hz,hj⟩
      have a := hD z hz
      change first g z G = j+1 at hj
      have w := lt_of_not_ge (first_min (show j < first g z G by omega))
      have b := target_le (show 0 ≤ g z by linarith) (j+1)
      change 8 < |g z - probe g z G (j+1)|
      apply lt_abs.mpr
      exact Or.inl (by linarith)
    refine (measureReal_mono h).trans ((jump_bound hg (j+1) (by norm_num : (0:ℝ)<8)).trans ?_)
    refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by norm_num)
    have a := decay_pos (j+1)
    rw [← neg_div, div_le_iff₀ (by positivity)]
    linarith [decay_bound (j+1)]

theorem level_moment (hg : LipschitzWith 1 g) {D : Set E} (hm : MeasurableSet D)
    (hD : ∀ z ∈ D, 16 ≤ g z) :
    (∫⁻ p, (Prod.fst ⁻¹' D).indicator
      (fun p => ENNReal.ofReal (exp (first g p.1 p.2:ℝ))) p
        ∂(stdGaussian E).prod (stdGaussian E)) ≤ ENNReal.ofReal 4 := by
  rw [split_levels (f:= fun p : E × E => first g p.1 p.2) _ (measurable_fst hm) (first_m hg.continuous.measurable)
    (fun j => ENNReal.ofReal (exp j))]
  refine (sum_geo_bound (by norm_num : (0:ℝ)≤2) (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num) ?_).trans (le_of_eq (by norm_num))
  intro j
  rw [← ofReal_measureReal (measure_ne_top _ _), ← ENNReal.ofReal_mul (exp_pos _).le]
  refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left (level_prob hg hD j)
    (exp_pos _).le).trans ?_)
  rw [mul_left_comm,← exp_add, show (j:ℝ)+ -8*j = j*(-7:ℝ) by ring,exp_natCast_mul]
  have a : exp (-7) ≤ 1/2 := by
    rw [exp_neg, inv_le_comm₀ (exp_pos _) (by norm_num)]
    norm_num
    linarith [add_one_le_exp 7]
  gcongr

end GaussianTilts.Latency
