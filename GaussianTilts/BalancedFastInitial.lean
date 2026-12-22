module
public import GaussianTilts.BalancedFastTable
public import GaussianTilts.BalancedNormal
public import GaussianTilts.BalancedRefined

@[expose] public section

/-! The initial level of the 48-column construction. For large slopes,
the lower bound on continuation uses a one-sided Gaussian estimate. -/

open MeasureTheory ProbabilityTheory Real
open scoped BigOperators
noncomputable section
namespace GaussianTilts.Paper.Balanced.Arc

variable {d : ℕ} {f : E d → ℝ}

theorem fast_middle (comparison : Pinelis) (hd : 0 < d) (hf : LipschitzWith 1 f)
    (p : Pair d) (k j : ℕ) (hv : 0 ≤ rate fast f p 0 j 0)
    (hu : rate fast f p 0 j 0 ≤ 9) :
    2.233 * rate fast f p 0 j 0 - 2.649 ≤ stage fast f p k 0 j 0 := by
  refine stage_average fast_basic hf.continuous.measurable p _ _ _ _ (fun ε => ?_)
  obtain ⟨t,ht,he₀⟩ := fast_table ε hv hu
  have hm := probe_lip hd hf fast 0 (center p 0 j 0)
  have hn := halfCount_pos fast 0
  have hi := (lemma19 _ _ hn _ hm ε (tangent p 0 j) 2.9 (by norm_num)).1
  have hj := (lemma19 _ _ hn _ hm ε (tangent p 0 j) 6.9 (by norm_num)).1
  have he := (lemma23 comparison _ _ hn _ hm ε (tangent p 0 j) 2.9 (by norm_num)).2.2
  have he' := (lemma23 comparison _ _ hn _ hm ε (tangent p 0 j) 6.9 (by norm_num)).2.2
  rw [slope_eq_rate] at he he'
  refine he₀.trans ((Tangent.affine_mono ht he he').trans ?_)
  obtain ⟨hk,heq⟩ := Tangent.integral_affine t hi hj
  rw [← heq]
  have hI := given_integrable (μ := stdGaussian (Columns d (halfCount fast 0)))
    fast_basic hf.continuous.measurable p k 0 j 0 (D := fun G => (ε,G))
    (measurable_const.prodMk measurable_id)
  refine integral_mono hk hI (fun G => ?_)
  exact (Tangent.lower fast_basic ht (likelihood_pos _ _ _) (likelihood_pos _ _ _)).trans
    (given_pay fast_basic hf.continuous.measurable p k 0 j 0 (ε,G))

theorem fast_gate (rearrange : Ehrhard)
    {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X] {T Y : X → ℝ} {M b : ℝ}
    (hT : LipschitzWith 1 T) (hY : Integrable Y (stdGaussian X))
    (ht : 9 ≤ ∫ x, T x ∂stdGaussian X)
    (hb : b ≤ M) (hy : ∀ x, b ≤ Y x) (hm : ∀ x, 6.55 < T x → M ≤ Y x) :
    b + (1 - 0.012) * (M - b) ≤ ∫ x, Y x ∂stdGaussian X := by
  have hn : LipschitzWith 1 (fun x => -T x) := hT.neg
  have hp := (gaussian_excess (t := 2.44) (h := -6.56) rearrange hn (by
    rw [integral_neg,NNReal.coe_one]; linarith)).trans psi_fast
  have hi := (above_integrable (μ := stdGaussian X) hn.continuous.measurable (-6.56))
  have hh : (∫ x, M - above (-6.56) (-T x) * (M-b) ∂stdGaussian X) ≤
      ∫ x, Y x ∂stdGaussian X := by
    refine integral_mono ((integrable_const M).sub' (hi.mul_const _)) hY fun x => ?_
    simp only [above]
    split
    · linarith [hy x]
    · linarith [hm x (by linarith)]
  rw [integral_sub (integrable_const _) (hi.mul_const _),integral_const,probReal_univ,
    one_smul,integral_mul_const] at hh
  linarith only [hh,mul_le_mul_of_nonneg_right hp (sub_nonneg.mpr hb)]

theorem fast_mass : -5.992 ≤ log 0.0025 := by
  rw [le_log_iff_exp_le (by norm_num)]
  apply exp_reduce (y := 0.68763301) <;> norm_num [polynomial,Finset.sum_range_succ,Nat.factorial]

theorem fast_plain : 1.536 ≤ log 4.65 := by
  rw [le_log_iff_exp_le (by norm_num)]
  apply exp_reduce (y := 1.10075907) <;> norm_num [polynomial,Finset.sum_range_succ,Nat.factorial]

theorem fast_gain {v : ℝ} (hv : 9 ≤ v) :
    let c := log (mass fast 0) - 0.675 * s fast 0 ^2 + s fast 0 * v
    log (floorPay fast 0) ≤ c ∧
    2.233*v - 2.649 ≤ log (floorPay fast 0) +
      (1 - 0.012) * (c - log (floorPay fast 0)) := by
  simp only [floorPay,mass,s,fast,pow_zero,mul_one]
  have hlog := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4.65)
  constructor <;> linarith only [hv,hlog,fast_mass,fast_plain]

theorem fast_initial (rearrange : Ehrhard) (comparison : Pinelis)
    (hd : 0 < d) (hf : LipschitzWith 1 f) (p : Pair d) (k j : ℕ) (hk : covers fast p k) :
    2.233 * rate fast f p 0 j 0 - 2.649 ≤ stage fast f p (k+1) 0 j 0 := by
  let v := rate fast f p 0 j 0
  rcases le_total v 0 with hv|hv
  · refine le_trans ?_ (stage_floor fast_basic hf.continuous.measurable p (k+1) 0 j 0)
    change 2.233 * v - 2.649 ≤ log 4.65
    linarith only [fast_plain,hv]
  rcases le_total v 9 with hu|hu
  · exact fast_middle comparison hd hf p _ j hv hu
  obtain ⟨hg,hb⟩ := fast_gain hu
  refine hb.trans (stage_average fast_basic hf.continuous.measurable p _ _ _ _ fun ε => ?_)
  have hm := probe_lip hd hf fast 0 (center p 0 j 0)
  have hi := given_integrable (μ := stdGaussian (Columns d (halfCount fast 0)))
    fast_basic hf.continuous.measurable p (k+1) 0 j 0 (D := fun G => (ε,G))
    (measurable_const.prodMk measurable_id)
  have hk' : covers fast p (0+k) := by simpa
  have hfuture := fun j' b' => refined fast_basic (by norm_num [fast]) hd hf p k 0 j' b' hk'
  refine fast_gate rearrange (stat_lip (halfCount_pos fast 0) hm ε ε (tangent p 0 j))
    hi ?_ hg
    (fun G => (log_le_log (fast_basic.floor_pos _) (payment_low fast_basic _ _ _)).trans
      (given_pay fast_basic hf.continuous.measurable p _ _ _ _ _))
    (fun G hx => given_continue fast_basic hd hf p k 0 j 0 (ε,G) hx hfuture)
  rw [stat_centred (halfCount_pos fast 0) hm,slope_eq_rate]
  exact hu

end GaussianTilts.Paper.Balanced.Arc
