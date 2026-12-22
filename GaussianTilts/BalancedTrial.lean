module

public import GaussianTilts.BalancedLayers
public import GaussianTilts.BalancedLikelihood

@[expose] public section

/-! A lower bound on the value of continuation is averaged with the
current gate. The exponential penalty evaluates a Gaussian tail bound
without introducing a separate conditional probability kernel. -/

open MeasureTheory ProbabilityTheory Real Finset
open scoped BigOperators
noncomputable section
namespace GaussianTilts.Paper.Balanced.Arc

variable {d : ℕ} {P : Parameters} {f : E d → ℝ}

theorem stage_average (hp : Basic P) (hf : Measurable f) (p : Pair d)
    (k i j : ℕ) (b : E d) {c : ℝ}
    (h : ∀ ε, c ≤ ∫ G, givenDraw P f p k i j b (ε,G) ∂stdGaussian (Columns d (halfCount P i))) :
    c ≤ stage P f p k i j b := by
  rw [stage_eq hp hf]
  simpa only [Fintype.expect_const] using expect_le_expect (s := univ) (fun ε _ => h ε)

theorem stage_floor (hp : Basic P) (hf : Measurable f) (p : Pair d)
    (k i j : ℕ) (b : E d) : log (floorPay P i) ≤ stage P f p k i j b := by
  have hi := score_log_integrable (μ := tapeLaw P d) hp hf p k i j b measurable_id
  have h := integral_mono (integrable_const (log (floorPay P i))) hi
    (fun t => log_le_log (hp.floor_pos _) (score_floor hp f p t k i j b))
  simpa using! h

theorem stage_tilt (hp : Basic P) (hd : 0 < d) (hf : LipschitzWith 1 f) (p : Pair d)
    (k i j : ℕ) (b : E d) :
    log (mass P i) + lower (halfCount P (i+1)) (1.15 * s P i) (rate P f p (i+1) j b) ≤
      stage P f p k (i+1) j b := by
  have hs := hp.s_pos i
  refine stage_average hp hf.continuous.measurable p _ _ _ _ (fun ε => ?_)
  obtain ⟨hi,he⟩ := lemma19 _ _ (halfCount_pos P (i+1)) _
    (probe_lip hd hf P _ (center p (i+1) j b)) ε (tangent p (i+1) j)
    (1.15 * s P i) (by positivity)
  rw [slope_eq_rate] at he
  refine (add_le_add (le_refl (log (mass P i))) he).trans ?_
  have hj := given_integrable (μ := stdGaussian (Columns d (halfCount P (i+1))))
    hp hf.continuous.measurable p k (i+1) j b (D := fun G => (ε,G))
    (measurable_const.prodMk measurable_id)
  have hm : (∫ _G, log (mass P i) ∂stdGaussian (Columns d (halfCount P (i+1)))) =
      log (mass P i) := by simp
  rw [← hm,← integral_add (integrable_const _) hi]
  refine integral_mono ((integrable_const _).add hi) hj fun G => ?_
  refine le_trans ?_ (given_pay hp hf.continuous.measurable p k (i+1) j b (ε,G))
  rw [← log_mul (hp.mass_pos _).ne' (likelihood_pos _ _ _).ne']
  exact log_le_log (mul_pos (hp.mass_pos _) (likelihood_pos _ _ _))
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (hp.mass_pos _).le)

theorem given_continue (hp : Basic P) (hd : 0 < d) (hf : LipschitzWith 1 f) (p : Pair d)
    (k i j : ℕ) (b : E d) (D : Draw d (halfCount P i))
    {C a : ℝ} (hpass : passes P (radius p) i (statistic D.1 (readings P f p i j b D)))
    (hfuture : ∀ j' b', C + a * rate P f p (i+1) j' b' ≤ stage P f p k (i+1) j' b') :
    C + a * rate P f p i j b ≤ givenDraw P f p (k+1) i j b D := by
  have hi := (nextRate_integrable hd hf P p i j b).const_mul a
  have hj := layer_integrable (μ := nextLaw d) hp hf.continuous.measurable p (k+1) i j b
    (Z := fun N => (D,N)) (measurable_const.prodMk measurable_id)
  have h : (∫ N, C + a * nextRate P f p i j b N ∂nextLaw d) ≤ givenDraw P f p (k+1) i j b D :=
    integral_mono ((integrable_const C).add hi) hj (fun N =>
      (hfuture _ _).trans (layer_future hp hf.continuous.measurable p k i j b D N hpass))
  rw [integral_add (integrable_const _) hi,integral_const_mul,refinement hp hd hf,
    integral_const,probReal_univ,one_smul] at h
  exact h

section Tail

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [BorelSpace X] {T Y : X → ℝ} {u r M b : ℝ}

theorem gate_average (hT : LipschitzWith 1 T) (hY : Integrable Y (stdGaussian X))
    (hu : 0 ≤ u) (ht : r + u ≤ ∫ x, T x ∂stdGaussian X)
    (hb : b ≤ M) (hy : ∀ x, b ≤ Y x) (hm : ∀ x, r < T x → M ≤ Y x) :
    b + (1 - exp (-u^2/2)) * (M - b) ≤ ∫ x, Y x ∂stdGaussian X := by
  let a := exp (u*r) * (M-b)
  have ha : 0 ≤ a := mul_nonneg (exp_pos _).le (sub_nonneg.mpr hb)
  have h (x : X) : M - exp (-u*T x) * a ≤ Y x := by
    rcases lt_or_ge r (T x) with hx|hx
    · exact (sub_le_self _ (mul_nonneg (exp_pos _).le ha)).trans (hm x hx)
    · have he : 1 ≤ exp (-u*T x + u*r) := one_le_exp_iff.mpr
        (by linarith [mul_le_mul_of_nonneg_left hx hu])
      unfold a
      rw [← mul_assoc,← exp_add]
      linarith [le_mul_of_one_le_left (sub_nonneg.mpr hb) he,hy x]
  have hi := (lipschitz_exp_integrable hT (-u)).mul_const a
  have hj : (∫ x, M - exp (-u*T x) * a ∂stdGaussian X) ≤ ∫ x, Y x ∂stdGaussian X :=
    integral_mono ((integrable_const _).sub' hi) hY h
  rw [integral_sub (integrable_const _) hi,integral_const,probReal_univ,one_smul,
    integral_mul_const] at hj
  have he := mul_le_mul_of_nonneg_right (lipschitz_exp_bound hT (-u)) ha
  unfold a at he
  rw [NNReal.coe_one,← mul_assoc (exp _),← exp_add] at he
  have hz : -u * (∫ x, T x ∂stdGaussian X) + (1:ℝ)^2 * (-u)^2 / 2 + u*r ≤ -u^2/2 := by
    linarith [mul_le_mul_of_nonneg_left ht hu]
  have hh := mul_le_mul_of_nonneg_right (exp_le_exp.mpr hz) (sub_nonneg.mpr hb)
  unfold a at hj
  linarith

end Tail

theorem stage_continue (hp : Basic P) (hd : 0 < d) (hf : LipschitzWith 1 f) (p : Pair d)
    (k i j : ℕ) (b : E d) {C a r u : ℝ}
    (hu : 0 ≤ u) (ht : r + u ≤ rate P f p i j b)
    (hpass : ∀ T, r < T → passes P (radius p) i T)
    (hfuture : ∀ j' b', C + a * rate P f p (i+1) j' b' ≤ stage P f p k (i+1) j' b')
    (hg : log (floorPay P i) ≤ C + a * rate P f p i j b) :
    log (floorPay P i) + (1 - exp (-u^2/2)) *
      (C + a * rate P f p i j b - log (floorPay P i)) ≤ stage P f p (k+1) i j b := by
  refine stage_average hp hf.continuous.measurable p _ _ _ _ fun ε => ?_
  have hm := probe_lip hd hf P i (center p i j b)
  have hi := given_integrable (μ := stdGaussian (Columns d (halfCount P i)))
    hp hf.continuous.measurable p (k+1) i j b (D := fun G => (ε,G))
    (measurable_const.prodMk measurable_id)
  refine gate_average (stat_lip (halfCount_pos P i) hm ε ε (tangent p i j)) hi hu ?_ hg
    (fun G => (log_le_log (hp.floor_pos _) (payment_low hp _ _ _)).trans
      (given_pay hp hf.continuous.measurable p _ _ _ _ _))
    (fun G hx => given_continue hp hd hf p k i j b (ε,G) (hpass _ hx) hfuture)
  rw [stat_centred (halfCount_pos P i) hm,slope_eq_rate]
  exact ht

end GaussianTilts.Paper.Balanced.Arc
