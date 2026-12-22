module
public import GaussianTilts.BalancedMajorants
public import GaussianTilts.BalancedSharper
public import GaussianTilts.MissShift

@[expose] public section

/-! For a positively shifted Gaussian, odd majorization on the positive
half-line suffices. The reflected densities are compared at the same point. -/

open MeasureTheory ProbabilityTheory Real
noncomputable section
namespace GaussianTilts.Paper.Balanced.Moments

theorem odd_integral {t : ℝ} (ht : 0 ≤ t) {D : ℝ → ℝ} (hm : Measurable D)
    (ho : ∀ x, D (-x) = -D x) (hp : ∀ x, 0 ≤ x → 0 ≤ D x) :
    0 ≤ ∫ z, D (t+z) ∂seedLaw := by
  rw [Miss.shift_mean t hm]
  let f := fun z => Miss.likelihood t z * D z
  change 0 ≤ ∫ z, f z ∂seedLaw
  by_cases h : Integrable f seedLaw
  · have h' : MeasurePreserving (fun g : ℝ => -g) seedLaw seedLaw :=
      ⟨measurable_neg,by simp [seedLaw,gaussianReal_map_neg]⟩
    have hi : Integrable (fun x => f (-x)) seedLaw := h'.integrable_comp_of_integrable h
    have he (x : ℝ) (hx : 0 ≤ x) : 0 ≤ f x + f (-x) := by
      unfold f Miss.likelihood
      rw [ho,mul_neg,← sub_eq_add_neg,← sub_mul]
      exact mul_nonneg (sub_nonneg.mpr (exp_le_exp.mpr
        (sub_le_sub (mul_le_mul_of_nonneg_left (neg_le_self hx) ht) le_rfl))) (hp x hx)
    have hb : 0 ≤ ∫ x, f x + f (-x) ∂seedLaw := integral_nonneg fun x => by
      rcases le_total 0 x with hx|hx
      · exact he x hx
      · simpa only [Pi.zero_apply,neg_neg,add_comm] using he (-x) (neg_nonneg.mpr hx)
    rw [integral_add h hi,← seed_reflect h] at hb
    linarith
  · rw [integral_undef h]

theorem odd_scalar {l v : ℝ} (hl : 0 ≤ l) (hv : 0 ≤ v) {D : ℝ → ℝ} (hm : Measurable D)
    (ho : ∀ x, D (-x) = -D x) (hp : ∀ x, 0 ≤ x → 0 ≤ D x) :
    0 ≤ ∫ z, D (scalar 24 l v z) ∂seedLaw := by
  let m : ℝ := (↑(2*24:ℕ))
  have h := odd_integral (t := v/√m) (D := fun x => D (l*x/√m))
    (by positivity) (hm.comp (by fun_prop)) (fun x => by rw [mul_neg,neg_div,ho])
    (fun x hx => hp _ (by positivity))
  simpa only [scalar,m,add_comm] using h

theorem measurable_tanh : Measurable tanh := by
  simp only [show tanh = fun x => sinh x / cosh x by ext; exact tanh_eq_sinh_div_cosh _]
  fun_prop

theorem bias_nonneg {l v : ℝ} (hl : 0 ≤ l) (hv : 0 ≤ v) : 0 ≤ meanBias 24 l v := by
  refine odd_scalar hl hv measurable_tanh tanh_neg fun x hx => ?_
  rw [tanh_eq_sinh_div_cosh]
  exact div_nonneg (sinh_nonneg_iff.mpr hx) (cosh_pos _).le

theorem eval_measurable (cs : List ℝ) (k : ℕ) : Measurable (fun x => eval x k cs) := by
  induction cs generalizing k with
  | nil => simp only [eval]; fun_prop
  | cons a cs ih => exact (by fun_prop : Measurable fun x : ℝ => a*x^k).add (ih _)

def predicted (l v : ℝ) (cs : List ℝ) := average (l*v/48) (l^2/48) 0 1 (l*v/48) cs

theorem bias_bound {l v : ℝ} (hl : 0 ≤ l) (hv : 0 ≤ v) {cs : List ℝ}
    (ho : ∀ x, eval (-x) 0 cs = -eval x 0 cs)
    (hp : ∀ {x}, 0 ≤ x → tanh x ≤ eval x 0 cs) :
    meanBias 24 l v ≤ predicted l v cs := by
  have hi : Integrable (fun g => tanh (scalar 24 l v g)) seedLaw := by
    simpa only [channel_plus] using channel_tanh 24 l v 1
  have h := odd_scalar hl hv (D := fun x => eval x 0 cs - tanh x)
    ((eval_measurable cs 0).sub measurable_tanh) (fun x => by rw [ho,tanh_neg]; ring)
    (fun _ hx => sub_nonneg.mpr (hp hx))
  rw [integral_sub (scalar_int _ _ _) hi] at h
  exact (sub_nonneg.mp h).trans_eq (scalar_avg _ _ _)

theorem meanLog_bound (l v : ℝ) {cs : List ℝ} (hp : ∀ x, log (cosh x) ≤ eval x 0 cs) :
    meanLog 24 l v ≤ predicted l v cs := by
  have hi : Integrable (fun g => log (cosh (scalar 24 l v g))) seedLaw := by
    simpa only [channel_plus] using channel_log 24 l v 1
  exact (integral_mono hi (scalar_int l v cs) (fun z => hp _)).trans_eq (scalar_avg _ _ _)

theorem correction_positive (n : ℕ) (q : ℝ) : 0 < correction n q := by
  apply Finset.sum_pos'
  · intro i _
    rw [pow_mul]
    positivity
  · exact ⟨0, by simp, by simp⟩

theorem bias_upper {q Q : ℝ} (hq : 0 ≤ q) (h : q ≤ Q) (n : ℕ) :
    correction n q ≤ correction n Q := by
  apply Finset.sum_le_sum
  intro i _
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq h _) (by positivity)

end GaussianTilts.Paper.Balanced.Moments
