module

public import GaussianTilts.LocalScore

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Local

/-! Column integration in Appendix D.4. Product integration over columns applies to the unconditional
reference trial only. The order p may be any real with p ≥ 1 and p(p-1)t² < m. -/

variable {m d : ℕ} {β : Type*} {δ ξ h t p : ℝ}
  {l l₀ : Space d → β → ℝ}

theorem gaussian_product {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {f : E → ℝ} (hf : Measurable f) (hn : ∀ x, 0 ≤ f x)
    (hi : Integrable f (stdGaussian E)) (m : ℕ) :
    (∫⁻ x, ENNReal.ofReal (∏ b, f (x b)) ∂stdGaussian (Columns (Fin m) E)) =
      ENNReal.ofReal ((∫ z, f z ∂stdGaussian E)^m) := by
  have hm : Measurable (fun x : Columns (Fin m) E => ENNReal.ofReal (∏ b, f (x b))) := by
    refine Measurable.ennreal_ofReal (Finset.measurable_fun_prod _ (fun b _ => ?_))
    exact hf.comp (PiLp.continuous_apply _ _ b).measurable
  have hp := Integrable.fintype_prod (μ := fun _ : Fin m => stdGaussian E)
    (f := fun _ => f) (fun _ => hi)
  rw [← stdGaussian_family, lintegral_map hm (PiLp.continuous_toLp _ _).measurable]
  rw [← ofReal_integral_eq_lintegral_ofReal hp
    (Eventually.of_forall fun _ => Finset.prod_nonneg (fun _ _ => hn _)),
    integral_fintype_prod_eq_prod (fun _ : Fin m => f), Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

def exponent (p t : ℝ) (m : ℕ) := p*(p-1)*t^2/m

theorem signal_exponent (l : Space d → β → ℝ) (δ h t p : ℝ) (U : Space d) (v : β)
    (V : MatrixSample d m) :
    Real.exp (p*(p-1)/2 * ∑ i, (signal l δ h t U v V i)^2) =
      ∏ b, Real.exp (exponent p t m * (response l δ h U v V b)^2/2) := by
  rw [Finset.mul_sum, Real.exp_sum]
  refine Finset.prod_congr rfl (fun b _ => ?_)
  rw [signal, div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg m), exponent]
  congr 1
  ring

theorem lintegral_sign_density (u : Fin m → ℝ) (hp : 1 ≤ p) :
    (∫⁻ ε, ENNReal.ofReal ((density u ε)^p) ∂fair m) ≤
      ENNReal.ofReal (Real.exp (p*(p-1)/2 * ∑ i, (u i)^2)) := by
  rw [← ofReal_integral_eq_lintegral_ofReal Integrable.of_finite
    (Eventually.of_forall (fun ε => Real.rpow_nonneg (density_pos u ε).le p))]
  exact ENNReal.ofReal_mono (sign_density_moment_le u hp)

variable [MeasurableSpace β] {ν : Measure β}
namespace Regular
variable (H : Regular ν l l₀ δ ξ)
include H

theorem response_subgaussian (hh : 0 < h) (U : Space d) (v : β) :
    HasSubgaussianMGF (difference l₀ δ h U v) 1 (gaussian d) := by
  have hs := gaussian_subgaussian_hilbert (H.difference_lip hh U v)
  simpa only [odd_center (difference_odd l₀ δ h U v), sub_zero] using hs

theorem rho_ideal_bound (hm : 0 < m) (hh : 0 < h) (hp : 1 ≤ p) (ht : p*(p-1)*t^2 < m)
    (U : Space d) (v : β) :
    (∫⁻ V, ∫⁻ ε, ENNReal.ofReal ((density (signal l₀ δ h t U v V) ε)^p)
      ∂fair m ∂columnLaw d m) ≤ ENNReal.ofReal ((Real.sqrt (1-exponent p t m))⁻¹ ^m) := by
  let s := exponent p t m
  let X := difference l₀ δ (h*Real.sqrt m) U v
  have hmp : 0 < (m:ℝ) := by positivity
  have hs : 0 ≤ s := div_nonneg (mul_nonneg (mul_nonneg (by linarith)
    (sub_nonneg.mpr hp)) (sq_nonneg _)) hmp.le
  have hs' : s < 1 := (div_lt_one hmp).mpr ht
  have hx : HasSubgaussianMGF X 1 (gaussian d) := H.response_subgaussian (by positivity) _ _
  have hmX : Measurable X := (H.difference_lip (by positivity) _ _).continuous.measurable
  let f := fun x => Real.exp (s * (X x)^2/2)
  have hf : Measurable f := by unfold f; fun_prop
  have hn : ∀ x, 0 ≤ f x := fun x => (Real.exp_pos _).le
  calc
    _ ≤ ∫⁻ V, ENNReal.ofReal (∏ b, f (V b)) ∂columnLaw d m := by
      refine lintegral_mono (fun V => ?_)
      exact (lintegral_sign_density _ hp).trans_eq
        (congrArg ENNReal.ofReal (signal_exponent _ _ _ _ _ _ _ _))
    _ = ENNReal.ofReal ((∫ z, f z ∂gaussian d)^m) :=
      gaussian_product hf hn (subgaussian_square_integrable hmX hx hs hs') m
    _ ≤ _ := ENNReal.ofReal_mono (pow_le_pow_left₀ (integral_nonneg hn)
      (subgaussian_square_integral hmX hx hs hs') _)

theorem rho_observed_bound (hm : 0 < m) (hh : 0 < h) (hp : 1 ≤ p)
    (ht : p*(p-1)*t^2 < m) (ht' : 0 ≤ t) (U : Space d) (v : β) :
    (∫⁻ V, ∫⁻ ε, ENNReal.ofReal ((density (signal l δ h t U v V) ε)^p)
      ∂fair m ∂columnLaw d m) ≤
      ENNReal.ofReal (Real.exp (p*(2*t*(ξ/(δ*h)))) * ((Real.sqrt (1-exponent p t m))⁻¹ ^m)) := by
  let e := Real.exp (p*(2*t*(ξ/(δ*h))))
  have he : 0 < e := Real.exp_pos _
  rw [ENNReal.ofReal_mul he.le]
  refine le_trans ?_ (mul_le_mul_right (H.rho_ideal_bound hm hh hp ht U v) _)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono (fun V => ?_)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono (fun ε => ?_)
  rw [← ENNReal.ofReal_mul he.le]
  apply ENNReal.ofReal_mono
  rw [← Real.log_le_log_iff (Real.rpow_pos_of_pos (density_pos _ _) _)
    (mul_pos he (Real.rpow_pos_of_pos (density_pos _ _) _)), Real.log_rpow (density_pos _ _),
    Real.log_mul he.ne' (Real.rpow_pos_of_pos (density_pos _ _) _).ne',
    Real.log_rpow (density_pos _ _), Real.log_exp]
  linarith [mul_le_mul_of_nonneg_left (abs_le.mp (H.signal_error hh ht' U v ε V hm)).2
    (show 0 ≤ p by linarith)]

end Regular

def order : ℝ := 9/4

theorem order_ge : 1 ≤ order := by norm_num [order]
theorem exponent_aux (i : ℕ) : order*(order-1)*(bias i)^2 ≤ 0.0274*(amp i)^2 := by
  have hb : bias i ≤ 0.0985*amp i := by
    unfold bias
    linarith [mul_le_mul_of_nonneg_right Real.pi_lt_d2.le (amp_pos i).le, amp_pos i]
  have hs := pow_le_pow_left₀ (bias_pos i).le hb 2
  unfold order
  linarith [sq_nonneg (amp i)]

theorem exponent_lt (i : ℕ) : order*(order-1)*(bias i)^2 < (rows i:ℝ) := by
  rw [rows_real]
  linarith [exponent_aux i, sq_nonneg (amp i)]

theorem exponent_small (i : ℕ) : exponent order (bias i) (rows i) ≤ 0.014 := by
  rw [exponent, rows_real, div_le_iff₀ (by positivity)]
  linarith [exponent_aux i, sq_nonneg (amp i)]

theorem rho_numerical (i : ℕ) :
    (Real.sqrt (1-exponent order (bias i) (rows i)))⁻¹ ^rows i ≤
      Real.exp (order * (0.0062*(amp i)^2)) := by
  let s := exponent order (bias i) (rows i)
  have hs : s ≤ 0.014 := exponent_small _
  have hm : 0 < (rows i:ℝ) := by exact_mod_cast rows_pos _
  have ht : 0 < 1 - s := by linarith
  have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr ht)
  rw [Real.log_inv, show (1-s)⁻¹ - 1 = s/(1-s) by field_simp; ring] at hl
  rw [← Real.log_le_iff_le_exp (by exact pow_pos (inv_pos.mpr (Real.sqrt_pos.mpr ht)) _),
    Real.log_pow, Real.log_inv, Real.log_sqrt ht.le]
  have hi : (rows i:ℝ) * (-Real.log (1-s)) ≤ (rows i:ℝ) * (s/(1-s)) :=
    mul_le_mul_of_nonneg_left hl hm.le
  have haux : (rows i:ℝ) * (s/(1-s)) ≤ 2*(order*(0.0062*(amp i)^2)) := by
    rw [← mul_div_assoc, div_le_iff₀ ht]
    have he : (rows i:ℝ)*s = order*(order-1)*(bias i)^2 := mul_div_cancel₀ _ hm.ne'
    rw [he]
    refine (exponent_aux i).trans ?_
    unfold order
    linarith [mul_le_mul_of_nonneg_left hs (sq_nonneg (amp i)), sq_nonneg (amp i)]
  linarith

end GaussianTilts.Local
