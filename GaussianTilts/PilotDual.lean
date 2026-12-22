module

public import GaussianTilts.PilotModel
public import GaussianTilts.TransportMixture

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section

namespace GaussianTilts.Pilot

/-! Joint-law calculation for the noisy observation and posterior resampling.
All changes of variables are in finite-dimensional Gaussian measures. -/

open Interpolation Transport

variable {d : ℕ} {L ξ a : ℝ} {f u v : Space d → ℝ}

def prior (f : Space d → ℝ) (a : ℝ) := nu f (logZ f - a)

def weight (f : Space d → ℝ) (a : ℝ) (x : Space d) :=
  Real.exp (soft (f x - a))

def mass (f : Space d → ℝ) (L a : ℝ) (y : Space d) :=
  ∫ w, Real.exp (potential f L a y w) ∂gaussian d

theorem prior_finite (hf : IsObserved (L^2) ξ f) (a : ℝ) :
    IsFiniteMeasure (prior f a) := by
  have := hf.probability
  constructor
  rw [prior, nu, add_apply, smul_apply, measure_univ,
    measure_univ, smul_eq_mul, mul_one]
  exact ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, ENNReal.ofReal_lt_top⟩

theorem prior_integral (hf : IsObserved (L^2) ξ f) (a : ℝ) (v : Space d → ℝ) :
    (∫ x, v x ∂prior f a) = ∫ x, weight f a x * v x ∂gaussian d := by
  have hm : Measurable fun x => ENNReal.ofReal (weight f a x) := by
    have := hf.1
    unfold weight
    fun_prop
  have he : prior f a = (gaussian d).withDensity (fun x => ENNReal.ofReal (weight f a x)) := by
    rw [prior, nu_as_density hf]
    congr 1
    funext x
    rw [weight, exp_soft, centered]
    congr 3
    ring
  rw [he, integral_withDensity_eq_integral_toReal_smul hm
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [weight, ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul]

theorem weight_integrable (hf : IsObserved (L^2) ξ f) (a : ℝ) :
    Integrable (weight f a) (gaussian d) := by
  change Integrable (fun x => Real.exp (soft (f x - a))) (gaussian d)
  simp_rw [exp_soft, Real.exp_sub]
  exact (integrable_const _).add (hf.integrable_exp.div_const _)

theorem mass_pos (hL : 1 ≤ L) (hf : IsObserved (L^2) ξ f) (a : ℝ) (y : Space d) :
    0 < mass f L a y := integral_exp_pos (potential_observed hL hf a y).integrable_exp

theorem posterior_const (hL : 1 ≤ L) (hf : IsObserved (L^2) ξ f) (a c : ℝ) :
    posterior f L a (fun _ => c) = fun _ => c := by
  funext y
  have := (potential_observed hL hf a y).probability
  simp [posterior]

theorem step_const (hL : 1 ≤ L) (hf : IsObserved (L^2) ξ f) (a c : ℝ) :
    step f L a (fun _ => c) = fun _ => c := by
  funext x
  simp [step, posterior_const hL hf, noise]

theorem step_sub (hL : 1 ≤ L) (hf : IsObserved (L^2) ξ f) (a : ℝ)
    (hu : BM u) (hv : BM v) :
    step f L a (fun x => u x - v x) = fun x => step f L a u x - step f L a v x := by
  have he : posterior f L a (fun x => u x - v x) =
      fun y => posterior f L a u y - posterior f L a v y := by
    funext y
    have := (potential_observed hL hf a y).probability
    exact integral_sub ((hu.comp (by unfold residual; fun_prop)).int _)
      ((hv.comp (by unfold residual; fun_prop)).int _)
  unfold step
  rw [he]
  funext x
  exact integral_sub (((hu.posterior hL hf a).comp (by unfold observation; fun_prop)).int _)
    (((hv.posterior hL hf a).comp (by unfold observation; fun_prop)).int _)

/-- Adjointness with the unnormalized observation law, proved by an explicit
orthogonal Gaussian change of variables and Fubini. -/
theorem disintegration (hL : 1 ≤ L) (hf : IsObserved (L^2) ξ f) (a : ℝ)
    (hv : BM v) (hu : BM u) :
    (∫ x, v x * noise L u x ∂prior f a) =
      ∫ y, mass f L a y * (posterior f L a v y * u y) ∂gaussian d := by
  let F : Pair d → ℝ := fun z => weight f a z.1 * (v z.1 * u (arc (angle L) z))
  let G : Pair d → ℝ := fun z => weight f a (arc (-angle L) z) *
    (v (arc (-angle L) z) * u z.1)
  have hF : Integrable F (pairLaw d) :=
    ((hv.comp measurable_fst).mul (hu.comp (arc_continuous _).measurable)).int_mul
      ((weight_integrable hf _).comp_fst _)
  have hG : Integrable G (pairLaw d) :=
    ((hv.comp (arc_continuous _).measurable).mul (hu.comp measurable_fst)).int_mul
      ((arc_law _).integrable_comp_of_integrable (weight_integrable hf _))
  have he : (∫ z, F z ∂pairLaw d) = ∫ z, G z ∂pairLaw d := by
    have hm : Measurable G := by
      have := hf.1
      have := hu.meas
      have := hv.meas
      unfold G weight
      fun_prop
    rw [← integral_rotation (angle L) hm]
    simp only [G, F, arc_inverse]
  rw [integral_prod _ hF, integral_prod _ hG] at he
  rw [prior_integral hf]
  refine Eq.trans ?_ (he.trans ?_)
  · apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      simp only [F, noise, observation, integral_const_mul]
  · apply integral_congr_ae
    refine Eventually.of_forall fun y => ?_
    dsimp only
    rw [posterior_eq, ← mul_assoc]
    change _ = mass f L a y *
      ((∫ w, weight f a (residual L y w) * v (residual L y w) ∂gaussian d) /
        mass f L a y) * _
    rw [mul_div_cancel₀ _ (mass_pos hL hf a y).ne', ← integral_mul_const]
    simp only [G, residual, mul_assoc]

theorem symmetric (hL : 1 ≤ L) (hf : IsObserved (L^2) ξ f) (a : ℝ)
    (hv : BM v) (hu : BM u) :
    (∫ x, v x * step f L a u x ∂prior f a) =
      ∫ x, u x * step f L a v x ∂prior f a := by
  rw [step, step, disintegration hL hf a hv (hu.posterior hL hf a),
    disintegration hL hf a hu (hv.posterior hL hf a)]
  simp_rw [mul_comm (posterior f L a v _) (posterior f L a u _)]

theorem stationary (hL : 1 ≤ L) (hf : IsObserved (L^2) ξ f) (a : ℝ) (hv : BM v) :
    (∫ x, step f L a v x ∂prior f a) = ∫ x, v x ∂prior f a := by
  simpa only [one_mul, mul_one, step_const hL hf] using
    symmetric hL hf a (bm_const 1) hv

theorem positive (hL : 1 ≤ L) (hf : IsObserved (L^2) ξ f) (a : ℝ) (hv : BM v) :
    0 ≤ ∫ x, v x * step f L a v x ∂prior f a := by
  rw [step, disintegration hL hf a hv (hv.posterior hL hf a)]
  exact integral_nonneg fun y =>
    mul_nonneg (mass_pos hL hf a y).le (mul_self_nonneg _)

theorem posterior_square (hL : 1 ≤ L) (hf : IsObserved (L^2) ξ f)
    (a : ℝ) (hv : BM v) :
    (∫ x, noise L (fun y => (posterior f L a v y)^2) x ∂prior f a) =
      ∫ x, v x * step f L a v x ∂prior f a := by
  simpa only [step, one_mul, pow_two, posterior_const hL hf] using
    (disintegration hL hf a (bm_const 1) (hv.posterior hL hf a).sq).trans
      (by simpa only [step, one_mul, pow_two, posterior_const hL hf] using
        (disintegration hL hf a hv (hv.posterior hL hf a)).symm)

end GaussianTilts.Pilot
