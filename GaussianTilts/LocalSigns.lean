module

public import GaussianTilts.LocalExchange
public import GaussianTilts.LocalProjection

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Local

/-! Independent fair and biased signs, including the conditional density μ_b/μ_f. -/

def sign : Bool → ℝ := fun s => if s then 1 else -1
def fairBit : Measure Bool := ENNReal.ofReal (1/2:ℝ) • Measure.count

@[simp] theorem sign_true : sign true = 1 := by rfl
@[simp] theorem sign_false : sign false = -1 := by rfl
@[simp] theorem sign_sq (s : Bool) : sign s ^ 2 = 1 := by cases s <;> simp
@[simp] theorem abs_sign (s : Bool) : |sign s| = 1 := by cases s <;> simp

instance : IsProbabilityMeasure fairBit where
  measure_univ := by
    rw [fairBit, smul_apply, smul_eq_mul, Measure.count_apply MeasurableSet.univ]
    simp only [Set.encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_bool]
    norm_num
    rw [← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_mul (by norm_num)]
    norm_num

theorem fairBit_point (s : Bool) : fairBit {s} = ENNReal.ofReal (1/2:ℝ) := by
  simp [fairBit]

theorem fairBit_integral (g : Bool → ℝ) :
    (∫ s, g s ∂fairBit) = (g true + g false)/2 := by
  rw [fairBit, integral_smul_measure, ENNReal.toReal_ofReal (by norm_num),
    integral_count, Fintype.sum_bool, smul_eq_mul]
  ring

def biasedBit (u : ℝ) := fairBit.tilted (fun s => sign s * u)
def signFactor (u : ℝ) (s : Bool) := Real.exp (sign s * u) / Real.cosh u

instance (u : ℝ) : IsProbabilityMeasure (biasedBit u) :=
  isProbabilityMeasure_tilted Integrable.of_finite

theorem signFactor_pos (u : ℝ) (s : Bool) : 0 < signFactor u s :=
  div_pos (Real.exp_pos _) (Real.cosh_pos _)

theorem biasedBit_point (u : ℝ) (s : Bool) :
    biasedBit u {s} = ENNReal.ofReal (Real.exp (sign s*u) / (2 * Real.cosh u)) := by
  rw [biasedBit, tilted_apply, lintegral_singleton, fairBit_point, fairBit_integral]
  simp only [sign_true, sign_false, one_mul, neg_one_mul, ← Real.cosh_eq]
  rw [← ENNReal.ofReal_mul (div_nonneg (Real.exp_pos _).le (Real.cosh_pos _).le)]
  congr 1
  ring

theorem bit_density (u : ℝ) (s : Bool) :
    biasedBit u {s} = ENNReal.ofReal (signFactor u s) * fairBit {s} := by
  rw [biasedBit_point, fairBit_point, ← ENNReal.ofReal_mul (signFactor_pos _ _).le,
    signFactor]
  congr 1
  ring

theorem signFactor_moment (u p : ℝ) :
    (∫ s, (signFactor u s)^p ∂fairBit) = Real.cosh (p*u) / (Real.cosh u)^p := by
  rw [fairBit_integral, signFactor, signFactor, sign_true, sign_false, one_mul, neg_one_mul,
    Real.div_rpow (Real.exp_pos _).le (Real.cosh_pos _).le,
    Real.div_rpow (Real.exp_pos _).le (Real.cosh_pos _).le,
    ← Real.exp_mul, ← Real.exp_mul, Real.cosh_eq (p*u)]
  rw [mul_comm u p, neg_mul, mul_comm u p]
  ring

variable {m : ℕ}

abbrev Signs (m : ℕ) := Fin m → Bool
def fair (m : ℕ) : Measure (Signs m) := Measure.pi (fun _ : Fin m => fairBit)
def biased (u : Fin m → ℝ) : Measure (Signs m) := Measure.pi (fun i => biasedBit (u i))
def density (u : Fin m → ℝ) (ε : Signs m) := ∏ i, signFactor (u i) (ε i)

instance (m : ℕ) : IsProbabilityMeasure (fair m) := by unfold fair; infer_instance
instance (u : Fin m → ℝ) : IsProbabilityMeasure (biased u) := by unfold biased; infer_instance

theorem density_pos (u : Fin m → ℝ) (ε : Signs m) : 0 < density u ε :=
  Finset.prod_pos fun _ _ => signFactor_pos _ _

theorem biased_point (u : Fin m → ℝ) (ε : Signs m) :
    biased u {ε} = ENNReal.ofReal (density u ε) * fair m {ε} := by
  rw [biased, fair, density, Measure.pi_singleton, Measure.pi_singleton,
    ENNReal.ofReal_prod_of_nonneg (fun i _ => (signFactor_pos _ _).le), ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl (fun i _ => bit_density _ _)

theorem biased_density (u : Fin m → ℝ) (f : Signs m → ℝ≥0∞) :
    (∫⁻ ε, f ε ∂biased u) = ∫⁻ ε, ENNReal.ofReal (density u ε) * f ε ∂fair m := by
  rw [lintegral_fintype, lintegral_fintype]
  refine Finset.sum_congr rfl (fun ε _ => ?_)
  rw [biased_point]
  ac_rfl

theorem signFactor_log (u : ℝ) (s : Bool) :
    Real.log (signFactor u s) = sign s*u - Real.log (Real.cosh u) := by
  rw [signFactor, Real.log_div (Real.exp_pos _).ne' (Real.cosh_pos _).ne', Real.log_exp]

theorem density_log (u : Fin m → ℝ) (ε : Signs m) :
    Real.log (density u ε) = ∑ i, (sign (ε i)*u i - Real.log (Real.cosh (u i))) := by
  rw [density, Real.log_prod (fun _ _ => (signFactor_pos _ _).ne')]
  exact Finset.sum_congr rfl fun _ _ => signFactor_log _ _

theorem positive_prod_rpow {ι : Type*} [Fintype ι] {f : ι → ℝ} (hf : ∀ i, 0 < f i) (p : ℝ) :
    (∏ i, f i)^p = ∏ i, (f i)^p :=
  (Real.finsetProd_rpow Finset.univ f (fun i _ => (hf i).le) p).symm

theorem sign_density_moment (u : Fin m → ℝ) (p : ℝ) :
    (∫ ε, (density u ε)^p ∂fair m) = ∏ i, Real.cosh (p*u i) / (Real.cosh (u i))^p := by
  simp only [density, positive_prod_rpow (fun i => signFactor_pos _ _)]
  rw [fair, integral_fintype_prod_eq_prod (fun i => fun s => (signFactor (u i) s)^p)]
  exact Finset.prod_congr rfl (fun i _ => signFactor_moment _ _)

def mode (ε : Signs m) : Fin m → ℝ := fun i => sign (ε i) / Real.sqrt m

theorem mode_unit (hm : 0 < m) (ε : Signs m) : ∑ i, (mode ε i)^2 = 1 := by
  simp [mode, div_pow, Real.sq_sqrt (Nat.cast_nonneg m), hm.ne']

theorem mode_projection {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ε : Signs m) (G : Columns (Fin m) E) :
    mix (mode ε) G = (Real.sqrt m)⁻¹ • ∑ i, sign (ε i) • G i := by
  simp only [mix, mode, div_eq_inv_mul, Finset.smul_sum, smul_smul]

/-- Conditional reconstruction of V in Appendix D.3. -/
theorem mode_reconstruction {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ε : Signs m) (G : Columns (Fin m) E) (w : E) (i : Fin m) :
    reconstruct (mode ε) G w i =
      G i - (sign (ε i) / m) • (∑ j, sign (ε j) • G j) +
        (sign (ε i) / Real.sqrt m) • w := by
  change G i - (mode ε i) • mix (mode ε) G + (mode ε i) • w = _
  rw [mode_projection, smul_smul, mode, ← div_eq_mul_inv, div_div, ← sq,
    Real.sq_sqrt (Nat.cast_nonneg m)]

end GaussianTilts.Local
