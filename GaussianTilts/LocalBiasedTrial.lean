module

public import GaussianTilts.LocalJoint

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Local

/-! Integrate out the coin, its auxiliary variable, and the branch label.
The probability law of the signs is a product for each fixed score vector u. -/

def score {m : ℕ} (k : ℝ) (u : Fin m → ℝ) (ε : Signs m) := k * (1 + density u ε)

theorem score_pos {m : ℕ} {k : ℝ} (hk : 0 < k) (u : Fin m → ℝ) (ε : Signs m) :
    0 < score k u ε := mul_pos hk (add_pos zero_lt_one (density_pos _ _))

theorem score_measurable {m : ℕ} (k : ℝ) :
    Measurable (fun z : (Fin m → ℝ) × Signs m => score k z.1 z.2) := by
  have hs : Measurable sign := measurable_of_countable _
  unfold score density signFactor
  fun_prop

section Latent
variable {β : Type*} [MeasurableSpace β] {ν : Measure β} [IsProbabilityMeasure ν]
  {p q : β → ℝ}

def exchangeMass (ν : Measure β) (p q : β → ℝ) (v : β) :=
  ∫⁻ w, ENNReal.ofReal (exchangeCoin p q v w) ∂ν.tilted p

theorem promoted_exchange (hp : Integrable (fun v => Real.exp (p v)) ν)
    (hq : Integrable (fun v => Real.exp (q v)) ν) (v : β) :
    ENNReal.ofReal (Real.exp 2) * ENNReal.ofReal (normalized ν q v) *
      exchangeMass ν p q v = ENNReal.ofReal (normalized ν p v) := by
  have hn := normalized_pos hq v
  rw [exchangeMass, ← ofReal_integral_eq_lintegral_ofReal (exchange_integrable hp hq v)
      (Eventually.of_forall (fun _ => (Real.exp_pos _).le)),
    exchange_mean hp hq, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← ENNReal.ofReal_mul (mul_pos (Real.exp_pos _) hn).le,
    Real.exp_neg]
  congr 1
  field_simp

variable {m : ℕ} {k : ℝ}

/-- Sum of plain and sign-biased branches after a fixed column draw.
The first potential may depend on the signs through the reconstructed endpoints. -/
def signTrials (ν : Measure β) (p : Signs m → β → ℝ) (q : β → ℝ)
    (v : β) (u : Fin m → ℝ) (F : Signs m → ℝ≥0∞) :=
  (∫⁻ ε, exchangeMass ν (p ε) q v * F ε ∂fair m) +
    (∫⁻ ε, exchangeMass ν (p ε) q v * F ε ∂biased u)

theorem sign_trials_joint {p : Signs m → β → ℝ}
    (hp : ∀ ε, Integrable (fun v => Real.exp (p ε v)) ν)
    (hq : Integrable (fun v => Real.exp (q v)) ν) (hk : 0 ≤ k)
    (v : β) (u : Fin m → ℝ) (F : Signs m → ℝ≥0∞) :
    ENNReal.ofReal (Real.exp 2 * k) * (ENNReal.ofReal (normalized ν q v) *
      signTrials ν p q v u F) =
      ∫⁻ ε, ENNReal.ofReal (normalized ν (p ε) v) *
        (ENNReal.ofReal (score k u ε) * F ε) ∂fair m := by
  rw [signTrials, biased_density, ← lintegral_add_left (measurable_of_countable _) _,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr_ae
  refine Eventually.of_forall fun ε => ?_
  dsimp only
  rw [score, ENNReal.ofReal_mul hk,
    ENNReal.ofReal_add zero_le_one (density_pos _ _).le,
    ENNReal.ofReal_one, ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← promoted_exchange (hp ε) hq v]
  ring

end Latent

section Parametric
variable {X β : Type*} [MeasurableSpace X] [MeasurableSpace β] {ν : Measure β}
  [IsProbabilityMeasure ν]

theorem normalized_measurable {p : X → β → ℝ} (h : Measurable (Function.uncurry p)) :
    Measurable (fun z : X × β => normalized ν (p z.1) z.2) := by
  have hp : Measurable (fun x => partition ν (p x)) :=
    (StronglyMeasurable.integral_prod_right (ν := ν)
      (f := fun x v => Real.exp (p x v)) h.exp.stronglyMeasurable).measurable
  exact h.exp.div (hp.comp measurable_fst)

theorem tilted_lin_measurable {p : X → β → ℝ}
    (hp : Measurable (Function.uncurry p)) {f : X × β → ℝ≥0∞} (hf : Measurable f) :
    Measurable (fun x => ∫⁻ v, f (x,v) ∂ν.tilted (p x)) := by
  simp_rw [lintegral_tilted]
  exact Measurable.lintegral_prod_right'
    (((normalized_measurable (ν := ν) hp).ennreal_ofReal).mul hf)

end Parametric

end GaussianTilts.Local
