module

public import GaussianTilts.StepLog

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts

namespace Step
variable {d : ℕ} {n : ℝ} {g : Space d → ℝ}

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {m : ℕ}
variable {Υ : Type*} [MeasurableSpace Υ] {ν : Measure Υ} [IsProbabilityMeasure ν]
variable {C : ℝ} {V : Space d → Υ → ℝ}

namespace Sensor
variable (p : Sensor d Ω)

theorem log_large (μ : Measure Ω) [IsProbabilityMeasure μ] (m : ℕ)
    (hn : 24 ≤ n) (h : p.accurate μ n g) (hC : 0 ≤ C)
    (hc : 2*(C+3) ≤ Real.sqrt n) (hv : Extra ν C n g V)
    (x : Space d) (hx : 1 < g x) :
    g x ≤ ∫ t, Real.log (p.forward n V x t) ∂tapeLaw d μ m ν := by
  let H (u : Ω) := ∫ t, Real.log (p.forward n V x (u,t)) ∂(restLaw d μ m).prod ν
  have h₁ (u) (hu : u ∉ p.bad n g x) : 3*g x ≤ H u := by
    refine le_trans ?_ (p.log_slot_requested μ m hv x u (p.must_request hn hx hu))
    nlinarith [mul_nonneg (show 0 ≤ Real.sqrt n - 3 by linarith)
      (sub_nonneg.mpr hx.le)]
  have h₂ (u) : 3*g x - (3*g x+2) ≤ H u := by
    have hb := integral_mono (integrable_const (-2)) (p.log_int_slot μ m hv x u)
      (fun t => p.log_lower hv (attach (x,u) t.1) t.2)
    rw [integral_const,probReal_univ,one_smul] at hb
    exact le_trans (by linarith) hb
  have hi := p.log_int μ m hv x
  rw [integral_prod _ hi]
  refine le_trans ?_ (lower_on_success (H := H) hi.integral_prod_left
    (p.bad_meas n g x) h₁ h₂)
  linarith [mul_le_mul_of_nonneg_right ((h x).trans (bad_quarter hn))
    (show 0 ≤ 3*g x+2 by linarith)]

theorem log_bound (hg : Small n g) (hn : 24 ≤ n) (h : p.accurate μ n g)
    (hm : (m:ℝ)+1 = n^2) (hC : 0 ≤ C) (hc : 2*(C+3) ≤ Real.sqrt n)
    (hv : Extra ν C n g V) (x : Space d) :
    g x - logConst/n^2 ≤ ∫ t, Real.log (p.forward n V x t) ∂tapeLaw d μ m ν := by
  rcases le_or_gt (g x) 1 with hx | hx
  · exact p.log_small hg hn h hm hv x hx
  · exact (sub_le_self _ (div_nonneg logConst_pos.le (sq_nonneg _))).trans
      (p.log_large μ m hn h hC hc hv x hx)

end Sensor

def threshold (C : ℝ) := max 24 ((2*(C+3))^2)

/-- Lemma 14, with explicit constants independent of d, n, the prefix and
the laws of the independent tapes. There are m+1=n² whole slots. The last
three integrals are the trigger probabilities under the reference, tilted
and central reverse laws, expressed against their common reference.
The law producing the last density is proved in Sensor.exchange. -/
theorem lemma9 {p : Sensor d Ω} (hC : 0 ≤ C) (hn : threshold C ≤ n)
    (hm : (m:ℝ)+1 = n^2) (hg : Small n g) (h : p.accurate μ n g)
    (hv : Extra ν C n g V) :
    (∀ x, Integrable (fun t => Real.log (p.forward n V x t)) (tapeLaw d μ m ν) ∧
      g x - logConst/n^2 ≤ ∫ t, Real.log (p.forward n V x t) ∂tapeLaw d μ m ν) ∧
    (Integrable (fun z => Real.exp (-g z.1) * p.forward n V z.1 z.2 ^ 2)
      ((gaussian d).prod (tapeLaw d μ m ν)) ∧
      (∫ z, Real.exp (-g z.1) * p.forward n V z.1 z.2 ^ 2
        ∂(gaussian d).prod (tapeLaw d μ m ν)) ≤ 1 + momentConst C/n^2) ∧
    (∫ z, p.flag z ∂law d μ) ≤ lossRate * Real.exp (-n/64) ∧
    (∫ z, p.flag z * Real.exp (g z.1) ∂law d μ) ≤ lossRate * Real.exp (-n/64) ∧
    (∫ t, p.R t * p.flag (t none) ∂batchLaw d μ m) ≤
      Real.exp 2 * lossRate * Real.exp (-n/64) := by
  unfold threshold at hn
  have hn' := (le_max_left _ _).trans hn
  have hc : 2*(C+3) ≤ Real.sqrt n :=
    (Real.le_sqrt (by positivity) hg.pos.le).mpr ((le_max_right _ _).trans hn)
  exact ⟨fun x => ⟨p.log_int μ m hv x, p.log_bound hg hn' h hm hC hc hv x⟩,
    p.fwd_moment hg hn' h hm hC hv, Sensor.trigger hg hn' h,
    (Sensor.trigger_tilted hg hn' h).2,(p.central_trigger m hg hn' h).2⟩

end Step
end GaussianTilts
