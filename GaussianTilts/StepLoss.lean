module

public import GaussianTilts.StepPilot

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts

namespace Step
variable {d : ℕ} {n : ℝ} {g : Space d → ℝ}

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

def lossScale := 4 * Real.exp 2
def lossRate := lossScale * (2 * Real.exp 4 + 2 * Real.exp (5*3+(3:ℝ)^2/2))

theorem lossScale_pos : 0 < lossScale := by unfold lossScale; positivity
theorem lossRate_pos : 0 < lossRate := by unfold lossRate lossScale; positivity

theorem pilot_rate (hn : 24 ≤ n) : Real.exp (-(n^2)) ≤ Real.exp (-n/64) :=
  Real.exp_le_exp.mpr (by nlinarith)

theorem tail_poly (hn : 0 < n) (k : ℕ) :
    Real.exp (-n/64) ≤ (64:ℝ)^k * (k.factorial : ℝ)/n^k := by
  have h := Real.pow_div_factorial_le_exp (n/64) (by positivity) k
  rw [div_pow, div_div] at h
  rw [neg_div, Real.exp_neg, inv_eq_one_div]
  apply (div_le_div_iff₀ (Real.exp_pos _) (by positivity : 0 < n^k)).mpr
  rw [one_mul,mul_comm]
  exact (div_le_iff₀ (by positivity)).mp h

namespace Sensor
variable {p : Sensor d Ω}

/-- A single calculation charges both Gaussian tails and all pilot failures,
even when a pilot returns an unbounded estimate on its failure event. -/
theorem loss {D : Slot d Ω → ℝ} {b : ℝ}
    (hg : Small n g) (hn : 24 ≤ n) (h : p.accurate μ n g)
    (hm : Measurable D) (hp : ∀ z, 0 ≤ D z) (hb : 0 ≤ b)
    (hfar : ∀ z, D z ≤ lossScale * Real.exp (3*|g z.1|))
    (hnear : ∀ x u, |g x| ≤ 1/4 → u ∉ p.bad n g x → D (x,u) ≤ b) :
    Integrable D ((gaussian d).prod μ) ∧
      (∫ z, D z ∂(gaussian d).prod μ) ≤ b + lossRate * Real.exp (-n/64) := by
  let E := {x | 1/4 < |g x|}
  let H := fun x => lossScale * Real.exp (3*|g x|)
  let q := Real.exp (-n/64)
  have hE : MeasurableSet E := measurableSet_lt measurable_const hg.meas.abs
  have hI : Integrable H (gaussian d) := (hg.int_abs 3).const_mul _
  have hi : Integrable D ((gaussian d).prod μ) :=
    (hI.comp_fst μ).mono' hm.aestronglyMeasurable (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs,abs_of_nonneg (hp z)]
      exact hfar z)
  refine ⟨hi, ?_⟩
  have hH (x) : 0 ≤ H x := mul_nonneg lossScale_pos.le (Real.exp_pos _).le
  have bound (x : Space d) : (∫ u, D (x,u) ∂μ) ≤ b + E.indicator H x + q * H x := by
    have hix : Integrable (fun u => D (x,u)) μ :=
      Integrable.of_bound (hm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        (H x) (Eventually.of_forall fun u => by
          rw [Real.norm_eq_abs,abs_of_nonneg (hp _)]
          exact hfar (x,u))
    by_cases he : x ∈ E
    · rw [Set.indicator_of_mem he]
      have h' := integral_mono hix (integrable_const (H x)) (fun u => hfar (x,u))
      simp only [integral_const,probReal_univ,one_smul] at h'
      exact h'.trans ((le_add_of_nonneg_left hb).trans
        (le_add_of_nonneg_right (mul_nonneg (Real.exp_pos _).le (hH x))))
    rw [Set.indicator_of_notMem he,add_zero]
    have h' := (integrable_const (μ := μ) (H x)).indicator (p.bad_meas n g x)
    refine (integral_mono hix ((integrable_const b).add h') (fun u => ?_)).trans ?_
    · rw [Pi.add_apply]
      by_cases hu : u ∈ p.bad n g x
      · rw [Set.indicator_of_mem hu]
        exact (hfar (x,u)).trans (le_add_of_nonneg_left hb)
      rw [Set.indicator_of_notMem hu,add_zero]
      exact hnear x u (not_lt.mp he) hu
    rw [integral_add' (integrable_const _) h',integral_const,probReal_univ,one_smul,
      integral_indicator_const _ (p.bad_meas n g x),smul_eq_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right ((h x).trans (pilot_rate hn)) (hH x))
  rw [integral_prod D hi]
  have hie := hI.indicator hE
  refine (integral_mono hi.integral_prod_left
    (((integrable_const b).add hie).add (hI.const_mul q)) bound).trans ?_
  rw [integral_add' ((integrable_const b).add hie) (hI.const_mul q),
    integral_add' (integrable_const _) hie,integral_const,probReal_univ,one_smul,
    integral_indicator hE, integral_const_mul]
  unfold H
  rw [integral_const_mul, integral_const_mul]
  have h₁ := hg.tail_weighted (a := 3) (by norm_num) (by linarith)
  norm_num only [show (1:ℝ)+3=4 by norm_num] at h₁
  have h₂ := hg.abs_uniform (a := 3) (by norm_num)
  refine (add_le_add (add_le_add (le_refl b) (mul_le_mul_of_nonneg_left h₁ lossScale_pos.le))
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₂ lossScale_pos.le)
      (show 0 ≤ q from (Real.exp_pos _).le))).trans_eq ?_
  unfold lossRate q
  ring

end Sensor
end Step
end GaussianTilts
