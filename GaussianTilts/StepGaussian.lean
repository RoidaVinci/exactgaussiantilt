module

public import GaussianTilts.Concentration
public import GaussianTilts.LocalSmooth

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts

namespace Step
variable {d : ℕ} {n : ℝ} {g : Space d → ℝ}

/-- Small normalized log-increment. The observed energy has a fixed measurable
perturbation. No smoothness or pointwise bound on g is assumed. -/
structure Small (n : ℝ) (g : Space d → ℝ) : Prop where
  hn : 1 ≤ n
  obs : IsObserved (1/n) (2/n^2) g
  normalized : (∫ x, Real.exp (g x) ∂gaussian d) = 1

namespace Small
variable (h : Small n g)
include h

theorem pos : 0 < n := zero_lt_one.trans_le h.hn
theorem meas : Measurable g := h.obs.1
theorem int : Integrable (fun x => Real.exp (g x)) (gaussian d) := h.obs.integrable_exp

theorem centered (f : Space d → ℝ) (hf : IsInput (Real.sqrt (1/n)) f)
    (he : ∀ x, |g x - f x| ≤ 2/n^2) :
    |∫ x, f x ∂gaussian d| ≤ 2/n^2 + (1/n)/2 := by
  have hn := h.pos
  have hz := Local.energy_close h.int hf.integrable_exp he
  rw [Local.energy, Local.energy, Local.partition, h.normalized, Real.log_one,
    zero_sub, abs_neg] at hz
  have hl := gaussian_cgf_nonneg (Real.sqrt_nonneg _) hf (zero_le_one' ℝ)
  rw [Real.sq_sqrt (by positivity : 0 ≤ 1/n)] at hl
  simp only [cgf,mgf,one_mul,one_pow,mul_one] at hl
  have hu := Local.mean_le_log_moment hf.integrable hf.integrable_exp
  unfold Local.partition at hz
  exact abs_le.mpr ⟨by linarith [(abs_le.mp hz).1], by
    linarith [(abs_le.mp hz).2, show 0 < 1/n by positivity]⟩

theorem int_mul (a : ℝ) : Integrable (fun x => Real.exp (a*g x)) (gaussian d) := by
  obtain ⟨hg,f,hf,he⟩ := h.obs
  refine Local.exp_integrable_of_close (hf.const_mul a).integrable_exp
    (measurable_const.mul hg) (b := |a| * (2/n^2)) (fun x => ?_)
  rw [← mul_sub]
  exact (le_abs_self _).trans ((abs_mul _ _).trans_le
    (mul_le_mul_of_nonneg_left (he x) (abs_nonneg _)))

theorem log_mgf_le (a : ℝ) :
    cgf g (gaussian d) a ≤ 5*|a|/n + a^2/(2*n) := by
  have hn := h.pos
  obtain ⟨hg,f,hf,he⟩ := h.obs
  have hm := h.centered f hf he
  have h₁ := gaussian_cgf_upper (Real.sqrt_nonneg _) hf a
  rw [Real.sq_sqrt (by positivity : 0 ≤ 1/n)] at h₁
  have h₂ : cgf g (gaussian d) a - cgf f (gaussian d) a ≤ |a| * (2/n^2) := by
    refine Local.energy_sub_le (h.int_mul a) (hf.const_mul a).integrable_exp (fun x => ?_)
    rw [← mul_sub]
    exact (le_abs_self _).trans ((abs_mul _ _).trans_le
      (mul_le_mul_of_nonneg_left (he x) (abs_nonneg _)))
  have h₃ := (le_abs_self (a * ∫ x, f x ∂gaussian d)).trans
    ((abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left hm (abs_nonneg _)))
  have h₄ : 2/n^2 ≤ 2/n := by
    exact div_le_div_of_nonneg_left (by norm_num) hn (by nlinarith [h.hn])
  have h₅ := mul_le_mul_of_nonneg_left h₄ (abs_nonneg a)
  have ha : 0 ≤ |a|/n := by positivity
  rw [show a^2/(2*n) = 1/n*a^2/2 by ring]
  have h₆ : |a| * (2 / n ^ 2 + 1/n/2) = |a| * (2/n^2) + |a|/n/2 := by ring
  have h₇ : |a| * (2 / n) = 2 * (|a| / n) := by ring
  have h₈ : 5 * |a| / n = 5 * (|a| / n) := by ring
  linarith only [h₁,h₂,h₃,h₅,h₆,h₇,h₈,ha]

theorem mgf_le (a : ℝ) :
    (∫ x, Real.exp (a*g x) ∂gaussian d) ≤ Real.exp (5*|a|/n + a^2/(2*n)) :=
  (Real.log_le_iff_le_exp (integral_exp_pos (h.int_mul a))).mp (h.log_mgf_le a)

theorem uniform (a : ℝ) :
    (∫ x, Real.exp (a*g x) ∂gaussian d) ≤ Real.exp (5*|a| + a^2/2) := by
  refine (h.mgf_le a).trans (Real.exp_le_exp.mpr (add_le_add ?_ ?_))
  · exact div_le_self (by positivity) h.hn
  · exact div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) (by linarith [h.hn])

theorem int_abs (a : ℝ) :
    Integrable (fun x => Real.exp (a*|g x|)) (gaussian d) := by
  refine ((h.int_mul a).add (h.int_mul (-a))).mono' (measurable_const.mul h.meas.abs).exp.aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Pi.add_apply]
  rcases le_total 0 (g x) with hx|hx
  · rw [abs_of_nonneg hx]
    exact le_add_of_nonneg_right (Real.exp_pos _).le
  · rw [abs_of_nonpos hx, mul_neg, ← neg_mul]
    exact le_add_of_nonneg_left (Real.exp_pos _).le

theorem mgf_abs_le (a : ℝ) :
    (∫ x, Real.exp (a*|g x|) ∂gaussian d) ≤ 2 * Real.exp (5*|a|/n + a^2/(2*n)) := by
  have hle : ∀ x, Real.exp (a*|g x|) ≤ Real.exp (a*g x) + Real.exp (-a*g x) := by
    intro x
    rcases le_total 0 (g x) with hx|hx
    · rw [abs_of_nonneg hx]
      exact le_add_of_nonneg_right (Real.exp_pos _).le
    · rw [abs_of_nonpos hx, mul_neg, ← neg_mul]
      exact le_add_of_nonneg_left (Real.exp_pos _).le
  refine (integral_mono (h.int_abs a) ((h.int_mul a).add (h.int_mul (-a))) hle).trans ?_
  rw [integral_add' (h.int_mul a) (h.int_mul (-a)), two_mul]
  exact add_le_add (h.mgf_le _) (by simpa using h.mgf_le (-a))

theorem abs_uniform {a : ℝ} (ha : 0 ≤ a) :
    (∫ x, Real.exp (a*|g x|) ∂gaussian d) ≤ 2 * Real.exp (5*a + a^2/2) := by
  refine (h.mgf_abs_le a).trans ?_
  rw [abs_of_nonneg ha]
  gcongr
  · exact div_le_self (by positivity) h.hn
  · linarith [h.hn]

theorem tail_weighted {a : ℝ} (ha : 0 ≤ a) (hna : 8*a ≤ n) :
    (∫ x in {x | 1/4 < |g x|}, Real.exp (a*|g x|) ∂gaussian d) ≤
      (2*Real.exp (1+a)) * Real.exp (-n/64) := by
  have hn := h.pos
  let E := {x | 1/4 < |g x|}
  have hE : MeasurableSet E := measurableSet_lt measurable_const h.meas.abs
  have hI := (h.int_abs (n/8)).const_mul (Real.exp ((a-n/8)/4))
  have hu := setIntegral_mono_on ((h.int_abs a).integrableOn (s := E)) hI.integrableOn hE
    (fun x hx => show Real.exp (a*|g x|) ≤ Real.exp ((a-n/8)/4) * Real.exp (n/8*|g x|) by
      rw [← Real.exp_add, Real.exp_le_exp]
      nlinarith [mul_nonneg (show 0 ≤ n/8-a by linarith)
        (sub_nonneg.mpr (show 1/4 ≤ |g x| from le_of_lt hx))])
  refine hu.trans ?_
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left ((setIntegral_le_integral
    (h.int_abs (n/8)) (Eventually.of_forall fun x => (Real.exp_pos _).le)).trans
      (h.mgf_abs_le _)) (Real.exp_pos _).le).trans ?_
  rw [mul_left_comm, mul_assoc, ← Real.exp_add, ← Real.exp_add, abs_of_pos (by positivity : 0 < n/8)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [Real.exp_le_exp]
  have he : 5*(n/8)/n + (n/8)^2/(2*n) = 5/8 + n/128 := by field_simp; ring
  rw [he]
  linarith

end Small
end Step
end GaussianTilts
