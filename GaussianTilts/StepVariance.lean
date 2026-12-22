module

public import GaussianTilts.StepExchange

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts

namespace Step
variable {d : ℕ} {n : ℝ} {g : Space d → ℝ}

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {m : ℕ}

def meanConst := Real.exp 1 + 1 + biasConst
def varianceConst := 2 * (Real.exp 1)^2 + 2 * meanConst^2

theorem meanConst_pos : 0 < meanConst := by
  have := biasConst_pos
  unfold meanConst
  positivity

theorem varianceConst_pos : 0 < varianceConst := by unfold varianceConst; positivity

namespace Sensor
variable (p : Sensor d Ω)

def rest (t : Rest d Ω m) := ∑ i, p.A (t i)

theorem rest_meas : Measurable (p.rest (m := m)) :=
  Finset.measurable_fun_sum _ (fun i _ => p.A_meas.comp (measurable_pi_apply i))

theorem avg_attach (z : Slot d Ω) (t : Rest d Ω m) :
    p.avg (attach z t) = (p.A z + p.rest t) / (m+1:ℝ) := by
  rw [avg,denom,Fintype.sum_option]
  rfl

theorem rest_int (μ : Measure Ω) [IsProbabilityMeasure μ] (m : ℕ) :
    Integrable p.rest (restLaw d μ m) := by
  apply integrable_finsetSum
  intro i _
  exact ((measurePreserving_eval (fun _ => law d μ) i).integrable_comp
    p.A_meas.aestronglyMeasurable).mpr (p.A_integrable _)

theorem rest_mean (μ : Measure Ω) [IsProbabilityMeasure μ] (m : ℕ) :
    (∫ t, p.rest t ∂restLaw d μ m) = (m:ℝ) * ∫ z, p.A z ∂law d μ := by
  have hi (i : Fin m) (_ : i ∈ Finset.univ) :
      Integrable (fun t => p.A (t i)) (restLaw d μ m) :=
    ((measurePreserving_eval (fun _ => law d μ) i).integrable_comp
      p.A_meas.aestronglyMeasurable).mpr (p.A_integrable _)
  have h (i : Fin m) :
      (∫ t, p.A (t i) ∂restLaw d μ m) = ∫ z, p.A z ∂law d μ :=
    Allocation.reindex_integral (measurePreserving_eval (fun _ => law d μ) i) p.A_meas
  unfold rest
  rw [integral_finsetSum _ hi]
  simp [h]

theorem rest_mem (μ : Measure Ω) [IsProbabilityMeasure μ] (m : ℕ) :
    MemLp p.rest 2 (restLaw d μ m) := by
  apply MemLp.of_bound p.rest_meas.aestronglyMeasurable ((m:ℝ)*Real.exp 1)
  refine Eventually.of_forall fun t => ?_
  rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ p.rest t from Finset.sum_nonneg
    (fun i _ => (p.A_pos (t i)).le))]
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => p.A_upper (t i))
  simpa [rest] using h

theorem rest_variance (μ : Measure Ω) [IsProbabilityMeasure μ] (m : ℕ) :
    (∫ t, (p.rest t - ∫ a, p.rest a ∂restLaw d μ m)^2 ∂restLaw d μ m) ≤
      (m:ℝ)*(Real.exp 1)^2 := by
  have hA : MemLp p.A 2 (law d μ) := MemLp.of_bound p.A_meas.aestronglyMeasurable
    (Real.exp 1) (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs,abs_of_pos (p.A_pos _)]
      exact p.A_upper _)
  have hv := variance_sum_pi (μ := fun _ : Fin m => law d μ)
    (X := fun _ => p.A) (fun _ => hA)
  have hS : p.rest (m := m) = ∑ i, fun t : Rest d Ω m => p.A (t i) := by
    funext t
    simp [rest]
  have hV : variance p.A (law d μ) ≤ (Real.exp 1)^2 := by
    refine (variance_le_expectation_sq p.A_meas.aestronglyMeasurable).trans ?_
    have hb := integral_mono hA.integrable_sq (integrable_const ((Real.exp 1)^2))
      (fun z => pow_le_pow_left₀ (p.A_pos z).le (p.A_upper z) 2)
    simpa only [Pi.pow_apply,integral_const,probReal_univ, one_smul] using hb
  rw [← variance_eq_integral p.rest_meas.aemeasurable,hS,hv]
  simpa using mul_le_mul_of_nonneg_left hV (Nat.cast_nonneg m)

variable {p}

theorem mean_centered (hg : Small n g) (hn : 24 ≤ n) (h : p.accurate μ n g)
    (hm : (m:ℝ)+1 = n^2) (z : Slot d Ω) :
    |p.A z + (∫ t, p.rest t ∂restLaw d μ m) - n^2| ≤ meanConst := by
  have hm' : (m:ℝ) ≤ n^2 := by linarith
  have h₁ : |(m:ℝ) * ((∫ a, p.A a ∂law d μ) - 1)| ≤ biasConst := by
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    refine (mul_le_mul_of_nonneg_left (bias hg hn h) (Nat.cast_nonneg m)).trans ?_
    rw [← mul_div_assoc]
    exact (div_le_iff₀ (by have := hg.pos; positivity : 0 < n^2)).mpr
      (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hm' biasConst_pos.le)
  rw [p.rest_mean]
  unfold meanConst
  exact abs_le.mpr ⟨by linarith [(abs_le.mp h₁).1,p.A_pos z,Real.exp_pos 1],
    by linarith [(abs_le.mp h₁).2,p.A_upper z]⟩

theorem avg_bias (hg : Small n g) (hn : 24 ≤ n) (h : p.accurate μ n g)
    (hm : (m:ℝ)+1 = n^2) (z : Slot d Ω) :
    (∫ t, (p.avg (attach z t) - 1) ∂restLaw d μ m) ≤ meanConst/n^2 := by
  have hi : Integrable (fun t => p.A z + p.rest t) (restLaw d μ m) := (integrable_const (p.A z)).add (p.rest_int μ m)
  simp_rw [p.avg_attach,hm]
  rw [integral_sub (hi.div_const _) (integrable_const _),integral_div,
    integral_add (integrable_const _) (p.rest_int μ m),integral_const,integral_const,
    probReal_univ,one_smul,one_smul]
  have hp : 0 < n^2 := by have := hg.pos; positivity
  rw [div_sub_one hp.ne']
  exact div_le_div_of_nonneg_right (le_trans (le_abs_self _)
    (mean_centered hg hn h hm z)) hp.le

end Sensor
end Step
end GaussianTilts
