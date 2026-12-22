module

public import GaussianTilts.StepDenominator

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts

namespace Step
variable {d : ℕ} {n : ℝ} {g : Space d → ℝ}

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {m : ℕ}

def invConst := Real.exp (5*|(-1:ℝ)| + (-1:ℝ)^2/2)

theorem invConst_pos : 0 < invConst := Real.exp_pos _

theorem Small.inv_int (hg : Small n g) :
    Integrable (fun x => Real.exp (-g x)) (gaussian d) := by simpa using hg.int_mul (-1)

theorem Small.inv_bound (hg : Small n g) :
    (∫ x, Real.exp (-g x) ∂gaussian d) ≤ invConst := by
  simpa [invConst] using hg.uniform (-1)

theorem lift_first {H : Space d → ℝ} (hi : Integrable H (gaussian d))
    (μ : Measure Ω) [IsProbabilityMeasure μ] (m : ℕ) :
    Integrable (fun t => H (t none).1) (batchLaw d μ m) ∧
    (∫ t, H (t none).1 ∂batchLaw d μ m) = ∫ x, H x ∂gaussian d := by
  have h := measurePreserving_fst.comp (first_law d μ m)
  refine ⟨(h.integrable_comp hi.aestronglyMeasurable).mpr hi, ?_⟩
  have hei : AEStronglyMeasurable H ((batchLaw d μ m).map
      (Prod.fst ∘ fun t : Batch d Ω m => t none)) := by
    rw [h.map_eq]
    exact hi.aestronglyMeasurable
  have he := integral_map h.measurable.aemeasurable hei
  rw [h.map_eq] at he
  exact he.symm

namespace Sensor
variable (p : Sensor d Ω)

def avgErr (g : Space d → ℝ) (t : Batch d Ω m) :=
  Real.exp (-g (t none).1) * (p.avg t - 1)^2

theorem avgErr_int (hg : Small n g) (μ : Measure Ω) [IsProbabilityMeasure μ] (m : ℕ) :
    Integrable (p.avgErr g) (batchLaw d μ m) := by
  have hi := (lift_first hg.inv_int μ m).1.mul_const ((Real.exp 1+1)^2)
  have hm : Measurable (p.avgErr (m := m) g) :=
    ((hg.meas.comp (measurable_pi_apply none).fst).neg.exp).mul
      ((p.avg_meas.sub_const _).pow_const _)
  exact hi.mono_nonneg hm.aestronglyMeasurable (Eventually.of_forall fun t =>
    mul_nonneg (Real.exp_pos _).le (sq_nonneg _)) (Eventually.of_forall fun t =>
    mul_le_mul_of_nonneg_left (p.avg_sq_bound t) (Real.exp_pos _).le)

theorem avgErr_bound (hg : Small n g) (hn : 24 ≤ n) (h : p.accurate μ n g)
    (hm : (m:ℝ)+1 = n^2) :
    (∫ t, p.avgErr g t ∂batchLaw d μ m) ≤ invConst * (varianceConst/n^2) := by
  have hl := attach_law d μ m
  have hi := p.avgErr_int hg μ m
  have hj : Integrable (fun a : Slot d Ω × Rest d Ω m => p.avgErr g (attach a.1 a.2))
      ((law d μ).prod (restLaw d μ m)) := (hl.integrable_comp hi.aestronglyMeasurable).mpr hi
  have hk := (hg.inv_int.comp_fst μ).mul_const (varianceConst/n^2)
  have hm' : Measurable (p.avgErr (m := m) g) :=
    ((hg.meas.comp (measurable_pi_apply none).fst).neg.exp).mul
      ((p.avg_meas.sub_const _).pow_const _)
  rw [← Allocation.reindex_integral hl hm',integral_prod _ hj]
  refine (integral_mono hj.integral_prod_left hk (fun z => ?_)).trans ?_
  · unfold avgErr
    simp only [attach_first]
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (avg_variance hg hn h hm z) (Real.exp_pos _).le
  rw [integral_mul_const,integral_fun_fst (fun x => Real.exp (-g x)),probReal_univ,one_smul]
  exact mul_le_mul_of_nonneg_right hg.inv_bound (div_nonneg varianceConst_pos.le (sq_nonneg _))

def discrepancy (g : Space d → ℝ) (t : Batch d Ω m) :=
  Real.exp (-g (t none).1) * (p.R t - Real.exp (g (t none).1))^2

theorem discrepancy_le (g : Space d → ℝ) (t : Batch d Ω m) :
    p.discrepancy g t ≤ (2*(Real.exp 2)^2)*p.avgErr g t + 2*p.err g (t none) := by
  let a := p.A (t none)
  let q := Real.exp (g (t none).1)
  have h₁ : (p.R t - q)^2 ≤ 2*((Real.exp 2)^2 * (p.avg t - 1)^2) + 2*(a-q)^2 := by
    rw [show p.R t - q = p.R t - a + (a-q) by ring]
    exact (sq_split _ _).trans (add_le_add (mul_le_mul_of_nonneg_left
      (p.R_sub_A t) (by norm_num)) le_rfl)
  refine (mul_le_mul_of_nonneg_left h₁ (Real.exp_pos _).le).trans_eq ?_
  unfold avgErr err a q
  ring

end Sensor
end Step
end GaussianTilts
