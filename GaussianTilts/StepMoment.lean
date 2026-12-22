module

public import GaussianTilts.StepExtra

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

def momentConst (C : ℝ) := kappaConst + 2 * centralConst + 2 * kappaConst * extraConst C

theorem momentConst_pos (h : 0 ≤ C) : 0 < momentConst C := by
  have := extraConst_pos h
  have := centralConst_pos
  have := kappaConst_pos
  unfold momentConst
  positivity

theorem moment_budget (hn : 0 < n) (hC : 0 ≤ C) :
    (1 + kappa n) * (1 + centralConst/n^2 + kappa n * extraConst C) ≤
      1 + momentConst C/n^2 := by
  have h₁ : 1+kappa n ≤ 2 := by linarith [kappa_le n]
  have h₂ : (1+kappa n)*kappa n ≤ 2*(kappaConst/n^2) :=
    mul_le_mul h₁ (kappa_rate hn) (kappa_pos _).le (by norm_num)
  have h₃ := mul_le_mul_of_nonneg_right h₂ (extraConst_pos hC).le
  have h₄ := mul_le_mul_of_nonneg_right h₁
    (div_nonneg centralConst_pos.le (sq_nonneg n))
  unfold momentConst
  calc
    _ = 1 + kappa n + (1+kappa n)*(centralConst/n^2) +
          (1+kappa n)*kappa n*extraConst C := by ring
    _ ≤ _ := (add_le_add (add_le_add (add_le_add (le_refl (1:ℝ))
        (kappa_rate hn)) h₄) h₃).trans_eq (by ring)

abbrev joint (d : ℕ) (μ : Measure Ω) (m : ℕ) (ν : Measure Υ) := (batchLaw d μ m).prod ν

theorem lift_extra (μ : Measure Ω) [IsProbabilityMeasure μ] (m : ℕ)
    (hg : Small n g) (hv : Extra ν C n g V) :
    Integrable (fun z => Real.exp (-g (z.1 none).1) * V (z.1 none).1 z.2^2) (joint d μ m ν) ∧
    (∫ z, Real.exp (-g (z.1 none).1) * V (z.1 none).1 z.2^2 ∂joint d μ m ν) ≤ extraConst C := by
  have hp := (measurePreserving_fst.comp (first_law d μ m)).prod (MeasurePreserving.id ν)
  have hm : Measurable (fun z : Space d × Υ => Real.exp (-g z.1)* V z.1 z.2^2) :=
    (hg.meas.comp measurable_fst).neg.exp.mul (hv.meas.pow_const _)
  have hi := hv.weighted hg
  exact ⟨(hp.integrable_comp hm.aestronglyMeasurable).mpr hi.1,
    (Allocation.reindex_integral hp hm).trans_le hi.2⟩

namespace Sensor
variable (p : Sensor d Ω)

def scoreSq (n : ℝ) (g : Space d → ℝ) (V : Space d → Υ → ℝ) (z : Batch d Ω m × Υ) :=
  Real.exp (-g (z.1 none).1) * (p.score n V z.1 z.2)^2

theorem scoreSq_bound (hg : Small n g) (hn : 24 ≤ n) (h : p.accurate μ n g)
    (hm : (m:ℝ)+1 = n^2) (hC : 0 ≤ C) (hv : Extra ν C n g V) :
    Integrable (p.scoreSq n g V) (joint d μ m ν) ∧
    (∫ z, p.scoreSq n g V z ∂joint d μ m ν) ≤ 1 + momentConst C/n^2 := by
  have hr := p.central_bound hg hn h hm
  have h₁ := hr.1.comp_fst ν
  have he := lift_extra μ m hg hv
  have h₂ := he.1.const_mul (kappa n)
  have h₃ := (h₁.add h₂).const_mul (1+kappa n)
  have hle (z : Batch d Ω m × Υ) : p.scoreSq n g V z ≤ (1+kappa n) *
      (p.weighted g z.1 + kappa n * (Real.exp (-g (z.1 none).1) *
        V (z.1 none).1 z.2 ^ 2)) := by
    refine (mul_le_mul_of_nonneg_left (p.score_sq hv z.1 z.2) (Real.exp_pos _).le).trans_eq ?_
    unfold weighted
    ring
  have hmeas : Measurable (p.scoreSq (m:=m) n g V) :=
    (hg.meas.comp (((measurable_pi_apply none).comp measurable_fst).fst)).neg.exp.mul
      ((p.score_meas hv).pow_const _)
  have hi := h₃.mono_nonneg hmeas.aestronglyMeasurable
    (Eventually.of_forall fun z => mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
    (Eventually.of_forall hle)
  refine ⟨hi,(integral_mono hi h₃ hle).trans ?_⟩
  rw [integral_const_mul,integral_add' h₁ h₂,integral_const_mul,
    integral_fun_fst (p.weighted g),probReal_univ,one_smul]
  exact (mul_le_mul_of_nonneg_left (add_le_add hr.2
    (mul_le_mul_of_nonneg_left he.2 (kappa_pos _).le))
    (add_nonneg zero_le_one (kappa_pos _).le)).trans (moment_budget hg.pos hC)

end Sensor
end Step
end GaussianTilts
