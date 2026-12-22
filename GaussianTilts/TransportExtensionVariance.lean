module

public import GaussianTilts.TransportExtensionFatou

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section

namespace GaussianTilts.Transport

/-! Extension of the variance inequality from compactly supported C¹
tests to arbitrary C¹ functions of finite energy, for any probability
measure on Euclidean space. -/

variable {d : ℕ} {g : Space d → ℝ} {x : Space d} {μ : Measure (Space d)} {n : ℕ}
variable {D A b L ξ : ℝ} {f : Space d → ℝ}

def CompactPoincare (μ : Measure (Space d)) (D : ℝ) : Prop :=
  0 ≤ D ∧ ∀ g : Space d → ℝ, ContDiff ℝ 1 g → HasCompactSupport g →
    Var[g; μ] ≤ D * ∫ x, energy g x ∂μ

def FinitePoincare (μ : Measure (Space d)) (D : ℝ) : Prop :=
  0 ≤ D ∧ ∀ g : Space d → ℝ, ContDiff ℝ 1 g → Integrable (energy g) μ →
    MemLp g 2 μ ∧ Var[g; μ] ≤ D * ∫ x, energy g x ∂μ

theorem FinitePoincare.smooth [IsFiniteMeasure μ] (h : FinitePoincare μ D) :
    PoincareBound μ D := by
  refine ⟨h.1,fun g hg hb => ?_⟩
  have hg' : ContDiff ℝ 1 g := hg.of_le (by simp)
  exact (h.2 g hg' (energy_integrable hg' hb μ)).2

theorem FinitePoincare.compact [IsFiniteMeasure μ] (h : FinitePoincare μ D) :
    CompactPoincare μ D :=
  ⟨h.1,fun g hg hc => (h.2 g hg (energy_integrable hg (Cutoff.compact_test hg hc) μ)).2⟩

namespace Cutoff

theorem pair_tendsto (hg : ContDiff ℝ 1 g) (p : Space d × Space d) :
    Tendsto (fun n => pairSq (trim n g) p) atTop (𝓝 (pairSq g p)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [pointwise hg p.1,pointwise hg p.2] with n hn hn'
  rw [pairSq,pairSq,pairDiff,pairDiff,hn,hn']

theorem pair_fatou [IsProbabilityMeasure μ] (h : CompactPoincare μ D)
    (hg : ContDiff ℝ 1 g) (hi : Integrable (energy g) μ) :
    Integrable (pairSq g) (μ.prod μ) ∧
      (∫ p, pairSq g p ∂μ.prod μ) ≤ 2*D * ∫ x, energy g x ∂μ := by
  have hD := h.1
  have hE : 0 ≤ ∫ x, energy g x ∂μ := integral_nonneg (energy_nonneg g)
  have hb (n : ℕ) := (bounded hg n).memLp (smooth hg n) μ
  refine fatou (pair_sq_meas hg.continuous.measurable) (pair_sq_pos g)
    (fun n => pair_sq_meas (smooth hg n).continuous.measurable)
    (fun n => pair_sq_pos (trim n g)) (fun n => pair_sq_integrable (hb n))
    (pair_tendsto hg) (fun n => ?_) ((energy_tendsto hg hi).const_mul (2*D)) (by positivity)
  rw [pair_integral (hb n),mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.2 _ (smooth hg n) (support n g)) (by norm_num)

end Cutoff

theorem CompactPoincare.extend [IsProbabilityMeasure μ] (h : CompactPoincare μ D) :
    FinitePoincare μ D := by
  refine ⟨h.1,fun g hg hi => ?_⟩
  obtain ⟨h₁,h₂⟩ := Cutoff.pair_fatou h hg hi
  have H := Cutoff.memLp_of_pair hg.continuous.measurable h₁
  rw [Cutoff.pair_integral H,mul_assoc] at h₂
  exact ⟨H,le_of_mul_le_mul_left h₂ (by norm_num)⟩

theorem compact_iff_finite [IsProbabilityMeasure μ] :
    CompactPoincare μ D ↔ FinitePoincare μ D :=
  ⟨CompactPoincare.extend,FinitePoincare.compact⟩

theorem mixture_finite_poincare (hL : 1 ≤ L) (hξ : ξ ≤ 1) (hf : IsObserved (L^2) ξ f)
    (hA : 0 ≤ A) (hb : b ≤ A) :
    FinitePoincare (mixture f b) (gapConstant A * gapScale L) := by
  have := mixture_probability hf.probability b
  exact CompactPoincare.extend
    ⟨(mul_pos (gapConstant_positive _) (gapScale_positive hL)).le,
      fun g hg hc => mixture_poincare hL hξ hf hA hb hg (Cutoff.compact_test hg hc)⟩

theorem mixture_variance (hL : 1 ≤ L) (hξ : ξ ≤ 1) (hf : IsObserved (L^2) ξ f)
    (hA : 0 ≤ A) (hb : b ≤ A) (hg : ContDiff ℝ 1 g)
    (hi : Integrable (fun x => ‖fderiv ℝ g x‖^2) (mixture f b)) :
    MemLp g 2 (mixture f b) ∧ Var[g; mixture f b] ≤
      gapConstant A * (Real.exp (L^2/8)/L) * ∫ x, ‖fderiv ℝ g x‖^2 ∂mixture f b :=
  (mixture_finite_poincare hL hξ hf hA hb).2 g hg hi

end GaussianTilts.Transport
