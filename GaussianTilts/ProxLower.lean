module

public import GaussianTilts.ProxExtend
public import GaussianTilts.ProxGradient

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Paper.Prox

open Pilot
open scoped MeasureTheory

variable {d : ℕ} {G α : ℝ} {V v : E d → ℝ}

theorem upper_cov {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {u w : X → ℝ} {a : ℝ} (hu : MemLp u 2 μ) (hw : MemLp w 2 μ) (ha : 0 ≤ a)
    (hc : a * Var[w; μ] ≤ cov[u,w; μ]) :
    a^2 * Var[w; μ] ≤ a * cov[u,w; μ] ∧ a * cov[u,w; μ] ≤ Var[u; μ] := by
  have h₁ : a^2 * Var[w; μ] ≤ a * cov[u,w; μ] := by
    rw [sq,mul_assoc]
    exact mul_le_mul_of_nonneg_left hc ha
  have h₂ := variance_nonneg (u - fun x => a * w x) μ
  rw [variance_sub hu (hw.const_mul a),variance_const_mul,covariance_const_mul_right] at h₂
  exact ⟨h₁, by linarith⟩

theorem step_cov (hG : 0 < G) (h : admissible G V) (hv : BM v) :
    cov[v,step G V v; equilibrium V] =
      (∫ x, v x * step G V v x ∂equilibrium V) - (∫ x, v x ∂equilibrium V)^2 := by
  have := equilibrium_prob h
  rw [covariance_eq_sub (hv.mem_two _) ((step_bm hG h.1 hv).mem_two _),
    stationary hG h hv,sq]
  rfl

theorem contraction (hG : 0 < G) (h : admissible G V) (ha : 0 < α)
    (hp : Poincare (equilibrium V) α⁻¹) (hv : BM v) :
    (1 + α/G^2)^2 * Var[step G V v; equilibrium V] ≤ Var[v; equilibrium V] ∧
      (1 + α/G^2) * cov[v,step G V v; equilibrium V] ≤ Var[v; equilibrium V] := by
  have := equilibrium_prob h
  have he := variance_step hG h ha hp hv
  rw [← step_cov hG h hv] at he
  obtain ⟨h₁,h₂⟩ := upper_cov (hv.mem_two _) ((step_bm hG h.1 hv).mem_two _)
    (by positivity) he
  exact ⟨h₁.trans h₂,h₂⟩

theorem convert_gap {a b x y : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : (1+a/b) * y ≤ x) : a/(b+a)*x ≤ x-y := by
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  have he := mul_le_mul_of_nonneg_left h hb.le
  field_simp at he
  linarith

theorem lower (hG : 0 < G) (h : admissible G V) (ha : 0 < α)
    (hp : Poincare (equilibrium V) α⁻¹) {K : Kernel (E d) (E d)} [IsMarkovKernel K]
    (hK : Transition G V K) : hasGap (equilibrium V) K (α/(G^2+α)) := by
  have := equilibrium_prob h
  refine extend_gap (invariant hG h hK) fun v hv => ?_
  refine (convert_gap ha (pow_pos hG 2) (contraction hG h ha hp hv).2).trans_eq ?_
  rw [hv.variance,step_cov hG h hv, form_bm hG h hK hv]
  ring

end GaussianTilts.Paper.Prox
