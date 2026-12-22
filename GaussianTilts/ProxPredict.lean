module

public import GaussianTilts.ProxLower

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Paper.Prox

open Pilot
open scoped MeasureTheory

variable {d : ℕ} {G : ℝ} {V v u : E d → ℝ}
  {K : Kernel (E d) (E d)} [IsMarkovKernel K]

theorem error_integral {X : Type} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {g : X → ℝ} (hg : MemLp g 2 μ) (t : ℝ) :
    (∫ x, (t-g x)^2 ∂μ) = t^2 - 2*t*(∫ x, g x ∂μ) + ∫ x, g x ^ 2 ∂μ := by
  have hi := hg.integrable (by norm_num)
  have hj : Integrable (fun x => t^2-2*t*g x) μ :=
    (integrable_const _).sub (hi.const_mul _)
  simp_rw [sub_sq]
  rw [integral_add hj hg.integrable_sq,integral_sub (integrable_const _) (hi.const_mul _),
    integral_const,probReal_univ,one_smul,integral_const_mul]

theorem blur_square_le (G : ℝ) (hv : BM v) (hu : BM u) (x : E d) :
    2 * blur G (fun y => v y * u y) x ≤
      blur G (fun y => v y ^ 2) x + blur G (fun y => u y ^ 2) x :=
  cross_le (gaussian d) (hv.comp (shift_m G x)) (hu.comp (shift_m G x))

theorem predict_cross (hG : 0 < G) (h : admissible G V) (hv : BM v) (hu : BM u) :
    2 * (∫ x, v x * blur G u x ∂equilibrium V) ≤
      (∫ x, v x * step G V v x ∂equilibrium V) +
      ∫ x, blur G (fun y => u y ^ 2) x ∂equilibrium V := by
  have := equilibrium_prob h
  have hc := cond_bm hG h.1 hv
  have h₁ := (blur_bm G hc.sq).int (equilibrium V)
  have h₂ := (blur_bm G hu.sq).int (equilibrium V)
  have h₃ := (blur_bm G (hc.mul hu)).int (equilibrium V)
  rw [duality hG h hv hu,cross_eq hG h hv,← integral_add h₁ h₂,← integral_const_mul]
  exact integral_mono (h₃.const_mul 2) (h₁.add h₂) (blur_square_le G hc hu)

/-- Any bounded prediction based on the observation gives an upper
bound on the conditional mean squared error. -/
theorem predictor_bound (hG : 0 < G) (h : admissible G V) (hK : Transition G V K)
    (hv : BM v) (hu : BM u) {B : E d → ℝ} (hi : Integrable B (equilibrium V))
    (he : ∀ x, (∫ z, (v x - u (shift G x z))^2 ∂gaussian d) ≤ B x) :
    form (equilibrium V) K v ≤ ∫ x, B x ∂equilibrium V := by
  have := equilibrium_prob h
  have h₁ := hv.sq.int (equilibrium V)
  have h₂ := (hv.mul (blur_bm G hu)).int (equilibrium V)
  have h₃ := (blur_bm G hu.sq).int (equilibrium V)
  have h₄ : Integrable (fun x => v x^2 - 2*(v x * blur G u x)) (equilibrium V) :=
    h₁.sub (h₂.const_mul _)
  have h₅ : (∫ x, v x^2 - 2*(v x * blur G u x) + blur G (fun y => u y^2) x
      ∂equilibrium V) ≤ ∫ x, B x ∂equilibrium V := by
    refine integral_mono (h₄.add h₃) hi fun x => ?_
    have hh := he x
    rw [error_integral ((hu.comp (shift_m G x)).mem_two _),mul_assoc] at hh
    exact hh
  rw [integral_add h₄ h₃,integral_sub h₁ (h₂.const_mul _),integral_const_mul] at h₅
  rw [form_bm hG h hK hv]
  linarith only [h₅,predict_cross hG h hv hu]

end GaussianTilts.Paper.Prox
