module

public import GaussianTilts.ProxPredict
public import GaussianTilts.ProxTrace

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Paper.Prox

open Pilot
open scoped MeasureTheory

variable {d : ℕ} {G α : ℝ} {V : E d → ℝ} {μ : Measure (E d)}
  {K : Kernel (E d) (E d)} [IsMarkovKernel K]

theorem centered_m (μ : Measure (E d)) (i : Fin d) : Measurable (centered μ i) :=
  (coordinate i).continuous.measurable.sub_const _

theorem centered_shift (μ : Measure (E d)) (i : Fin d) (G : ℝ) (x z : E d) :
    centered μ i (shift G x z) = centered μ i x + G⁻¹ * coordinate i z := by
  rw [centered,shift,map_add,map_smul,smul_eq_mul,centered]
  ring

def risk (μ : Measure (E d)) (i : Fin d) (G a : ℝ) (x : E d) :=
  ((1-a)*centered μ i x)^2 + (a*G⁻¹)^2

theorem square_noise (i : Fin d) (s t : ℝ) :
    (∫ z, (s-t*coordinate i z)^2 ∂gaussian d) = s^2+t^2 := by
  have hm := IsGaussian.memLp_dual (gaussian d) (coordinate i) 2 (by norm_num)
  rw [error_integral (hm.const_mul t),integral_const_mul,integral_strongDual_stdGaussian]
  simp_rw [mul_pow]
  rw [integral_const_mul,Interpolation.functional_second,coordinate_norm]
  ring

theorem risk_clip (μ : Measure (E d)) (i : Fin d) (G a : ℝ) (n : ℕ) (x : E d) :
    (∫ z, (clip n (centered μ i x) - clip n (a*centered μ i (shift G x z)))^2 ∂gaussian d)
      ≤ risk μ i G a x := by
  have hu := clip_bm ((measurable_const (a := a)).mul ((centered_m μ i).comp (shift_m G x))) n
  have hv := bm_const (X := E d) (clip n (centered μ i x))
  have hm := IsGaussian.memLp_dual (gaussian d) (coordinate i) 2 (by norm_num)
  have hp := ((memLp_const ((1-a)*centered μ i x)).sub (hm.const_mul (a*G⁻¹))).integrable_sq
  rw [risk,← square_noise i]
  refine integral_mono ((hv.sub hu).sq.int _) hp fun z => ?_
  simp only
  rw [show (1-a)*centered μ i x - a*G⁻¹*coordinate i z =
    centered μ i x - a * centered μ i (shift G x z) by rw [centered_shift]; ring]
  exact sq_le_sq.mpr (clip_dist _ _ _)

theorem linear_bound (hG : 0 < G) (h : admissible G V) (hK : Transition G V K)
    (hp : Poincare (equilibrium V) α⁻¹) (i : Fin d) (a : ℝ) :
    form (equilibrium V) K (centered (equilibrium V) i) ≤
      (1-a)^2*Var[coordinate i; equilibrium V] + (a*G⁻¹)^2 := by
  have := equilibrium_prob h
  have hm := centered_m (equilibrium V) i
  have hi := centered_lp hp i
  have hs := (hi.const_mul (1-a)).integrable_sq
  have hr : Integrable (risk (equilibrium V) i G a) (equilibrium V) :=
    hs.add (integrable_const _)
  have he : (∫ x, risk (equilibrium V) i G a x ∂equilibrium V) =
      (1-a)^2*Var[coordinate i; equilibrium V] + (a*G⁻¹)^2 := by
    unfold risk
    rw [integral_add hs (integrable_const _),integral_const,probReal_univ,one_smul]
    simp_rw [mul_pow]
    rw [integral_const_mul, centered_sq]
  rw [← he]
  refine le_of_tendsto' (clip_form (invariant hG h hK) hm hi) fun n => ?_
  exact predictor_bound hG h hK (clip_bm hm n)
    (clip_bm (measurable_const.mul hm) n) hr (risk_clip _ _ _ a n)

end GaussianTilts.Paper.Prox
