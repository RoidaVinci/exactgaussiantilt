module

public import GaussianTilts.ProxExchange
public import GaussianTilts.PilotGradient

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Paper.Prox

open Pilot
open scoped MeasureTheory

variable {d : ℕ} {G : ℝ} {V v u : E d → ℝ} {K : Kernel (E d) (E d)}

theorem blur_const (G c : ℝ) :
    blur G (fun _ : E d => c) = fun _ => c := by
  funext x
  simp [blur]

theorem step_const (hG : 0 < G) (h : Lip G V) (c : ℝ) :
    step G V (fun _ => c) = fun _ => c := by
  have h₁ : cond G V (fun _ => c) = fun _ => c := by
    funext y
    have := tilt_prob hG h y
    simp [cond]
  rw [step,h₁,blur_const]

theorem stationary (hG : 0 < G) (h : admissible G V) (hv : BM v) :
    (∫ x, step G V v x ∂equilibrium V) = ∫ x, v x ∂equilibrium V := by
  have he := duality hG h hv (bm_const 1)
  simp only [blur_const,mul_one] at he
  exact he.symm

theorem symmetric (hG : 0 < G) (h : admissible G V) (hv : BM v) (hu : BM u) :
    (∫ x, v x * step G V u x ∂equilibrium V) =
      ∫ x, u x * step G V v x ∂equilibrium V := by
  unfold step
  rw [duality hG h hv (cond_bm hG h.1 hu),duality hG h hu (cond_bm hG h.1 hv)]
  simp_rw [mul_comm (cond G V v _) (cond G V u _)]

theorem cross_eq (hG : 0 < G) (h : admissible G V) (hv : BM v) :
    (∫ x, v x * step G V v x ∂equilibrium V) =
      ∫ x, blur G (fun y => cond G V v y ^ 2) x ∂equilibrium V := by
  simp only [pow_two]
  exact duality hG h hv (cond_bm hG h.1 hv)

theorem cross_pos (hG : 0 < G) (h : admissible G V) (hv : BM v) :
    0 ≤ ∫ x, v x * step G V v x ∂equilibrium V := by
  rw [cross_eq hG h hv]
  exact integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _

variable [IsMarkovKernel K]

theorem invariant (hG : 0 < G) (h : admissible G V) (hK : Transition G V K) :
    K ∘ₘ equilibrium V = equilibrium V := by
  have := equilibrium_prob h
  exact measure_ext fun _ hv => (compose_mean hK _ hv).trans (stationary hG h hv)

theorem joint_eq {μ : Measure (E d)} [IsProbabilityMeasure μ]
    (hK : Transition G V K) (hu : BM u) (hv : BM v) :
    (∫ p, u p.1 * v p.2 ∂(μ ⊗ₘ K)) = ∫ x, u x * step G V v x ∂μ := by
  have hh := (hu.comp (measurable_fst (β := E d))).mul (hv.comp measurable_snd)
  rw [Measure.integral_compProd (hh.int _)]
  simp_rw [integral_const_mul,hK.eq hv]

theorem joint_rect {μ : Measure (E d)} [IsProbabilityMeasure μ]
    (hK : Transition G V K) {s t : Set (E d)} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    (μ ⊗ₘ K).real (s ×ˢ t) =
      ∫ x, s.indicator 1 x * step G V (t.indicator 1) x ∂μ := by
  rw [← joint_eq hK (bm_indicator hs) (bm_indicator ht),← integral_indicator_one (hs.prod ht)]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  by_cases hx : p.1 ∈ s <;> by_cases hy : p.2 ∈ t <;> simp [hx,hy]

theorem reversible (hG : 0 < G) (h : admissible G V) (hK : Transition G V K) :
    (equilibrium V ⊗ₘ K).map Prod.swap = equilibrium V ⊗ₘ K := by
  have := equilibrium_prob h
  refine Measure.ext_prod fun {s t} hs ht => ?_
  rw [Measure.map_apply measurable_swap (hs.prod ht), show Prod.swap ⁻¹' (s ×ˢ t) = t ×ˢ s by
    ext p; exact and_comm]
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  exact (joint_rect hK ht hs).trans ((symmetric hG h (bm_indicator ht)
    (bm_indicator hs)).trans (joint_rect hK hs ht).symm)

end GaussianTilts.Paper.Prox
