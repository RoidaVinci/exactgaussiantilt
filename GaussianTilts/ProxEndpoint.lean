module

public import GaussianTilts.ProxKernel

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Paper.Prox

open Pilot
open scoped MeasureTheory

variable {d : ℕ} {G : ℝ} {V v : E d → ℝ} {K : Kernel (E d) (E d)}

theorem endpoint_m (k : ℕ) : Measurable (endpoint (d := d) k) := by
  cases k with
  | zero => exact measurable_fst
  | succ n => exact ((measurable_pi_apply (Fin.last n)).comp measurable_snd).snd

theorem endpoint_prepend (k : ℕ) (x y : E d) (p : History d k) :
    endpoint (k+1) (prepend x y p) = endpoint k p := by
  cases k with
  | zero => rfl
  | succ n =>
    simp only [endpoint, prepend, ← Fin.succ_last, Fin.cons_succ]

theorem endpoint_mean (G : ℝ) (V v : E d → ℝ) (k : ℕ) :
    pathMean G V k (v ∘ endpoint k) = (step G V)^[k] v := by
  induction k with
  | zero => rfl
  | succ n ih =>
    funext x
    rw [Function.iterate_succ_apply',pathMean,← ih]
    have he (y : E d) : (v ∘ endpoint (n+1)) ∘ prepend x y = v ∘ endpoint n := by
      funext p
      simp only [Function.comp_apply,endpoint_prepend]
    simp_rw [he]
    rfl

theorem law_mean (hG : 0 < G) (h : Lip G V) [IsMarkovKernel K] (hK : Transition G V K)
    (ρ : Measure (E d)) [IsProbabilityMeasure ρ] (k : ℕ) (hv : BM v) :
    (∫ t, v t ∂iterateLaw K k ρ) = ∫ x, (step G V)^[k] v x ∂ρ := by
  induction k generalizing v with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply (step G V)]
    have he : iterateLaw K (n+1) ρ = K ∘ₘ iterateLaw K n ρ :=
      Function.iterate_succ_apply' _ _ _
    rw [he,compose_mean hK _ hv,ih (step_bm hG h hv)]

theorem kernel : KernelClaim := by
  intro d G hG V h
  refine ⟨exists_kernel hG h,fun K hM hK k ρ ν hρ hν hh => ?_⟩
  have hm := endpoint_m (d := d) k
  have : IsProbabilityMeasure (ν.map (endpoint k)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr hν
  refine measure_ext fun v hv => ?_
  rw [integral_map hm.aemeasurable hv.meas.aestronglyMeasurable,law_mean hG h hK _ k hv]
  refine (hh (v ∘ endpoint k) (test_iff.mpr (hv.comp hm))).trans ?_
  rw [endpoint_mean]

end GaussianTilts.Paper.Prox
