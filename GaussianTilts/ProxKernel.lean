module

public import GaussianTilts.ProxModel

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Paper.Prox

open Pilot
open scoped MeasureTheory

variable {d : ℕ} {G : ℝ} {V v : E d → ℝ} {K : Kernel (E d) (E d)}

theorem measured_family {X : Type} [MeasurableSpace X] {ν : X → Measure (E d)}
    (hp : ∀ x, IsProbabilityMeasure (ν x))
    (h : ∀ v, BM v → Measurable (fun x => ∫ u, v u ∂ν x)) : Measurable ν := by
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  have hh := (h _ (bm_indicator hs)).ennreal_ofReal
  simp_rw [integral_indicator_one hs,measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] at hh
  exact hh

def forwardLaw (G : ℝ) (x : E d) : Measure (E d) := (gaussian d).map (shift G x)

def backwardLaw (G : ℝ) (V : E d → ℝ) (y : E d) : Measure (E d) :=
  (tilt (weight G V y)).map (shift G y)

theorem forward_prob (G : ℝ) (x : E d) : IsProbabilityMeasure (forwardLaw G x) :=
  (Measure.isProbabilityMeasure_map_iff (shift_m G x).aemeasurable).mpr inferInstance

theorem backward_prob (hG : 0 < G) (h : Lip G V) (x : E d) :
    IsProbabilityMeasure (backwardLaw G V x) :=
  (Measure.isProbabilityMeasure_map_iff (shift_m G x).aemeasurable).mpr (tilt_prob hG h x)

theorem forward_eq (G : ℝ) (hv : BM v) (x : E d) :
    (∫ u, v u ∂forwardLaw G x) = blur G v x :=
  integral_map (shift_m G x).aemeasurable hv.meas.aestronglyMeasurable

theorem backward_eq (G : ℝ) (V : E d → ℝ) (hv : BM v) (y : E d) :
    (∫ u, v u ∂backwardLaw G V y) = cond G V v y :=
  integral_map (shift_m G y).aemeasurable hv.meas.aestronglyMeasurable

theorem exists_kernel (hG : 0 < G) (h : Lip G V) :
    ∃ K, IsMarkovKernel K ∧ Transition G V K := by
  have hm : Measurable (forwardLaw (d := d) G) := by
    refine measured_family (forward_prob _) fun v hv => ?_
    simp_rw [forward_eq G hv]
    exact (blur_bm G hv).meas
  have hn : Measurable (backwardLaw G V) := by
    refine measured_family (backward_prob hG h) fun v hv => ?_
    simp_rw [backward_eq G V hv]
    exact (cond_bm hG h hv).meas
  let A := Kernel.mk _ hm
  let B := Kernel.mk _ hn
  have : IsMarkovKernel A := ⟨forward_prob G⟩
  have : IsMarkovKernel B := ⟨backward_prob hG h⟩
  refine ⟨B ∘ₖ A,inferInstance, fun v ht x => ?_⟩
  have hv := test_iff.mp ht
  rw [Kernel.integral_comp (hv.int _)]
  change (∫ y, ∫ u, v u ∂backwardLaw G V y ∂forwardLaw G x) = _
  simp_rw [backward_eq G V hv]
  exact forward_eq G (cond_bm hG h hv) x

theorem Transition.eq (hK : Transition G V K) (hv : BM v) (x : E d) :
    (∫ u, v u ∂K x) = step G V v x := hK _ (test_iff.mpr hv) x

theorem Transition.unique {J : Kernel (E d) (E d)} [IsMarkovKernel K] [IsMarkovKernel J]
    (hK : Transition G V K) (hJ : Transition G V J) : K = J :=
  Kernel.ext fun x => measure_ext fun _ hv => (hK.eq hv x).trans (hJ.eq hv x).symm

theorem compose_mean [IsMarkovKernel K] (hK : Transition G V K)
    (ρ : Measure (E d)) [IsProbabilityMeasure ρ] (hv : BM v) :
    (∫ x, v x ∂(K ∘ₘ ρ)) = ∫ x, step G V v x ∂ρ := by
  rw [Measure.comp_eq_comp_const_apply, Kernel.integral_comp (hv.int _)]
  simp_rw [hK.eq hv]
  rfl

instance iter_prob [IsMarkovKernel K] (ρ : Measure (E d)) [IsProbabilityMeasure ρ] (k : ℕ) :
    IsProbabilityMeasure (iterateLaw K k ρ) := by
  induction k with
  | zero => exact (inferInstance : IsProbabilityMeasure ρ)
  | succ n ih =>
    rw [iterateLaw,Function.iterate_succ_apply']
    exact (inferInstance : IsProbabilityMeasure (K ∘ₘ iterateLaw K n ρ))

end GaussianTilts.Paper.Prox
