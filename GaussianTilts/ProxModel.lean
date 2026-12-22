module

public import GaussianTilts.Additional
public import GaussianTilts.PilotModel
public import GaussianTilts.PaperMinimax

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Paper.Prox

open Pilot
open scoped MeasureTheory

variable {d : ℕ} {G : ℝ} {V v : E d → ℝ}

theorem test_iff {X : Type} [MeasurableSpace X] {f : X → ℝ} : test f ↔ BM f :=
  ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.meas,h.bound⟩⟩

theorem bm_indicator {X : Type} [MeasurableSpace X] {s : Set X} (hs : MeasurableSet s) :
    BM (s.indicator (1 : X → ℝ)) := by
  refine ⟨measurable_one.indicator hs,1,fun x => ?_⟩
  by_cases h : x ∈ s <;> simp [h]

theorem measure_ext {X : Type} [MeasurableSpace X] {μ ν : Measure X}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ f, BM f → (∫ x, f x ∂μ) = ∫ x, f x ∂ν) : μ = ν := by
  ext s hs
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ s) (measure_ne_top ν s)).mp
  change μ.real s = ν.real s
  rw [← integral_indicator_one hs,← integral_indicator_one hs]
  exact h _ (bm_indicator hs)

theorem equilibrium_prob (h : admissible G V) : IsProbabilityMeasure (equilibrium V) :=
  isProbabilityMeasure_tilted h.2

theorem potential_m (hG : 0 < G) (h : Lip G V) : Measurable V :=
  ((lip_iff hG.le).mp h).measurable

theorem unit (hG : 0 < G) (h : Lip G V) (y : E d) : IsInput 1 (weight G V y) := by
  apply (lip_iff zero_le_one).mp
  intro u z
  simp only [weight, neg_sub_neg, abs_sub_comm (V (shift G y z)), one_mul]
  refine (h _ _).trans ?_
  rw [shift, shift, add_sub_add_left_eq_sub, ← smul_sub, norm_smul,
    Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hG), ← mul_assoc,
    mul_inv_cancel₀ hG.ne', one_mul]

theorem tilt_prob (hG : 0 < G) (h : Lip G V) (y : E d) :
    IsProbabilityMeasure (tilt (weight G V y)) := (unit hG h y).probability

@[fun_prop] theorem shift_m (G : ℝ) (x : E d) : Measurable (shift G x) := by
  unfold shift
  fun_prop

def blur (G : ℝ) (v : E d → ℝ) (x : E d) :=
  ∫ z, v (shift G x z) ∂gaussian d

def cond (G : ℝ) (V v : E d → ℝ) (y : E d) :=
  ∫ u, v (shift G y u) ∂tilt (weight G V y)

def step (G : ℝ) (V v : E d → ℝ) := blur G (cond G V v)

theorem cond_eq (G : ℝ) (V v : E d → ℝ) (y : E d) :
    cond G V v y =
      (∫ u, exp (weight G V y u) * v (shift G y u) ∂gaussian d) / Z (weight G V y) := by
  change (∫ u, v (shift G y u) ∂(gaussian d).tilted (weight G V y)) = _
  rw [integral_tilted, ← integral_div]
  simp_rw [smul_eq_mul, div_mul_eq_mul_div]
  rfl

theorem blur_bm (G : ℝ) (hv : BM v) : BM (blur G v) := by
  have hm := hv.meas
  obtain ⟨C,hC⟩ := hv.bound
  refine ⟨meas_int _ ?_, C, fun x => abs_int_le (hv.comp (shift_m G x)) (fun _ => hC _)⟩
  unfold Function.uncurry shift
  fun_prop

theorem cond_bm (hG : 0 < G) (h : Lip G V) (hv : BM v) : BM (cond G V v) := by
  have hm := hv.meas
  have hV := potential_m hG h
  obtain ⟨C,hC⟩ := hv.bound
  refine ⟨?_, C, fun y => ?_⟩
  · change Measurable (fun y => cond G V v y)
    simp_rw [cond_eq]
    unfold Z
    apply Measurable.div
    all_goals
      apply meas_int
      unfold Function.uncurry weight shift
      fun_prop
  · have := tilt_prob hG h y
    exact abs_int_le (hv.comp (shift_m G y)) (fun _ => hC _)

theorem step_bm (hG : 0 < G) (h : Lip G V) (hv : BM v) : BM (step G V v) :=
  blur_bm G (cond_bm hG h hv)

end GaussianTilts.Paper.Prox
