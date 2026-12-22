module

public import GaussianTilts.MissRoundMean

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Set Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Miss

open Paper

/-! Chebyshev bounds for the componentwise rounded observation. -/

variable {b d : ℕ} {L : ℝ} {R : Fin d → ℝ → ℝ} {v : Space d}

def offset (R : Fin d → ℝ → ℝ) : Space d := WithLp.toLp 2 (fun i => center (R i))
def reported (R : Fin d → ℝ → ℝ) (x : Space d) := roundCoordinates R x - offset R

theorem reported_ms (hR : ∀ i, Nearest b (R i)) : Measurable (reported R) :=
  (round_measurable hR).sub_const _

theorem unit_sum (hv : ‖v‖ = 1) : ∑ i, (v i)^2 = 1 := by
  have h := EuclideanSpace.norm_sq_eq v
  rw [hv,one_pow] at h
  simpa only [Real.norm_eq_abs,sq_abs] using h.symm

theorem reported_error (hR : ∀ i, Nearest b (R i)) (x : Space d) :
    ‖reported R x - x‖ ≤ √d := by
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [Real.sq_sqrt (by positivity),EuclideanSpace.norm_sq_eq]
  calc
    _ ≤ ∑ _i : Fin d, (1:ℝ) := Finset.sum_le_sum fun i _ => by
      rw [Real.norm_eq_abs]
      change |R i (x i) - center (R i) - x i| ^ 2 ≤ _
      rw [sub_right_comm]
      have h : |R i (x i) - x i - center (R i)| ≤ 1 :=
        (abs_sub _ _).trans (by linarith [round_error hR i (x i),center_bound (hR i)])
      exact (pow_le_pow_left₀ (abs_nonneg _) h 2).trans_eq (one_pow _)
    _ = _ := by simp

theorem reported_norm (hR : ∀ i, Nearest b (R i)) (x : Space d) :
    ‖reported R x‖ ≤ √d + ‖x‖ := by
  calc
    _ = ‖reported R x - x + x‖ := by rw [sub_add_cancel]
    _ ≤ ‖reported R x - x‖ + ‖x‖ := norm_add_le _ _
    _ ≤ _ := add_le_add_left (reported_error hR x) _

def low (R : Fin d → ℝ → ℝ) (v : Space d) (L : ℝ) : Set (Space d) :=
  {z | project v (reported R (L • v + z)) ≤ L/4}

theorem low_ms (hR : ∀ i, Nearest b (R i)) (v : Space d) (L : ℝ) :
    MeasurableSet (low R v L) :=
  measurableSet_le ((project_continuous v).measurable.comp
    ((reported_ms hR).comp (measurable_const_add _))) measurable_const

def signals (R : Fin d → ℝ → ℝ) (v : Space d) (L : ℝ) (i : Fin d) (z : ℝ) :=
  v i * component (R i) (L*v i) z

theorem signals_inner (R : Fin d → ℝ → ℝ) (v : Space d) (L : ℝ) (z : Fin d → ℝ) :
    project v (reported R (L • v + WithLp.toLp 2 z)) =
      (∑ i, signals R v L i (z i)) := by
  simp [project,reported,offset,roundCoordinates,signals,component,PiLp.inner_apply,
    mul_comm]

theorem signals_mem (hR : ∀ i, Nearest b (R i)) (v : Space d) (L : ℝ) (i : Fin d) :
    MemLp (signals R v L i) 2 seedLaw :=
  (component_moment (hR i) _).const_mul _

theorem signals_var (hR : ∀ i, Nearest b (R i)) (hv : ‖v‖ = 1) (L : ℝ) :
    (∑ i, Var[signals R v L i; seedLaw]) ≤ 5/2 := by
  calc
    _ ≤ ∑ i, (v i)^2 * (5/2) := Finset.sum_le_sum fun i _ => by
      unfold signals
      rw [variance_const_mul]
      exact mul_le_mul_of_nonneg_left (component_variance (hR i) _) (sq_nonneg _)
    _ = _ := by rw [← Finset.sum_mul,unit_sum hv,one_mul]

theorem signals_mean (hR : ∀ i, Nearest b (R i)) (hv : ‖v‖ = 1) (hL : 0 < L) :
    L/2 ≤ ∑ i, ∫ z, signals R v L i z ∂seedLaw := by
  calc
    _ = ∑ i, (L/2) * (v i)^2 := by rw [← Finset.mul_sum,unit_sum hv,mul_one]
    _ ≤ _ := Finset.sum_le_sum fun i _ => by
      unfold signals
      rw [integral_const_mul]
      exact component_project (hR i) hL _

theorem low_bound (hR : ∀ i, Nearest b (R i)) (hv : ‖v‖ = 1) (hL : 0 < L) :
    (gaussian d).real (low R v L) ≤ 40 / L^2 := by
  let μ := fun _ : Fin d => seedLaw
  let X := signals R v L
  let F := ∑ i, fun z : Fin d → ℝ => X i (z i)
  have hX (i : Fin d) : MemLp (X i) 2 (μ i) := signals_mem hR v L i
  have he (i : Fin d) : MemLp (fun z : Fin d → ℝ => X i (z i)) 2 (Measure.pi μ) :=
    (hX i).comp_measurePreserving (measurePreserving_eval μ i)
  have hm : MemLp F 2 (Measure.pi μ) := memLp_finsetSum' _ (fun i _ => he i)
  have hv' : Var[F; Measure.pi μ] ≤ 5/2 := by
    unfold F
    rw [variance_sum_pi hX]
    exact signals_var hR hv L
  have hf : L/2 ≤ ∫ z, F z ∂Measure.pi μ := by
    have hw (i : Fin d) : Integrable (fun z : Fin d → ℝ => X i (z i)) (Measure.pi μ) :=
      (he i).integrable one_le_two
    unfold F
    simp only [Finset.sum_apply]
    rw [integral_finsetSum _ (fun i _ => hw i)]
    refine (signals_mean hR hv hL).trans_eq ?_
    exact Finset.sum_congr rfl fun i _ =>
      (integral_comp_eval (μ := μ) (i := i) (hX i).aestronglyMeasurable).symm
  have hh := meas_ge_le_variance_div_sq hm (show 0 < L/4 by positivity)
  have hs := (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _)
    (div_nonneg (variance_nonneg _ _) (sq_nonneg _))).mp hh
  rw [gaussian,← map_pi_eq_stdGaussian,measureReal_def,Measure.map_apply
    (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).measurable (low_ms hR v L)]
  refine (measureReal_mono ?_).trans (hs.trans ?_)
  · intro z hz
    change project v (reported R (L • v + WithLp.toLp 2 z)) ≤ L/4 at hz
    rw [signals_inner] at hz
    have h : F z ≤ L/4 := by simpa only [F,Finset.sum_apply] using hz
    exact le_trans (by linarith : L/4 ≤ -(F z - ∫ y, F y ∂Measure.pi μ)) (neg_le_abs _)
  · exact (div_le_div_of_nonneg_right hv' (sq_nonneg _)).trans_eq (by field_simp; ring)

theorem projection_tail (hv : ‖v‖ = 1) (hL : 0 < L) :
    (gaussian d).real {z | L/4 ≤ |project v z|} ≤ 16 / L^2 := by
  have hm : MeasurableSet {z : ℝ | L/4 ≤ |z|} :=
    measurableSet_le measurable_const measurable_id.abs
  rw [show {z | L/4 ≤ |project v z|} = project v ⁻¹' {z | L/4 ≤ |z|} from rfl,
    project_real hv hm]
  have hi : MemLp id 2 seedLaw := IsGaussian.memLp_two_id
  have hs := meas_ge_le_variance_div_sq hi (show 0 < L/4 by positivity)
  have h := (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _)
    (div_nonneg (variance_nonneg _ _) (sq_nonneg _))).mp hs
  simp only [seedLaw,variance_id_gaussianReal,NNReal.coe_one,integral_id_gaussianReal,
    id_eq,sub_zero] at h
  exact h.trans_eq (by field_simp; ring)

end GaussianTilts.Miss
