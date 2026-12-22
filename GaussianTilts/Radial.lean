module

public import GaussianTilts.Inputs

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts

variable {d : ℕ} {v : Space d}

def project (v : Space d) (x : Space d) := ⟪v,x⟫

theorem project_continuous (v : Space d) : Continuous (project v) :=
  continuous_const.inner continuous_id

theorem project_lipschitz (v : Space d) : LipschitzWith ‖v‖₊ (project v) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm, dist_eq_norm, project, project, ← inner_sub_right]
  exact norm_inner_le_norm v _

/-- A unit projection of the actual d-dimensional reference is standard normal. -/
theorem project_map (hv : ‖v‖ = 1) : (gaussian d).map (project v) = seedLaw := by
  let ℓ := InnerProductSpace.toDual ℝ (Space d) v
  have hℓ : ‖ℓ‖ = 1 := by simp [ℓ, hv]
  change (stdGaussian (Space d)).map ℓ = _
  rw [IsGaussian.map_eq_gaussianReal, integral_strongDual_stdGaussian,
    variance_dual_stdGaussian, hℓ]
  simp [seedLaw]

theorem project_integral (hv : ‖v‖ = 1) {g : ℝ → ℝ} (hg : Measurable g) :
    (∫ x, g (project v x) ∂gaussian d) = ∫ z, g z ∂seedLaw := by
  rw [← project_map hv]
  exact (integral_map (project_continuous v).aemeasurable hg.aestronglyMeasurable).symm

theorem project_real (hv : ‖v‖ = 1) {s : Set ℝ} (hs : MeasurableSet s) :
    (gaussian d).real (project v ⁻¹' s) = seedLaw.real s := by
  rw [← project_map hv, measureReal_def, measureReal_def,
    Measure.map_apply (project_continuous v).measurable hs]

theorem seed_second : (∫ z, z^2 ∂seedLaw) = 1 := by
  have h := variance_eq_integral (μ := seedLaw) measurable_id.aemeasurable
  simpa [seedLaw, integral_id_gaussianReal, variance_id_gaussianReal] using h.symm

def radialVariance := Var[fun z => z^2; seedLaw]

theorem radialVariance_nonneg : 0 ≤ radialVariance := variance_nonneg _ _

local instance : ENNReal.HolderTriple 4 4 2 where
  inv_add_inv_eq_inv := by
    apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
    rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
    norm_num

theorem norm_sq_memLp (d : ℕ) : MemLp (fun x : Space d => ‖x‖^2) 2 (gaussian d) := by
  have h := (IsGaussian.memLp_id (gaussian d) 4 (by norm_num)).norm
  have h' : MemLp ((fun x : Space d => ‖x‖) * (fun x => ‖x‖)) 2 (gaussian d) :=
    h.mul h
  simpa only [sq, Pi.mul_def] using h'

theorem seed_sq_memLp : MemLp (fun z : ℝ => z^2) 2 seedLaw := by
  have h := IsGaussian.memLp_id seedLaw 4 (by norm_num)
  have h' : MemLp (id * id : ℝ → ℝ) 2 seedLaw := h.mul h
  simpa only [sq, Pi.mul_def, id_eq] using h'

theorem norm_sq_mean (d : ℕ) : (∫ x, ‖x‖^2 ∂gaussian d) = (d : ℝ) := by
  have hm := (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).measurable
  rw [gaussian, ← map_pi_eq_stdGaussian, integral_map hm.aemeasurable
    (Measurable.aestronglyMeasurable (by fun_prop))]
  simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
  rw [integral_finsetSum]
  · have hcoord (i : Fin d) : (∫ x, (x i)^2 ∂Measure.pi (fun _ : Fin d => seedLaw)) = 1 :=
      (integral_comp_eval (i := i) (μ := fun _ : Fin d => seedLaw)
        seed_sq_memLp.aestronglyMeasurable).trans seed_second
    change ∑ i, (∫ x, (x i)^2 ∂Measure.pi (fun _ : Fin d => seedLaw)) = _
    simp [hcoord]
  · intro i _
    exact integrable_comp_eval (μ := fun _ : Fin d => seedLaw) (i := i) (seed_sq_memLp.integrable (by norm_num))

/-- Only finiteness of the one-dimensional fourth moment is needed. -/
theorem norm_sq_variance (d : ℕ) :
    Var[fun x => ‖x‖^2; gaussian d] = d * radialVariance := by
  have hm := (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).measurable
  rw [gaussian, ← map_pi_eq_stdGaussian, variance_map (by fun_prop) hm.aemeasurable]
  have he : (fun x : Space d => ‖x‖^2) ∘ WithLp.toLp 2 =
      ∑ i : Fin d, fun x : Fin d → ℝ => (x i)^2 := by
    ext x
    simp [EuclideanSpace.norm_sq_eq]
  rw [he, variance_sum_pi (X := fun _ : Fin d => fun z : ℝ => z^2) (fun _ => seed_sq_memLp)]
  simp [radialVariance, seedLaw]

theorem radial_tail {a : ℝ} (hd : 0 < d) (ha : 0 < a) :
    (gaussian d).real {x | a ≤ |‖x‖ - Real.sqrt d|} ≤ radialVariance / a^2 := by
  have hs : 0 < Real.sqrt d := by positivity
  have h := meas_ge_le_variance_div_sq (norm_sq_memLp d) (mul_pos ha hs)
  rw [norm_sq_mean, norm_sq_variance, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)] at h
  rw [show (d : ℝ) * radialVariance / (a ^ 2 * d) = radialVariance / a ^ 2 from by
    have : (d:ℝ) ≠ 0 := by positivity
    field_simp] at h
  apply (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _)
    (div_nonneg radialVariance_nonneg (sq_nonneg a))).mp
  refine le_trans (measure_mono ?_) h
  intro x hx
  change a ≤ |‖x‖ - Real.sqrt d| at hx
  change a * Real.sqrt d ≤ |‖x‖^2 - (d:ℝ)|
  calc
    _ ≤ |‖x‖ - Real.sqrt d| * (‖x‖ + Real.sqrt d) :=
      mul_le_mul hx (le_add_of_nonneg_left (norm_nonneg _)) hs.le (abs_nonneg _)
    _ = _ := by
      rw [← abs_of_nonneg (show 0 ≤ ‖x‖ + Real.sqrt d by positivity), ← abs_mul,
        mul_comm, ← sq_sub_sq, Real.sq_sqrt (Nat.cast_nonneg d)]

end GaussianTilts
