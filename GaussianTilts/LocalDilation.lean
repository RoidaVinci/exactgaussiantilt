module

public import GaussianTilts.LocalExponential

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Local

/-! Product densities and changes of Gaussian variance. -/

theorem density_map {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) {φ : X → Y} {g : Y → ℝ≥0∞}
    (hφ : Measurable φ) (hg : Measurable g) :
    (μ.withDensity (fun x => g (φ x))).map φ = (μ.map φ).withDensity g := by
  ext1 s hs
  rw [Measure.map_apply hφ hs, withDensity_apply _ (hφ hs), withDensity_apply _ hs,
    setLIntegral_map hs hg hφ]

theorem pi_density {ι E : Type*} [Fintype ι] [MeasurableSpace E]
    {μ ρ : Measure E} [SigmaFinite μ] [SigmaFinite ρ] {f : E → ℝ}
    (hf : ∀ x, 0 ≤ f x) (hi : Integrable f μ)
    (hρ : ρ = μ.withDensity (fun x => ENNReal.ofReal (f x))) :
    Measure.pi (fun _ : ι => ρ) = (Measure.pi (fun _ : ι => μ)).withDensity
      (fun x => ENNReal.ofReal (∏ i, f (x i))) := by
  apply Measure.pi_eq
  intro s hs
  have hm : MeasurableSet (Set.pi Set.univ s) :=
    MeasurableSet.pi Set.countable_univ (fun i _ => hs i)
  let F := fun i => (s i).indicator f
  have hn (i : ι) (x : E) : 0 ≤ F i x := Set.indicator_nonneg (fun _ _ => hf _) x
  have hI (i : ι) : Integrable (F i) μ := hi.indicator (hs i)
  have he : (Set.pi Set.univ s).indicator (fun x => ENNReal.ofReal (∏ i, f (x i))) =
      fun x => ENNReal.ofReal (∏ i, F i (x i)) := by
    ext1 x
    by_cases hx : x ∈ Set.pi Set.univ s
    · rw [Set.indicator_of_mem hx]
      exact congrArg ENNReal.ofReal (Finset.prod_congr rfl (fun i _ =>
        (Set.indicator_of_mem (hx i (Set.mem_univ i)) _).symm))
    · rw [Set.indicator_of_notMem hx]
      rw [Set.mem_pi] at hx
      push Not at hx
      obtain ⟨i,_,h⟩ := hx
      have hz : F i (x i) = 0 := Set.indicator_of_notMem h _
      rw [Finset.prod_eq_zero (Finset.mem_univ i) hz, ENNReal.ofReal_zero]
  rw [withDensity_apply _ hm, ← lintegral_indicator hm, he,
    ← ofReal_integral_eq_lintegral_ofReal (Integrable.fintype_prod (μ := fun _ : ι => μ) hI)
      (Eventually.of_forall fun _ => Finset.prod_nonneg (fun i _ => hn _ _)),
    integral_fintype_prod_eq_prod F,
    ENNReal.ofReal_prod_of_nonneg (fun i _ => integral_nonneg (hn i))]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [hρ, withDensity_apply _ (hs i), ← lintegral_indicator (hs i),
    ofReal_integral_eq_lintegral_ofReal (hI i) (Eventually.of_forall (hn i))]
  refine lintegral_congr_ae (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ s i <;> simp [F, Set.indicator, hx]

variable {s : ℝ} {d : ℕ}

def scalarFactor (s z : ℝ) := Real.sqrt (1-s)*Real.exp (s*z^2/2)
def radialFactor (s : ℝ) (x : Space d) := Real.sqrt (1-s)^d * Real.exp (s*‖x‖^2/2)
def dilated (s : ℝ) (d : ℕ) : Measure (Space d) :=
  (Measure.pi fun _ : Fin d => gaussianReal 0 (varianceParam s)).map (WithLp.toLp 2)

instance dilated_probability (s : ℝ) (d : ℕ) : IsProbabilityMeasure (dilated s d) :=
  (Measure.isProbabilityMeasure_map_iff (PiLp.continuous_toLp _ _).aemeasurable).mpr inferInstance

@[fun_prop] theorem scalarFactor_measurable (s : ℝ) : Measurable (scalarFactor s) := by
  unfold scalarFactor
  fun_prop

@[fun_prop] theorem radialFactor_measurable (s : ℝ) : Measurable (radialFactor (d := d) s) := by
  unfold radialFactor
  fun_prop

theorem scalar_dilation (hs : s < 1) :
    gaussianReal 0 (varianceParam s) =
    seedLaw.withDensity (fun x => ENNReal.ofReal (scalarFactor s x)) := by
  have hp := Real.sqrt_pos.mpr (sub_pos.mpr hs)
  rw [gaussianReal_of_var_ne_zero _ (varianceParam_ne_zero hs),
    seedLaw, gaussianReal_of_var_ne_zero _ one_ne_zero, ← withDensity_mul _
      (measurable_gaussianPDF 0 1) (scalarFactor_measurable s).ennreal_ofReal]
  congr 1
  ext1 x
  rw [Pi.mul_apply, mul_comm, gaussianPDF, gaussianPDF, ← ENNReal.ofReal_mul
    (by unfold scalarFactor; positivity), scalarFactor, mul_assoc, square_density hs,
    mul_inv_cancel_left₀ hp.ne']

theorem radial_product (s : ℝ) (x : Fin d → ℝ) :
    (∏ i, scalarFactor s (x i)) = radialFactor s (WithLp.toLp 2 x) := by
  simp only [scalarFactor, radialFactor, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, ← Real.exp_sum, PiLp.norm_sq_eq_of_L2,
    Real.norm_eq_abs, sq_abs, ← Finset.sum_div, ← Finset.mul_sum]

theorem radial_dilation (hs : s < 1) (d : ℕ) :
    dilated s d = (gaussian d).withDensity (fun x => ENNReal.ofReal (radialFactor s x)) := by
  have hn (x : ℝ) : 0 ≤ scalarFactor s x := by unfold scalarFactor; positivity
  have hi : Integrable (scalarFactor s) seedLaw := (gaussian_square_integrable hs).const_mul _
  rw [dilated, pi_density hn hi (scalar_dilation hs)]
  simp_rw [radial_product]
  rw [density_map _ (PiLp.continuous_toLp _ _).measurable
    (radialFactor_measurable s).ennreal_ofReal, seedLaw, map_pi_eq_stdGaussian]

end GaussianTilts.Local
