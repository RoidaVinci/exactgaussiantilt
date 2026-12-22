module

public import GaussianTilts.TransportBarrier

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section

namespace GaussianTilts.Pilot

/-! A finite-dimensional Gaussian translation identity, obtained by splitting
off one coordinate at a time. No differentiation of the observable is used. -/

open Transport

variable {d : ℕ}

def shiftLog (x z : Space d) := ⟪x,z⟫ - ‖x‖ ^ 2 / 2

@[fun_prop] theorem shiftLog_measurable (x : Space d) : Measurable (shiftLog x) := by
  unfold shiftLog
  fun_prop

theorem shiftLog_join (x z : Space d) (a b : ℝ) :
    shiftLog (join x a) (join z b) = shiftLog x z + (a*b - a^2/2) := by
  have he : ⟪join x a,join z b⟫ = a*b + ⟪x,z⟫ := by
    rw [PiLp.inner_apply, Fin.sum_univ_succ, PiLp.inner_apply]
    simp [mul_comm]
  have hn : ‖join x a‖ ^ 2 = a^2 + ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ, EuclideanSpace.norm_sq_eq]
    simp
  rw [shiftLog, shiftLog, he, hn]
  ring

theorem translate_one (a : ℝ) {v : ℝ → ℝ≥0∞} (hv : Measurable v) :
    (∫⁻ z, v (a+z) ∂seedLaw) =
      ∫⁻ z, density (a*z - a^2/2) * v z ∂seedLaw := by
  let q := fun z : ℝ => a*z - a^2/2
  have hq : Measurable q := by unfold q; fun_prop
  have h : reweight seedLaw q = gaussianReal a 1 := by
    rw [second_as_weight hq, reweight, gaussianReal_of_var_ne_zero _ one_ne_zero]
    congr 1
    funext z
    exact logPdf_shift _ _
  rw [← lintegral_map hv (measurable_const_add a), seedLaw,
    gaussianReal_map_const_add, zero_add, ← h, reweight,
    lintegral_withDensity_eq_lintegral_mul _ (density_measurable.comp hq) hv]
  rfl

theorem translate_lintegral (x : Space d) {v : Space d → ℝ≥0∞} (hv : Measurable v) :
    (∫⁻ z, v (x+z) ∂gaussian d) =
      ∫⁻ z, density (shiftLog x z) * v z ∂gaussian d := by
  induction d with
  | zero =>
    have hx : x = 0 := Subsingleton.elim _ _
    simp [hx, shiftLog, density]
  | succ d ih =>
    obtain ⟨w,a,rfl⟩ : ∃ (w : Space d) (a : ℝ), x = join w a :=
      ⟨rest x,x 0,(join_rest x).symm⟩
    let F : Space d → ℝ → ℝ≥0∞ := fun z b =>
      density (a*b - a^2/2) * v (join z b)
    have hF : Measurable (fun p : Space d × ℝ => F p.1 p.2) :=
      (density_measurable.comp (by fun_prop : Measurable fun p : Space d × ℝ =>
        a*p.2 - a^2/2)).mul (hv.comp join_continuous.measurable)
    have hG : Measurable (fun z => ∫⁻ b, F z b ∂seedLaw) :=
      Measurable.lintegral_prod_right' hF
    rw [lintegral_join (F := fun z => v (join w a + z)) (hv.comp (measurable_const_add _)),
      lintegral_join (F := fun z => density (shiftLog (join w a) z) * v z) ((density_measurable.comp (shiftLog_measurable _)).mul hv)]
    refine Eq.trans ?_ ((ih w hG).trans ?_)
    · refine lintegral_congr fun z => ?_
      have hs (b : ℝ) : join w a + join z b = join (w+z) (a+b) := by
        ext i
        cases i using Fin.cases <;> simp
      simp only [hs]
      exact translate_one a (hv.comp (join_measurable measurable_const measurable_id))
    · refine lintegral_congr fun z => ?_
      simp only [F, shiftLog_join, density_add, mul_assoc]
      rw [lintegral_const_mul' _ _ (show density (shiftLog w z) ≠ ∞ from ENNReal.ofReal_ne_top)]

theorem translate_law (x : Space d) :
    (gaussian d).map (fun z => x + z) =
      (gaussian d).withDensity (density ∘ shiftLog x) := by
  apply Measure.ext_of_lintegral
  intro v hv
  rw [lintegral_map hv (measurable_const_add _),
    lintegral_withDensity_eq_lintegral_mul _ (density_measurable.comp (shiftLog_measurable x)) hv]
  exact translate_lintegral x hv

theorem translate_integral (x : Space d) {v : Space d → ℝ} (hv : Measurable v) :
    (∫ z, v (x+z) ∂gaussian d) =
      ∫ z, Real.exp (shiftLog x z) * v z ∂gaussian d := by
  rw [← integral_map (measurable_const_add x).aemeasurable hv.aestronglyMeasurable,
    translate_law, integral_withDensity_eq_integral_toReal_smul
      (density_measurable.comp (shiftLog_measurable _))
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [Function.comp_apply, density, ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul]

end GaussianTilts.Pilot
