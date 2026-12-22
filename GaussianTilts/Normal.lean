module

public import GaussianTilts.Radial
public import Mathlib.Probability.CDF

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts

/-- Distribution and survival functions of the scalar standard normal. -/
def Phi (h : ℝ) := seedLaw.real (Set.Iic h)
def tail (h : ℝ) := seedLaw.real (Set.Ioi h)

theorem tail_eq (h : ℝ) : tail h = 1 - Phi h := by
  rw [tail, Phi, ← Set.compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic]

theorem tail_pos (h : ℝ) : 0 < tail h := by
  refine ENNReal.toReal_pos ?_ (measure_ne_top _ _)
  intro hz
  have hzero := gaussianReal_absolutelyContinuous' 0 (v := 1) one_ne_zero hz
  simp at hzero

theorem shifted_tail (m h : ℝ) : (gaussianReal m 1).real (Set.Ioi h) = Phi (m - h) := by
  have : NullSingletonClass seedLaw := nullSingletonClass_gaussianReal one_ne_zero
  have he : seedLaw.map (fun x => m - x) = gaussianReal m 1 := by
    rw [gaussianReal_map_const_sub, sub_zero]
  rw [← he, Phi, ← measureReal_congr (μ := seedLaw) Iio_ae_eq_Iic, measureReal_def,
    Measure.map_apply (show Measurable (fun x : ℝ => m - x) by fun_prop) measurableSet_Ioi,
    measureReal_def]
  congr 2
  ext x
  simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_Iio]
  constructor <;> intro <;> linarith

theorem Phi_pos (h : ℝ) : 0 < Phi h := by
  simpa [shifted_tail, tail, seedLaw] using tail_pos (-h)

theorem Phi_tendsto : Tendsto Phi atTop (𝓝 1) := by
  rw [show Phi = cdf seedLaw from (funext (cdf_eq_real seedLaw)).symm]
  exact tendsto_cdf_atTop _

theorem tail_continuous : Continuous tail := by
  have : NullSingletonClass seedLaw := nullSingletonClass_gaussianReal one_ne_zero
  let F : ℝ → ℝ → ℝ := fun h => (Set.Ioi h).indicator 1
  have he : tail = fun h => ∫ x, F h x ∂seedLaw := by
    funext h
    exact (integral_indicator_one measurableSet_Ioi).symm
  rw [he, continuous_iff_continuousAt]
  intro h
  refine continuousAt_of_dominated (bound := fun _ => (1:ℝ)) (F := F)
    (Eventually.of_forall fun s => (measurable_const.indicator
      (measurableSet_Ioi (a := s))).aestronglyMeasurable) ?_ (integrable_const _) ?_
  · exact Eventually.of_forall fun s => Eventually.of_forall fun x => by
      by_cases hx : s < x <;> simp [F,hx]
  · filter_upwards [seedLaw.ae_ne h] with x hx
    rcases lt_or_gt_of_ne hx with hlt|hgt
    · refine (continuousAt_const (y := (0:ℝ))).congr ?_
      filter_upwards [lt_mem_nhds hlt] with y hy
      simp [F, not_lt.mpr (le_of_lt hy)]
    · refine (continuousAt_const (y := (1:ℝ))).congr ?_
      filter_upwards [gt_mem_nhds hgt] with y hy
      simp [F, hy]

def capMass (L h : ℝ) := Real.exp (L^2 / 2 - L*h) * Phi (L-h)
def capZ (L h : ℝ) := Phi h + capMass L h
def capFraction (L h : ℝ) := capMass L h / capZ L h
def hinge (L h z : ℝ) := L * max (z-h) 0

theorem capMass_pos (L h : ℝ) : 0 < capMass L h :=
  mul_pos (Real.exp_pos _) (Phi_pos _)

theorem capZ_pos (L h : ℝ) : 0 < capZ L h :=
  add_pos (Phi_pos _) (capMass_pos _ _)

theorem hinge_continuous (L h : ℝ) : Continuous (hinge L h) := by
  unfold hinge
  fun_prop

theorem hinge_integrable (L h : ℝ) : Integrable (fun z => Real.exp (hinge L h z)) seedLaw := by
  have hI := (integrable_exp_mul_gaussianReal (μ := 0) (v := 1) L).const_mul (Real.exp (-L*h))
  refine ((integrable_const 1).add hI).mono'
    (hinge_continuous _ _).rexp.aestronglyMeasurable (Eventually.of_forall fun z => ?_)
  simp only [Pi.add_apply, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), hinge]
  rcases le_total (z - h) 0 with hz|hz
  · rw [max_eq_right hz, mul_zero, Real.exp_zero]
    exact le_add_of_nonneg_right (by positivity)
  · rw [max_eq_left hz, ← Real.exp_add, show -L*h + L*z = L*(z-h) by ring]
    linarith

theorem gaussian_real_density (m : ℝ) (s : Set ℝ) :
    (gaussianReal m 1).real s = ∫ z in s, gaussianPDFReal m 1 z := by
  rw [measureReal_def, gaussianReal_apply_eq_integral m one_ne_zero, ENNReal.toReal_ofReal]
  exact integral_nonneg fun _ => gaussianPDFReal_nonneg _ _ _

theorem normal_shift_identity (L h z : ℝ) :
    gaussianPDFReal 0 1 z * Real.exp (L * (z-h)) =
    Real.exp (L^2/2 - L*h) * gaussianPDFReal L 1 z := by
  simp only [gaussianPDFReal, NNReal.coe_one, sub_zero]
  rw [mul_assoc, ← Real.exp_add, mul_left_comm (Real.exp _), ← Real.exp_add]
  congr 2
  ring

/-- Exact unnormalized mass inside the half-space, by Gaussian translation. -/
theorem halfspace_mass (L h : ℝ) :
    (∫ z in Set.Ioi h, Real.exp (L * (z-h)) ∂seedLaw) = capMass L h := by
  rw [← integral_indicator measurableSet_Ioi, integral_gaussianReal_eq_integral_smul
    (by norm_num : (1:ℝ≥0) ≠ 0), capMass, ← shifted_tail, gaussian_real_density,
    ← integral_const_mul, ← integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  refine Eventually.of_forall fun z => ?_
  by_cases hz : z ∈ Set.Ioi h
  · simp only [Set.indicator_of_mem hz, smul_eq_mul, normal_shift_identity]
  · simp [hz]

theorem hinge_Z (L h : ℝ) :
    (∫ z, Real.exp (hinge L h z) ∂seedLaw) = capZ L h := by
  rw [← integral_add_compl measurableSet_Iic (hinge_integrable L h), Set.compl_Iic, capZ]
  congr 1
  · calc
      _ = ∫ _z in Set.Iic h, (1:ℝ) ∂seedLaw := by
        apply setIntegral_congr_fun measurableSet_Iic
        intro z hz
        simp [hinge, max_eq_right (sub_nonpos.mpr (Set.mem_Iic.mp hz))]
      _ = _ := by simp [Phi]
  · rw [← halfspace_mass]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro z hz
    simp [hinge, max_eq_left (sub_nonneg.mpr (Set.mem_Ioi.mp hz).le)]

end GaussianTilts
