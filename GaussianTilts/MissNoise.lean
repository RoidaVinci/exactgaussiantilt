module

public import GaussianTilts.MissSmooth

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Set Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Miss

/-- Fubini for probabilities of sections. -/
theorem sections {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) (ν : Measure B) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {S : Set (A × B)} (hS : MeasurableSet S) :
    (μ.prod ν).real S = ∫ x, ν.real (Prod.mk x ⁻¹' S) ∂μ := by
  rw [← integral_indicator_one hS,integral_prod (S.indicator (1 : A × B → ℝ))
    ((integrable_const (1:ℝ)).indicator hS)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have hx : MeasurableSet (Prod.mk x ⁻¹' S) := hS.preimage (by fun_prop)
  change (∫ y, S.indicator (1 : A × B → ℝ) (x,y) ∂ν) = ν.real (Prod.mk x ⁻¹' S)
  rw [← integral_indicator_one hx]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  by_cases h : (x,y) ∈ S <;> simp [h]

def mixed (s : ℝ) (z : ℝ × ℝ) := (z.1+s*z.2)/mag s

theorem mixed_law (s : ℝ) :
    MeasurePreserving (mixed s) (seedLaw.prod seedLaw) seedLaw := by
  have h : MeasurePreserving (ContinuousLinearMap.rotation (E := ℝ) (Real.arctan s))
      (seedLaw.prod seedLaw) (seedLaw.prod seedLaw) :=
    ⟨by fun_prop,IsGaussian.map_rotation_eq_self
      (by simp [seedLaw,integral_id_gaussianReal]) _⟩
  have he : mixed s = Prod.fst ∘ ContinuousLinearMap.rotation (E := ℝ) (Real.arctan s) := by
    ext z
    change (z.1+s*z.2)/mag s =
      Real.cos (Real.arctan s) * z.1 + Real.sin (Real.arctan s) * z.2
    rw [Real.cos_arctan,Real.sin_arctan,mag]
    ring
  rw [he]
  exact measurePreserving_fst.comp h

theorem tail_sq (u : ℝ) : tail u ^ 2 ≤ tail (√2 * u) := by
  have he : mag 1 = √2 := by norm_num [mag]
  unfold tail
  rw [sq,← measureReal_prod_prod,
    ← (mixed_law 1).measureReal_preimage measurableSet_Ioi.nullMeasurableSet]
  refine measureReal_mono ?_
  rintro ⟨x,y⟩ ⟨hx,hy⟩
  change u < x at hx
  change u < y at hy
  change √2*u < (x+1*y)/mag 1
  rw [he,lt_div_iff₀ (by positivity),mul_right_comm,Real.mul_self_sqrt (by norm_num)]
  linarith

theorem tail_noise {s : ℝ} (hs : 0 < s) (u : ℝ) :
    (∫ z, tail ((u-z)/s) ∂seedLaw) = tail (u / mag s) := by
  have hm := mixed_law s
  change _ = seedLaw.real (Ioi (u / mag s))
  rw [← hm.measureReal_preimage measurableSet_Ioi.nullMeasurableSet,
    sections _ _ (hm.measurable measurableSet_Ioi)]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  apply congrArg seedLaw.real
  ext y
  change (u-z)/s < y ↔ u / mag s < (z+s*y)/mag s
  rw [div_lt_iff₀ hs,div_lt_div_iff_of_pos_right (mag_pos s)]
  constructor <;> intro h <;> linarith

variable {s u : ℝ} {d : ℕ} {w : Space d}

theorem noise_mean (hw : ‖w‖ = 1) (hs : 0 < s) (u : ℝ) :
    (∫ x, tail (level w u s x) ∂gaussian d) = tail u := by
  rw [show (∫ x, tail (level w u s x) ∂gaussian d) =
    ∫ z, tail ((mag s*u-z)/s) ∂seedLaw from project_integral hw
      (g := fun z => tail ((mag s*u-z)/s))
      (tail_continuous.measurable.comp (by fun_prop)),tail_noise hs,
    mul_div_cancel_left₀ _ (mag_pos _).ne']

theorem tail_meas (w : Space d) (u s : ℝ) :
    Measurable (fun x => tail (level w u s x)) := by
  have he : Continuous (level w u s) := (level_lip w u s).choose_spec.continuous
  exact tail_continuous.measurable.comp he.measurable

theorem tail_integrable (w : Space d) (u s : ℝ) :
    Integrable (fun x => tail (level w u s x)) (gaussian d) :=
  (integrable_const (1:ℝ)).mono' (tail_meas w u s).aestronglyMeasurable
    (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs,abs_of_pos (tail_pos _)]
      exact tail_le _)

theorem tail_sq_int (w : Space d) (u s : ℝ) :
    Integrable (fun x => tail (level w u s x)^2) (gaussian d) :=
  (tail_integrable w u s).mono' ((tail_meas w u s).pow_const _).aestronglyMeasurable
    (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),sq]
      exact mul_le_of_le_one_left (tail_pos _).le (tail_le _))

def ratio (s : ℝ) := mag s / mag (s / √2)

theorem ratio_one (hs : 0 < s) : 1 < ratio s := by
  rw [ratio,one_lt_div (mag_pos _)]
  apply Real.sqrt_lt_sqrt (by positivity)
  rw [div_pow,Real.sq_sqrt (by norm_num)]
  nlinarith

theorem noise_second (hw : ‖w‖ = 1) (hs : 0 < s) (u : ℝ) :
    (∫ x, tail (level w u s x)^2 ∂gaussian d) ≤ tail (ratio s * u) := by
  have ht : 0 < s / √2 := by positivity
  have he (x : Space d) : level w (ratio s * u) (s / √2) x = √2 * level w u s x := by
    unfold level ratio
    have := mag_pos (s/√2)
    field_simp
  rw [← noise_mean hw ht]
  refine integral_mono (tail_sq_int _ _ _) (tail_integrable _ _ _) fun x => ?_
  rw [he]
  exact tail_sq _

end GaussianTilts.Miss
