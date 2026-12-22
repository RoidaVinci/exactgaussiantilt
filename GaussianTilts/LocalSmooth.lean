module

public import GaussianTilts.LocalExchange

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Local

/-! Bounds for a common Gaussian smoothing scale. The smoothed potential below
includes the factor δ, so it represents δG_v in the paper. -/

section LogMoment
variable {β : Type*} [MeasurableSpace β] {ν : Measure β} [IsProbabilityMeasure ν]
  {X p q : β → ℝ} {b : ℝ}

theorem mean_le_log_moment (hX : Integrable X ν)
    (he : Integrable (fun v => Real.exp (X v)) ν) :
    (∫ v, X v ∂ν) ≤ Real.log (∫ v, Real.exp (X v) ∂ν) := by
  let m := ∫ v, X v ∂ν
  have h₁ : 1 ≤ ∫ v, Real.exp (X v) / Real.exp m ∂ν := by
    calc
      (1:ℝ) = ∫ v, X v - m + 1 ∂ν := by
        rw [integral_add (f := fun v => X v - m) (hX.sub (integrable_const m)) (integrable_const 1),
          integral_sub hX (integrable_const _)]
        simp [m]
      _ ≤ _ := by
        refine integral_mono ((hX.sub (integrable_const _)).add (integrable_const _))
          (he.div_const _) (fun v => ?_)
        dsimp only [Pi.add_apply, Pi.sub_apply]
        rw [← Real.exp_sub]
        exact Real.add_one_le_exp _
  rw [Real.le_log_iff_exp_le (integral_exp_pos he)]
  rw [integral_div, le_div_iff₀ (Real.exp_pos _), one_mul] at h₁
  exact h₁

theorem log_moment_upper (hX : Measurable X) (hb : 0 ≤ b) (h : ∀ v, |X v| ≤ b) :
    Real.log (∫ v, Real.exp (X v) ∂ν) ≤ (∫ v, X v ∂ν) + b^2/2 := by
  have he : Integrable (fun v => Real.exp (X v)) ν :=
    Integrable.of_bound hX.exp.aestronglyMeasurable (Real.exp b)
      (Eventually.of_forall fun v => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
        exact (abs_le.mp (h v)).2)
  have hsg := hasSubgaussianMGF_of_mem_Icc (μ := ν) (X := X) (a := -b) (b := b)
    hX.aemeasurable (Eventually.of_forall fun v => abs_le.mp (h v))
  have h₁ := hsg.mgf_le 1
  have hb' : ((‖b - -b‖₊ / 2 : ℝ≥0) : ℝ) = b := by
    simp only [NNReal.coe_div, NNReal.coe_two, coe_nnNorm, Real.norm_eq_abs,
      abs_of_nonneg (show 0 ≤ b - -b by linarith)]
    ring
  simp only [mgf, one_mul, Real.exp_sub, integral_div, NNReal.coe_pow, hb', one_pow, mul_one] at h₁
  rw [div_le_iff₀ (Real.exp_pos _)] at h₁
  rw [Real.log_le_iff_le_exp (integral_exp_pos he), Real.exp_add, mul_comm]
  exact h₁

theorem tilt_log_moment (hp : Integrable (fun v => Real.exp (p v)) ν)
    (hq : Integrable (fun v => Real.exp (q v)) ν)
    (hm : Measurable (fun v => q v - p v)) (hb : 0 ≤ b)
    (h : ∀ v, |q v - p v| ≤ b) :
    let m := ∫ v, q v - p v ∂ν.tilted p
    m ≤ energy ν q - energy ν p ∧ energy ν q - energy ν p ≤ m + b^2/2 := by
  have := isProbabilityMeasure_tilted hp
  have hi := Integrable.of_bound (μ := ν.tilted p) hm.aestronglyMeasurable b
    (Eventually.of_forall fun v => by simpa [Real.norm_eq_abs] using h v)
  have he : Integrable (fun v => Real.exp (q v - p v)) (ν.tilted p) := by
    rw [integrable_tilted_iff hp]
    simpa only [smul_eq_mul, ← Real.exp_add, add_sub_cancel] using hq
  dsimp only
  rw [← log_tilt_partition_diff hp hq]
  exact ⟨mean_le_log_moment hi he, log_moment_upper hm hb h⟩
end LogMoment

variable {d : ℕ} {β : Type*} [MeasurableSpace β] {ν : Measure β}
  [IsProbabilityMeasure ν] {l l₀ : Space d → β → ℝ} {δ ξ σ : ℝ}

/-- The same input, regularity and latent integrability assumptions at every center. -/
structure Regular (ν : Measure β) (l l₀ : Space d → β → ℝ) (δ ξ : ℝ) : Prop where
  δpos : 0 < δ
  δle : δ ≤ 1
  ξnonneg : 0 ≤ ξ
  measurable : Measurable (Function.uncurry l)
  idealMeasurable : Measurable (Function.uncurry l₀)
  lip : ∀ v, IsInput δ (fun u => l₀ u v)
  error : ∀ u v, |l u v - l₀ u v| ≤ ξ
  finite : ∀ u, Integrable (fun v => Real.exp (l u v)) ν

def smooth (l₀ : Space d → β → ℝ) (σ : ℝ) (u : Space d) (v : β) :=
  ∫ z, l₀ (u + σ • z) v ∂gaussian d

theorem norm_mean_le (d : ℕ) : (∫ z, ‖z‖ ∂gaussian d) ≤ Real.sqrt d := by
  have hi := (IsGaussian.memLp_id (gaussian d) 2 (by norm_num)).norm
  simp only [id_eq] at hi
  have hv := variance_nonneg (fun z : Space d => ‖z‖) (gaussian d)
  rw [variance_eq_sub hi] at hv
  simp only [Pi.pow_apply, norm_sq_mean] at hv
  exact (le_abs_self _).trans (Real.abs_le_sqrt (sub_nonneg.mp hv))

namespace Regular

variable (H : Regular ν l l₀ δ ξ)
include H
omit [IsProbabilityMeasure ν] in
theorem l_meas (u : Space d) : Measurable (l u) :=
  H.measurable.comp (measurable_const.prodMk measurable_id)

omit [IsProbabilityMeasure ν] in
theorem smooth_meas (σ : ℝ) :
    Measurable (Function.uncurry (smooth l₀ σ)) := by
  have h : Measurable (fun z : (Space d × β) × Space d => l₀ (z.1.1 + σ • z.2) z.1.2) :=
    H.idealMeasurable.comp (f := fun z : (Space d × β) × Space d =>
      (z.1.1 + σ • z.2, z.1.2)) (by fun_prop)
  exact h.stronglyMeasurable.integral_prod_right'.measurable

omit [IsProbabilityMeasure ν] in
theorem smooth_meas_v (σ : ℝ) (u : Space d) : Measurable (smooth l₀ σ u) :=
  (H.smooth_meas σ).comp (measurable_const.prodMk measurable_id)

omit [IsProbabilityMeasure ν] in
theorem ideal_lip (u u' : Space d) (v : β) :
    |l₀ u v - l₀ u' v| ≤ δ * dist u u' := by
  simpa only [Real.dist_eq, Real.coe_toNNReal _ H.δpos.le] using
    (LipschitzWith.dist_le_mul (H.lip v) u u')

omit [IsProbabilityMeasure ν] in
theorem observed_lip (u u' : Space d) (v : β) :
    |l u v - l u' v| ≤ δ * dist u u' + 2*ξ := by
  have ha := abs_le.mp (H.error u v)
  have hb := abs_le.mp (H.error u' v)
  have hc := abs_le.mp (H.ideal_lip u u' v)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem energy_lip (u u' : Space d) :
    |energy ν (l u) - energy ν (l u')| ≤ δ * dist u u' + 2*ξ :=
  energy_close (H.finite _) (H.finite _) (H.observed_lip u u')

omit [IsProbabilityMeasure ν] in
theorem integrable_smooth (σ : ℝ) (u : Space d) (v : β) :
    Integrable (fun z => l₀ (u + σ • z) v) (gaussian d) := by
  have hm : Measurable (fun z => l₀ (u + σ • z) v) :=
    (H.lip v).measurable.comp (f := fun z : Space d => u + σ • z) (by fun_prop)
  have hI := (IsGaussian.integrable_id (μ := gaussian d)).norm
  refine ((hI.const_mul (δ*|σ|)).add (integrable_const ‖l₀ u v‖)).mono'
    hm.aestronglyMeasurable (Eventually.of_forall fun z => ?_)
  have h := H.ideal_lip (u+σ • z) u v
  rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs] at h
  exact (norm_le_norm_sub_add _ _).trans (add_le_add
    (by simpa only [id_eq, Real.norm_eq_abs (l₀ _ _ - _), mul_assoc] using h) le_rfl)

omit [IsProbabilityMeasure ν] in
theorem smooth_lip (σ : ℝ) (u u' : Space d) (v : β) :
    |smooth l₀ σ u v - smooth l₀ σ u' v| ≤ δ * dist u u' := by
  rw [smooth, smooth, ← integral_sub (H.integrable_smooth _ _ _) (H.integrable_smooth _ _ _),
    ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  have h := integral_mono_of_nonneg (μ := gaussian d)
    (f := fun z => ‖l₀ (u + σ • z) v - l₀ (u' + σ • z) v‖)
    (Eventually.of_forall (fun z => norm_nonneg _)) (integrable_const (δ * dist u u'))
    (Eventually.of_forall fun z => by
      simpa [Real.norm_eq_abs] using H.ideal_lip (u+σ • z) (u'+σ • z) v)
  simpa using h

omit [IsProbabilityMeasure ν] in
theorem smooth_close (hs : 0 ≤ σ) (u : Space d) (v : β) :
    |smooth l₀ σ u v - l₀ u v| ≤ δ*σ*Real.sqrt d := by
  have hi := H.integrable_smooth σ u v
  have hI := (IsGaussian.integrable_id (μ := gaussian d)).norm
  have h := integral_mono_of_nonneg (μ := gaussian d)
    (f := fun z => ‖l₀ (u + σ • z) v - l₀ u v‖)
    (Eventually.of_forall (fun z => norm_nonneg _)) (hI.const_mul (δ*σ))
    (Eventually.of_forall fun z => by
      have h := H.ideal_lip (u+σ • z) u v
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs] at h
      simpa [Real.norm_eq_abs,mul_assoc] using h)
  rw [integral_const_mul] at h
  have ht := (norm_integral_le_integral_norm _).trans h
  rw [integral_sub hi (integrable_const _)] at ht
  simp only [Real.norm_eq_abs, integral_const, probReal_univ, one_smul, id_eq] at ht
  exact ht.trans (mul_le_mul_of_nonneg_left (norm_mean_le d) (mul_nonneg H.δpos.le hs))

omit [IsProbabilityMeasure ν] in
theorem smooth_error (hs : 0 ≤ σ) (u : Space d) (v : β) :
    |smooth l₀ σ u v - l u v| ≤ δ*σ*Real.sqrt d + ξ :=
  (abs_sub_le _ (l₀ u v) _).trans (add_le_add (H.smooth_close hs u v)
    ((abs_sub_comm _ _).trans_le (H.error u v)))

omit [IsProbabilityMeasure ν] in
theorem smooth_finite (hs : 0 ≤ σ) (u : Space d) :
    Integrable (fun v => Real.exp (smooth l₀ σ u v)) ν :=
  exp_integrable_of_close (H.finite _) (H.smooth_meas_v _ _)
    (fun v => (abs_le.mp (H.smooth_error hs u v)).2)

/-- The smoothing error in Appendix D.2 enters only at the global endpoints. -/
theorem energy_smooth_error (hs : 0 ≤ σ) (u : Space d) :
    |energy ν (smooth l₀ σ u) - energy ν (l u)| ≤ δ*σ*Real.sqrt d + ξ :=
  energy_close (H.smooth_finite hs _) (H.finite _) (H.smooth_error hs u)

end Regular
end GaussianTilts.Local
