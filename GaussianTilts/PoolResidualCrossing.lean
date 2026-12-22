module

public import GaussianTilts.PoolResidualConvex

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Paper.Balanced.Wrapper

namespace Residual

variable {d : ℕ} {f : E d → ℝ} {q φ : ℝ → ℝ}

theorem exists_le {U V : ℝ → ℝ} (hU : Integrable U seedLaw)
    (hV : Integrable V seedLaw)
    (he : (∫ t, U t ∂seedLaw) = ∫ t, V t ∂seedLaw) : ∃ t, U t ≤ V t := by
  by_contra! hl
  have hs : Function.support (fun t => U t - V t) = univ := by
    ext t
    exact iff_of_true (sub_ne_zero.mpr (hl t).ne') (mem_univ t)
  have hp : 0 < ∫ t, U t - V t ∂seedLaw :=
    (integral_pos_iff_support_of_nonneg (fun t => (sub_pos.mpr (hl t)).le) (hU.sub hV)).mpr
      (by rw [hs,measure_univ]; exact zero_lt_one)
  rw [integral_sub hU hV,he,sub_self] at hp
  exact hp.false

theorem crossing {U V : ℝ → ℝ} (hU : Integrable U seedLaw) (hV : Integrable V seedLaw)
    (he : (∫ t, U t ∂seedLaw) = ∫ t, V t ∂seedLaw) (hc : Continuous U) (hc' : Continuous V) :
    ∃ t, U t = V t := by
  obtain ⟨x,hx⟩ := exists_le hU hV he
  obtain ⟨y,hy⟩ := exists_le hV hU he.symm
  obtain ⟨t,ht⟩ := intermediate_value_univ x y (hc.sub hc')
    (show 0 ∈ Icc ((U-V) x) ((U-V) y) from ⟨sub_nonpos.mpr hx,sub_nonneg.mpr hy⟩)
  exact ⟨t,sub_eq_zero.mp ht⟩

theorem contraction (hq : Monotone q) (hl : LipschitzWith 1 q) {s c : ℝ}
    (he : exp (q s) = exp (s+c)) (t : ℝ) :
    exp (q t) ∈ uIcc (exp (q s)) (exp (t+c)) := by
  have h := hl.dist_le_mul s t
  rw [Real.dist_eq,Real.dist_eq,NNReal.coe_one,one_mul] at h
  have hse := Real.exp_injective he
  rcases le_total s t with hst|hst
  · rw [uIcc_of_le (he.trans_le (exp_le_exp.mpr (by linarith)))]
    rw [abs_of_nonpos (sub_nonpos.mpr hst)] at h
    exact ⟨exp_le_exp.mpr (hq hst),exp_le_exp.mpr (by linarith [(abs_le.mp h).1])⟩
  · rw [uIcc_of_ge ((exp_le_exp.mpr (show t+c ≤ s+c by linarith)).trans_eq he.symm)]
    rw [abs_of_nonneg (sub_nonneg.mpr hst)] at h
    exact ⟨exp_le_exp.mpr (by linarith [(abs_le.mp h).2]),exp_le_exp.mpr (hq hst)⟩

theorem scalar_mean (c : ℝ) :
    Integrable (fun t => exp (t+c)) seedLaw ∧
    (∫ t, exp (t+c) ∂seedLaw) = exp (1/2+c) := by
  have hi : Integrable exp seedLaw := by
    simpa [seedLaw] using (integrable_exp_mul_gaussianReal (μ:=0) (v:=1) 1)
  have he : (∫ t, exp t ∂seedLaw) = exp (1/2) := by
    simpa [mgf,seedLaw] using congrFun (mgf_fun_id_gaussianReal (μ:=0) (v:=1)) 1
  simp_rw [exp_add]
  exact ⟨hi.mul_const _,by rw [integral_mul_const,he]⟩

/-- Normalize the linear comparison by an additive shift, which cancels
between the distinguished point and the anchor average. -/
theorem domination (rearrange : Ehrhard) (hl : Lip 1 f) :
    ∃ c : ℝ, Below (gaussian d) (fun x => exp (f x)) seedLaw (fun t => exp (t+c)) := by
  have hf := (lip_iff zero_le_one).mp hl
  have hLip : LipschitzWith 1 f := by simpa [IsInput] using hf
  obtain ⟨q,hq,hL,hmap,_⟩ := rearrange (E d) f 1 hLip
  have hm := hL.continuous.measurable
  have ht : Integrable exp ((gaussian d).map f) :=
    (integrable_map_measure measurable_exp.aestronglyMeasurable hf.measurable.aemeasurable).mpr
      hf.integrable_exp
  rw [← hmap] at ht
  have hu : Integrable (fun x => exp (q x)) seedLaw :=
    (integrable_map_measure measurable_exp.aestronglyMeasurable hm.aemeasurable).mp ht
  let c := log (Z f) - 1/2
  obtain ⟨hv,hv'⟩ := scalar_mean c
  have he : (∫ t, exp (q t) ∂seedLaw) = ∫ t, exp (t+c) ∂seedLaw := by
    rw [← integral_map hm.aemeasurable measurable_exp.aestronglyMeasurable,hmap,
      integral_map hf.measurable.aemeasurable measurable_exp.aestronglyMeasurable,hv',
      show 1/2+c = log (Z f) by unfold c; ring,
      exp_log (show 0 < Z f from integral_exp_pos hf.integrable_exp)]
    rfl
  obtain ⟨t,ht⟩ := crossing hu hv he (continuous_exp.comp hL.continuous)
    (continuous_exp.comp (continuous_id'.add continuous_const))
  have hle := transfer hu hv (fun _ => exp_pos _) (fun _ => exp_pos _) he
    (exp_pos _) (contraction hq hL ht)
  refine ⟨c,fun φ hmφ nφ cφ => ?_⟩
  have hh : Measurable (fun u => ENNReal.ofReal (φ (exp u))) :=
    (hmφ.comp measurable_exp).ennreal_ofReal
  erw [← lintegral_map hh hf.measurable,← hmap,lintegral_map hh hm]
  exact hle φ hmφ nφ cφ

end Residual

end GaussianTilts.Paper.Balanced.Wrapper
