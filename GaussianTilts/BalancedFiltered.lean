module
public import GaussianTilts.BalancedAffine

@[expose] public section

/-! Work charged to fresh records after the single-slot and paired prefilters. -/

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal BigOperators
noncomputable section
namespace GaussianTilts.Paper.Balanced.Wrapper

open Arc

variable {d : ℕ} {f : E d → ℝ}

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 600000

theorem affine_average (hd : 0 < d) (f : E d → ℝ) {z : Pool d} {F : Forward d → ℝ}
    {A B : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (h : ∀ u, F u ≤ A*residual f z + B*output f (z,u)) :
    (∫⁻ u, ENNReal.ofReal (F u) ∂forwardLaw d) ≤
      ENNReal.ofReal A * targetMass f z + ENNReal.ofReal B * scoreMean f z := by
  let := forward_probability hd
  have hs (u) : 0 ≤ output f (z,u) := (by norm_num : (0:ℝ) ≤ 4.65).trans (output_floor _ _)
  have ht : 0 ≤ residual f z := le_max_right _ _
  have hu : (∫⁻ u, ENNReal.ofReal (A*residual f z+B*output f (z,u)) ∂forwardLaw d) =
      ENNReal.ofReal A * targetMass f z + ENNReal.ofReal B * scoreMean f z := by
    simp_rw [ENNReal.ofReal_add (mul_nonneg ha ht) (mul_nonneg hb (hs _)),
      ENNReal.ofReal_mul ha,ENNReal.ofReal_mul hb]
    rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    rfl
  exact le_trans (lintegral_mono fun u => ENNReal.ofReal_mono (h u)) hu.le

theorem high_target_pos {z : Pool d} (h : high f z) : 0 < residual f z :=
  lt_of_lt_of_le (sub_pos.mpr (exp_lt_exp.mpr h)) (le_max_left _ _)

theorem first_density (hd : 0 < d) (hf : Measurable f) (z : Pool d) (hz : high f z) :
    (values hf).L₁ f (forwardLaw d) 1.36 z ≤
      ENNReal.ofReal 4.9 * targetMass f z + ENNReal.ofReal 0.000917 * scoreMean f z :=
  affine_average hd f (F := fun u =>
    output f (z,u) * markFilter 1.36 (residual f z) 0 1 (output f (z,u)))
    (by norm_num) (by norm_num)
    (fun u => affine₁ (high_target_pos hz)
      (lt_of_lt_of_le (by norm_num : (0:ℝ) < 4.65) (output_floor _ _)))

theorem pair_density (hd : 0 < d) (hf : Measurable f) (z : Pool d) (hz : high f z) :
    (values hf).L₂ f (forwardLaw d) 1.36 z ≤
      ENNReal.ofReal 7.6 * targetMass f z + ENNReal.ofReal 0.002489 * scoreMean f z := by
  let := forward_probability hd
  let T := residual f z
  let S := fun u => output f (z,u)
  let Y := fun u => reward 1.36 T (S u) - 4
  let c := T*filterConstant 1.36 2
  have ht : 0 < T := high_target_pos hz
  have hs (u) : 0 < S u := (by norm_num : (0:ℝ) < 4.65).trans_le (output_floor _ _)
  have hc : 0 ≤ c := by unfold c filterConstant; positivity
  have hm : Measurable S := (output_meas hf).comp (measurable_const.prodMk measurable_id)
  have hy : Measurable Y := by unfold Y reward; fun_prop
  have h₂ : Integrable (fun u => (Y u)^2) (forwardLaw d) := by
    have hi : Integrable (fun u => (16*T+0.00524*S u)/T) (forwardLaw d) :=
      ((integrable_const _).add ((output_int hd hf z).const_mul _)).div_const _
    refine hi.mono' (hy.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun u => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),le_div_iff₀' ht]
    exact shifted_square ht (hs u)
  have he (u v) : reward 1.36 T (S u) - reward 1.36 T (S v) = Y u - Y v := by
    unfold Y
    ring
  change (∫⁻ u, ∫⁻ v, ENNReal.ofReal (c / 2 *
    (reward 1.36 T (S u) - reward 1.36 T (S v))^2) ∂forwardLaw d ∂forwardLaw d) ≤ _
  simp_rw [he]
  exact (variance_pair hy h₂ hc).trans
    (affine_average hd f (F := fun u => c*(Y u)^2) (by norm_num) (by norm_num)
      (fun u => affine₂ ht (hs u)))

theorem first_work (rearrange : Ehrhard) (contract : Caffarelli) (ls : Gross)
    (hd : 0 < d) (hl : Lip 1 f) :
    let M := values (lip_one hl).continuous.measurable
    M.additional f (forwardLaw d) (M.L₁ f (forwardLaw d) 1.36) 1 ≤ ENNReal.ofReal 0.0211 := by
  have hf := (lip_one hl).continuous.measurable
  refine (additional_affine hd hf (first_density hd hf)).trans ?_
  refine (add_le_add (mul_le_mul_right (target_work hd rearrange hl) _)
    (mul_le_mul_right (full_mean rearrange contract ls hd hl) _)).trans ?_
  simp (disch := positivity) only [← ENNReal.ofReal_add,← ENNReal.ofReal_mul]
  exact ENNReal.ofReal_mono (by norm_num)

theorem paired_work (rearrange : Ehrhard) (contract : Caffarelli) (ls : Gross)
    (hd : 0 < d) (hl : Lip 1 f) :
    let M := values (lip_one hl).continuous.measurable
    M.additional f (forwardLaw d) (M.L₂ f (forwardLaw d) 1.36) 1 ≤ ENNReal.ofReal 0.0355 := by
  have hf := (lip_one hl).continuous.measurable
  refine (additional_affine hd hf (pair_density hd hf)).trans ?_
  refine (add_le_add (mul_le_mul_right (target_work hd rearrange hl) _)
    (mul_le_mul_right (full_mean rearrange contract ls hd hl) _)).trans ?_
  simp (disch := positivity) only [← ENNReal.ofReal_add,← ENNReal.ofReal_mul]
  exact ENNReal.ofReal_mono (by norm_num)

def fixedBudget : Budget :=
  ⟨50.59,0.0211,0.0355,2.624,12000,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num⟩

theorem within (rearrange : Ehrhard) (contract : Caffarelli) (ls : Gross)
    (hd : 0 < d) (hl : Lip 1 f) {p : Plan} (ha : p.a = 1.36) :
    (values (lip_one hl).continuous.measurable).Within f (forwardLaw d) (reverseLaw d)
      p fixedBudget := by
  refine ⟨mean_mark rearrange contract ls hd hl,?_,?_,full_mean rearrange contract ls hd hl,
    second_mark rearrange contract ls hd hl,full_second rearrange contract ls hd hl⟩
  · rw [ha]; exact first_work rearrange contract ls hd hl
  rw [ha]; exact paired_work rearrange contract ls hd hl

end GaussianTilts.Paper.Balanced.Wrapper
