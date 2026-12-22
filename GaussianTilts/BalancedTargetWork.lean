module
public import GaussianTilts.BalancedTarget

@[expose] public section

/-! The first moment of fresh-record work, integrated against the residual. This permits one affine majorant for each of the two screened densities. -/

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal BigOperators
noncomputable section
namespace GaussianTilts.Paper.Balanced.Wrapper

open Arc

variable {d : ℕ} {f : E d → ℝ}

set_option synthInstance.maxSize 4096

theorem target_reserve {V : ℕ → ℝ≥0∞}
    (h : ∀ i, V i ≤ ENNReal.ofReal (targetPrice i)) :
    (∑' i, ENNReal.ofReal (extraCoefficient 1 i) * V i) ≤
      ENNReal.ofReal 0.0000082 := by
  refine (tsum_le_tsum (g := fun i => ENNReal.ofReal (180*4^i * targetPrice i))
    (fun i => ?_)).trans ?_
  · dsimp only
    rw [extraCoefficient,ite_eq_left rfl,ENNReal.ofReal_mul (by positivity : 0 ≤ (180:ℝ)*4^i)]
    exact mul_le_mul_right (h i) _
  rw [enn_split]
  have hh : (∑' i, ENNReal.ofReal (180*4^(i+1) * targetPrice (i+1))) ≤
      ENNReal.ofReal 0.00000001 := by
    refine geom_enn (A := 0.0000000072) (r := 4*0.00000001)
      (by norm_num) (by norm_num) (by norm_num) (fun i => ENNReal.ofReal_mono ?_) (by norm_num)
    rw [targetPrice,pow_succ,mul_pow]
    exact le_of_eq (by ring)
  refine (add_le_add le_rfl hh).trans ?_
  rw [targetPrice,← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_mono (by norm_num)

theorem target_work (hd : 0 < d) (rearrange : Ehrhard) (hl : Lip 1 f) :
    (values (lip_one hl).continuous.measurable).additional f (forwardLaw d)
      (targetMass f) 1 ≤ ENNReal.ofReal 0.003801 := by
  have hf := (lip_one hl).continuous.measurable
  refine (additional_le hd hf (targetMass_meas hf) (Or.inl rfl)).trans ?_
  rw [splitFactor,ite_eq_left rfl,one_mul,pow_one]
  refine (add_le_add (mul_le_mul_right (target_ordinary rearrange hl) _)
    (target_reserve (target_gate hd rearrange hl))).trans ?_
  rw [← ENNReal.ofReal_ofNat (n := 48),← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  exact ENNReal.ofReal_mono (by norm_num)

theorem additional_affine (hd : 0 < d) (hf : Measurable f)
    {L : Pool d → ℝ≥0∞} {A B : ℝ}
    (h : ∀ z, high f z → L z ≤
      ENNReal.ofReal A * targetMass f z + ENNReal.ofReal B * scoreMean f z) :
    (values hf).additional f (forwardLaw d) L 1 ≤
      ENNReal.ofReal A * (values hf).additional f (forwardLaw d) (targetMass f) 1 +
      ENNReal.ofReal B * (values hf).additional f (forwardLaw d) (scoreMean f) 1 := by
  let := forward_probability hd
  let W := fun z => ∫⁻ u, (fee f (z,u):ℝ≥0∞)^1 ∂forwardLaw d
  have hw : Measurable W := (measurable_bill (fee_meas hf) 1).lintegral_prod_right'
  let T := fun z => if high f z then targetMass f z * W z else 0
  have hm : Measurable (fun z => ENNReal.ofReal A * T z) :=
    measurable_const.mul (Measurable.ite (high_meas hf) ((targetMass_meas hf).mul hw)
      measurable_const)
  change (∫⁻ z, if high f z then L z * W z else 0 ∂poolLaw d) ≤
    ENNReal.ofReal A * (∫⁻ z, T z ∂poolLaw d) +
    ENNReal.ofReal B * (∫⁻ z, if high f z then scoreMean f z * W z else 0 ∂poolLaw d)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,← lintegral_const_mul' _ _
    ENNReal.ofReal_ne_top,← lintegral_add_left hm]
  refine lintegral_mono (fun z => ?_)
  by_cases hz : high f z
  · simp only [T,hz,ite_true,← mul_assoc,← add_mul]
    exact mul_le_mul_left (h z hz) _
  rw [ite_eq_right hz]
  exact bot_le

end GaussianTilts.Paper.Balanced.Wrapper
