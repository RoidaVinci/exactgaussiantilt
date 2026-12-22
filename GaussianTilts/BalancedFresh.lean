module
public import GaussianTilts.BalancedMarkCost

@[expose] public section

/-! The ancillary record uses a fresh tape conditional on the pool. Its gate chance is a measurable test under the original and weighted laws. -/

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal BigOperators
noncomputable section
namespace GaussianTilts.Paper.Balanced.Wrapper

open Arc

variable {d : ℕ} {f : E d → ℝ}

open Classical
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 450000

def selectedWeight (f : E d → ℝ) (L : Pool d → ℝ≥0∞) (z : Pool d) :=
  if high f z then L z else 0

def core (f : E d → ℝ) (L J : Pool d → ℝ≥0∞) :=
  ∫⁻ z, selectedWeight f L z * J z ∂poolLaw d

def gateChance (f : E d → ℝ) (i : ℕ) (z : Pool d) :=
  ∫⁻ u, gateTest f i (z,u) ∂forwardLaw d

def scoreMean (f : E d → ℝ) (z : Pool d) :=
  ∫⁻ u, ENNReal.ofReal (output f (z,u)) ∂forwardLaw d

def targetMass (f : E d → ℝ) (z : Pool d) := ENNReal.ofReal (residual f z)

theorem gateChance_meas (hd : 0 < d) (hf : Measurable f) (i : ℕ) :
    Measurable (gateChance f i) := by
  let := forward_probability hd
  exact (gateTest_meas hf i).lintegral_prod_right'

theorem scoreMean_meas (hd : 0 < d) (hf : Measurable f) : Measurable (scoreMean f) := by
  let := forward_probability hd
  exact (output_meas hf).ennreal_ofReal.lintegral_prod_right'

theorem targetMass_meas (hf : Measurable f) : Measurable (targetMass f) :=
  ((((H_meas hf).exp.sub measurable_const).max measurable_const).ennreal_ofReal)

theorem selectedWeight_meas (hf : Measurable f) {L : Pool d → ℝ≥0∞} (hL : Measurable L) :
    Measurable (selectedWeight f L) :=
  Measurable.ite (high_meas hf) hL measurable_const

theorem gateChance_unit (hd : 0 < d) (f : E d → ℝ) (i : ℕ) (z : Pool d) :
    gateChance f i z ≤ 1 := by
  let := forward_probability hd
  have h : gateChance f i z ≤ ∫⁻ _u, (1:ℝ≥0∞) ∂forwardLaw d :=
    lintegral_mono fun u => gateTest_unit f i (z,u)
  simpa using h

theorem chance_mean (hd : 0 < d) (hf : Measurable f) (i : ℕ) :
    (∫⁻ z, gateChance f i z ∂poolLaw d) = ∫⁻ x, gateTest f i x ∂sceneLaw d := by
  let := forward_probability hd
  exact (lintegral_prod _ (gateTest_meas hf i).aemeasurable).symm

theorem gateChance_tested (rearrange : Ehrhard) (hd : 0 < d) (hl : Lip 1 f) (i : ℕ) :
    Tested (fun x : Scene d => gateChance f i x.1) i := by
  let := forward_probability hd
  have hf := (lip_one hl).continuous.measurable
  have hp : MeasurePreserving Prod.fst (sceneLaw d) (poolLaw d) := measurePreserving_fst
  refine ⟨(gateChance_meas hd hf i).comp measurable_fst,fun _ => gateChance_unit hd f i _,?_⟩
  rw [hp.lintegral_comp (gateChance_meas hd hf i),chance_mean hd hf]
  exact (gateTest_tested rearrange hd hl i).cap

theorem score_core (hd : 0 < d) (hf : Measurable f)
    {J : Pool d → ℝ≥0∞} (hJ : Measurable J) :
    core f (scoreMean f) J ≤ account f (fun x => highTest f x * J x.1) := by
  let := forward_probability hd
  have hm : Measurable (fun x => inflator f x * (highTest f x * J x.1)) :=
    (inflator_meas hf).mul ((highTest_meas hf).mul (hJ.comp measurable_fst))
  rw [account,lintegral_prod _ hm.aemeasurable]
  refine lintegral_mono fun z => ?_
  by_cases h : high f z
  · simp only [selectedWeight,h,ite_true,highTest,one_mul,scoreMean]
    have hm' : Measurable (fun u => ENNReal.ofReal (output f (z,u))) :=
      ((output_meas hf).comp (measurable_const.prodMk measurable_id)).ennreal_ofReal
    rw [← lintegral_mul_const _ hm']
    exact lintegral_mono fun u => mul_le_mul_left (output_inflator f (z,u)) _
  simp only [selectedWeight,h,ite_false,zero_mul]
  exact bot_le

theorem score_ordinary (rearrange : Ehrhard) (contract : Caffarelli) (ls : Gross)
    (hd : 0 < d) (hl : Lip 1 f) :
    core f (scoreMean f) (fun _ => 1) ≤ ENNReal.ofReal 0.0455 := by
  have hf := (lip_one hl).continuous.measurable
  have hs := score_core hd hf (J := fun _ => 1) measurable_const
  simp only [mul_one] at hs
  exact hs.trans (high_account hd hf (checks rearrange contract ls hd hl))

theorem score_gate (rearrange : Ehrhard) (contract : Caffarelli) (ls : Gross)
    (hd : 0 < d) (hl : Lip 1 f) (i : ℕ) :
    core f (scoreMean f) (gateChance f i) ≤ ENNReal.ofReal (gatePrice i) := by
  have hf := (lip_one hl).continuous.measurable
  refine (score_core hd hf (gateChance_meas hd hf i)).trans ?_
  refine le_trans ?_ (gate_account rearrange contract ls hd hl
    (gateChance_tested rearrange hd hl i))
  exact account_mono f fun x => (mul_le_mul_left (highTest_le f x) _).trans_eq (one_mul _)

theorem fresh_extra (hd : 0 < d) (hf : Measurable f) {k : ℕ} (hk : k = 1 ∨ k = 2)
    (z : Pool d) :
    (∫⁻ u, (extraFee f (z,u):ℝ≥0∞)^k ∂forwardLaw d) ≤
      ∑' i, ENNReal.ofReal (extraCoefficient k i) * gateChance f i z := by
  let := forward_probability hd
  have hm (i) : Measurable (fun u => bill f k i (z,u)) :=
    (bill_meas hf k i).comp (measurable_const.prodMk measurable_id)
  refine (lintegral_mono (f := fun u => (extraFee f (z,u):ℝ≥0∞)^k)
    (g := fun u => ∑' i, bill f k i (z,u)) (fun u => extra_le_sum f (z,u) hk)).trans_eq ?_
  rw [lintegral_tsum (fun i => (hm i).aemeasurable)]
  exact tsum_congr fun _ => lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

theorem fresh_total (hd : 0 < d) (hf : Measurable f) {k : ℕ} (hk : k = 1 ∨ k = 2)
    (z : Pool d) :
    (∫⁻ u, (fee f (z,u):ℝ≥0∞)^k ∂forwardLaw d) ≤
      splitFactor k * ((48:ℝ≥0∞)^k +
        ∑' i, ENNReal.ofReal (extraCoefficient k i) * gateChance f i z) := by
  let := forward_probability hd
  have hj : splitFactor k ≠ ⊤ := by unfold splitFactor; split <;> simp
  refine le_trans ?_ (mul_le_mul_right (add_le_add le_rfl (fresh_extra hd hf hk z)) _)
  have hc : (48:ℝ≥0∞)^k = ∫⁻ _u, (48:ℝ≥0∞)^k ∂forwardLaw d := by simp
  rw [hc,← lintegral_add_left measurable_const,← lintegral_const_mul' _ _ hj]
  refine lintegral_mono fun u => ?_
  rw [fee_split]
  exact split_cost _ _ hk

end GaussianTilts.Paper.Balanced.Wrapper
