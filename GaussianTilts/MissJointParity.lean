module

public import GaussianTilts.MissJointLaplace

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Set Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Miss.Joint

open Paper

variable {k m : ℕ} {c : ℝ} {a : Fin k → ℝ}

theorem reciprocal_lower (hk : 1 ≤ k) (ha : ∀ i, 1 / (32*k:ℝ) ≤ a i)
    (hc : 0 < c) (hu : c ≤ 2) :
    (1/195:ℝ)^k / 2 ≤ alt (fun S => 1 / (c+∑ i ∈ S, a i)) := by
  have ha' : ∀ i, 0 ≤ a i := fun i => le_trans (by positivity) (ha i)
  obtain ⟨hi,he⟩ := factor_int hc ha'
  rw [← he]
  have hs : Ioi ((k:ℝ)/2) ⊆ Ioi (0:ℝ) := Ioi_subset_Ioi (by positivity)
  have hn : 0 ≤ᵐ[volume.restrict (Ioi 0)] factor c a := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    exact factor_nonneg _ ha' (le_of_lt ht)
  refine le_trans ?_ (setIntegral_mono_set hi hn (Eventually.of_forall fun _ => @hs _))
  have hi' : IntegrableOn (fun t => Real.exp (-2*t) * (1/65:ℝ)^k) (Ioi ((k:ℝ)/2)) volume :=
    (integrableOn_exp_mul_Ioi (by norm_num : (-2:ℝ) < 0) _).mul_const _
  refine le_trans ?_ (setIntegral_mono_on hi' (hi.mono_set hs) measurableSet_Ioi
    (fun _ h => factor_lower hk ha hu (le_of_lt h)))
  rw [integral_mul_const,integral_exp_mul_Ioi (by norm_num : (-2:ℝ)<0),
    neg_div_neg_eq,show (-2:ℝ)*(k/2) = k * (-1) by ring,Real.exp_natCast_mul]
  have h' : 1/3 ≤ Real.exp (-1) := by
    rw [Real.exp_neg,← one_div]
    exact one_div_le_one_div_of_le (Real.exp_pos 1) exp_one_le_three
  rw [show (1/195:ℝ) = 1/3 * (1/65) by norm_num,mul_pow,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) h' _) (by positivity))
    (by positivity)

theorem alt_target (hk : 1 ≤ k) {L h R : ℝ} (hL : 4 ≤ L) {g : Family k m}
    (hg : ∀ i, ‖unitDir (g i)‖ = 1)
    (ha : ∀ i, 1 / (32*k:ℝ) ≤ signalMass L h R (unitDir (g i))) :
    (1 / (2:ℝ)^13)^k ≤ alt (fun S => mass (hard L h R S g) (positive (k*m))) := by
  simp_rw [hard_target hL hg]
  rw [alt_affine hk]
  have he : (1/32:ℝ)^k ≤ 1/32 := by
    simpa using pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/32) (by norm_num) hk
  calc
    _ ≤ ((1/32:ℝ)*(1/195))^k := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    _ ≤ 1/32 * (1/195:ℝ)^k := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right he (by positivity)
    _ = (1/16) * ((1/195:ℝ)^k/2) := by ring
    _ ≤ _ := mul_le_mul (by linarith [prior_ge])
      (reciprocal_lower hk ha (by linarith [prior_ge]) (by linarith [prior_le]))
      (by positivity) (by linarith [prior_ge])

end GaussianTilts.Miss.Joint
