module

public import GaussianTilts.MissJointBump
public import GaussianTilts.Cutoff

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Set Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Miss.Joint

open Paper

variable {m : ℕ} {L h R a M : ℝ} {v : Space m}

def signalMass (L h R : ℝ) (v : Space m) :=
  ∫ x, bump (capPotential L h R v x) ∂gaussian m

theorem cap_nonneg (hL : 0 ≤ L) (h R : ℝ) (v x : Space m) :
    0 ≤ capPotential L h R v x :=
  mul_nonneg hL (le_min (le_max_right _ _) (le_max_right _ _))

theorem bump_cap_integrable (hL : 0 ≤ L) (hv : ‖v‖ = 1) (h R : ℝ) :
    Integrable (fun x => bump (capPotential L h R v x)) (gaussian m) := by
  have hl := cap_lipschitz (R := R) (h := h) hL hv
  refine hl.integrable_exp.mono' (bump_continuous.comp hl.continuous).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (bump_nonneg _)]
  linarith [Real.exp_pos (capPotential L h R v x),bump_upper (cap_nonneg hL h R v x)]

theorem signal_upper (hL : 0 ≤ L) (hv : ‖v‖ = 1) (h R : ℝ) :
    2 * signalMass L h R v + 1 ≤ capZ L h := by
  have hi := (bump_cap_integrable hL hv h R).const_mul 2
  have hu := projected_hinge_integrable hv L h
  have he := integral_mono (hi.add (integrable_const (1:ℝ))) hu
    (show ∀ x, 2*bump (capPotential L h R v x) + 1 ≤ Real.exp (hinge L h (project v x))
      from fun x => by
        have hp : capPotential L h R v x ≤ hinge L h (project v x) :=
          mul_le_mul_of_nonneg_left (min_le_left _ _) hL
        linarith [Real.exp_le_exp.mpr hp,bump_upper (cap_nonneg hL h R v x)])
  rw [projected_hinge_Z hv, integral_add' hi (integrable_const _),integral_const_mul] at he
  simpa only [signalMass,integral_const,probReal_univ,one_smul] using he

theorem signal_lower (hd : 0 < m) (hL : 0 ≤ L) (hv : ‖v‖ = 1) (ha : 0 < a)
    (hR : Real.sqrt m + a + M ≤ R) (h : ℝ) :
    massLower L h M a ≤ 4 * signalMass L h R v + 1 + tail h * (1/4) := by
  have hi := (bump_cap_integrable hL hv h R).const_mul 4
  have hj := hi.add (integrable_const (1:ℝ))
  have hs : MeasurableSet (project v ⁻¹' Ioi h) :=
    measurableSet_Ioi.preimage (project_continuous v).measurable
  let e := (project v ⁻¹' Ioi h).indicator (fun _ => (1:ℝ)/4)
  have he : Integrable e (gaussian m) := (integrable_const _).indicator hs
  have hl := (cap_lipschitz (R := R) (h := h) hL hv).integrable_exp
  have hu := integral_mono hl (hj.add he)
    (show ∀ x, Real.exp (capPotential L h R v x) ≤ 4*bump (capPotential L h R v x) + 1 + e x
      from fun x => by
        by_cases hx : x ∈ project v ⁻¹' Ioi h
        · rw [show e x = 1/4 from indicator_of_mem hx _]
          linarith [bump_lower (capPotential L h R v x)]
        · have hz : x ∉ cap h R v := fun hc => hx hc.1
          rw [show e x = 0 from indicator_of_notMem hx _,cap_vanishes hz,bump_zero]
          norm_num)
  rw [integral_add' hj he,integral_add' hi (integrable_const _),integral_const_mul] at hu
  have h₁ : (∫ x, e x ∂gaussian m) = tail h * (1/4) := by
    rw [show e = _ from rfl,integral_indicator_const _ hs,project_real hv measurableSet_Ioi,
      smul_eq_mul]
    rfl
  rw [h₁] at hu
  simpa only [signalMass,integral_const,probReal_univ,one_smul] using
    (mass_lower (h := h) hd hL hv ha hR).trans hu

end GaussianTilts.Miss.Joint
