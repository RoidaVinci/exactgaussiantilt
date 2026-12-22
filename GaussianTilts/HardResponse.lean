module

public import GaussianTilts.HardGaussian
public import GaussianTilts.HardProject
public import GaussianTilts.MissJointMass

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set Metric
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Paper.Hard

open Transport

variable {m : ℕ}

def bias := ∫ x in Ioi 0, signal x ∂seedLaw

theorem signal_int : Integrable signal seedLaw :=
  (integrable_const (1/16:ℝ)).mono' signal_cont.continuous.aestronglyMeasurable
    (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact signal_bound x)

theorem signal_zero : (∫ x, signal x ∂seedLaw) = 0 := by
  have hm : MeasurePreserving (fun x : ℝ => -x) seedLaw seedLaw :=
    ⟨measurable_neg,by simp [seedLaw,gaussianReal_map_neg]⟩
  have h := hm.integral_comp (Homeomorph.neg ℝ).measurableEmbedding signal
  have he (x : ℝ) : signal (-x) = -signal x := by rw [signal,signal,tanh_neg,neg_div]
  simp_rw [he] at h
  rw [integral_neg] at h
  linarith

theorem bias_pos : 0 < bias := by
  have ht : ∀ x ∈ Ioi (0:ℝ), 0 < signal x := by
    intro x hx
    rw [signal,tanh_eq_sinh_div_cosh]
    exact div_pos (div_pos (sinh_pos_iff.mpr hx) (cosh_pos _)) (by norm_num)
  have hn : 0 < seedLaw (Ioi 0) := ENNReal.toReal_pos_iff.mp (tail_pos 0) |>.1
  have hh : ∀ᵐ x ∂seedLaw.restrict (Ioi 0), 0 < signal x :=
    (ae_restrict_mem measurableSet_Ioi).mono ht
  unfold bias
  rw [integral_pos_iff_support_of_nonneg_ae (hh.mono (fun _ h => h.le)) signal_int.integrableOn]
  rw [Measure.restrict_apply (measurableSet_support signal_cont.continuous.measurable)]
  exact hn.trans_le (measure_mono fun x hx => ⟨(ht x hx).ne',hx⟩)

theorem reward_avg (t : ℝ) : (∫ x, reward x t ∂seedLaw) = 1 + bump t := by
  have h : Integrable (fun x => 1+signal x) seedLaw := (integrable_const _).add signal_int
  rw [show (fun x => reward x t) = (fun x => 1+signal x+bump t) from rfl,
    integral_add h (integrable_const _),integral_add (integrable_const _) signal_int,signal_zero]
  simp

theorem reward_event (t : ℝ) :
    (∫ x, (Ioi 0).indicator (fun y => reward y t) x ∂seedLaw) = (1 + bump t)/2 + bias := by
  have h : Integrable (fun x => 1+signal x) seedLaw := (integrable_const _).add signal_int
  have he : seedLaw.real (Ioi 0) = 1/2 := Miss.Joint.tail_zero
  rw [integral_indicator measurableSet_Ioi,
    show (fun x => reward x t) = (fun x => 1+signal x+bump t) from rfl,
    integral_add h.integrableOn (integrable_const _), integral_add (integrable_const _)
      signal_int.integrableOn,setIntegral_const,setIntegral_const,he,smul_eq_mul,smul_eq_mul,bias]
  ring

theorem family_join (v u : E m) (s : ℝ) :
    exp (family v (join u s)) = reward s (⟪v,u⟫ - offset) := by
  rw [family_eq,inner_join,rest_join,join_zero,zero_mul,add_zero,exp_log (reward_pos _ _)]

theorem family_event (v u : E m) (s : ℝ) :
    (event m).indicator (fun x => exp (family v x)) (join u s) =
    (Ioi 0).indicator (fun y => reward y (⟪v,u⟫ - offset)) s := by
  by_cases h : 0 < s <;> simp [event,h,family_join]

theorem family_mass (m : ℕ) (v : E m) (hv : hidden v) :
    mass (family v) (event m) = response bias (‖v‖^2) := by
  have hi : Integrable (fun x => exp (family v x)) (gaussian (m+1)) := by
    refine (integrable_const 72).mono' (family_cont v).continuous.rexp.aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (exp_pos _).le,family_eq,exp_log (reward_pos _ _)]
    exact reward_max _ _
  have hb : Integrable (fun u => bump (⟪v,u⟫-offset)) (gaussian m) := by
    unfold bump
    refine (integrable_const 70).mono' (by fun_prop) (Eventually.of_forall fun u => ?_)
    change ‖bump _‖ ≤ _
    rw [Real.norm_of_nonneg (bump_pos _).le]
    exact bump_bound _
  have hz : Z (family v) = normal (‖v‖^2) := by
    unfold Z
    rw [Miss.Joint.integral_join _ hi]
    simp_rw [family_join,reward_avg]
    rw [integral_add (integrable_const _) hb,bump_averaged hv]
    simp
  have hs : (∫ x in event m, exp (family v x) ∂gaussian (m+1)) = normal (‖v‖^2)/2 + bias := by
    rw [← integral_indicator (event_m _), Miss.Joint.integral_join _ (hi.indicator (event_m _))]
    simp_rw [family_event,reward_event]
    have ha : Integrable (fun u => (1+bump (⟪v,u⟫-offset))/2) (gaussian m) :=
      ((integrable_const _).add hb).div_const _
    rw [integral_add ha (integrable_const _), integral_div,integral_add (integrable_const _) hb,
      bump_averaged hv]
    simp
  have hp := normal_pos (show 0 < ‖v‖^2 by linarith [hv.1])
  rw [mass,hz,hs,response]
  field_simp

end GaussianTilts.Paper.Hard
