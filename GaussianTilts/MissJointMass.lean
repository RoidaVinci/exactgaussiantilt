module

public import GaussianTilts.MissJointOracle
public import GaussianTilts.MissJointSignal
public import GaussianTilts.MissNormal
public import GaussianTilts.PaperMinimax

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Set Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Miss.Joint

open Paper

open Transport
variable {k m : ℕ} {g : Family k m} {L : ℝ}

def prior := ∫ y, bump (base y) ∂seedLaw

theorem prior_integrable : Integrable (fun y => bump (base y)) seedLaw := by
  refine (integrable_const (μ := seedLaw) (1:ℝ)).mono'
    (bump_continuous.comp base_continuous).aestronglyMeasurable (Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (bump_nonneg _)]
  have h₁ : 0 ≤ base y := le_min (le_max_right _ _) zero_le_one
  have h₂ : base y ≤ 1 := min_le_right _ _
  linarith [bump_upper h₁, Real.exp_le_exp.mpr h₂,exp_one_le_three]

theorem prior_le : prior ≤ 1 := by
  have hu (y : ℝ) : bump (base y) ≤ 1 := by
    have h₁ : 0 ≤ base y := le_min (le_max_right _ _) zero_le_one
    have h₂ : base y ≤ 1 := min_le_right _ _
    linarith [bump_upper h₁, Real.exp_le_exp.mpr h₂,exp_one_le_three]
  simpa [prior] using integral_mono prior_integrable (integrable_const 1) hu

theorem tail_zero : tail 0 = 1/2 := seed_positive

theorem prior_ge : 1/8 ≤ prior := by
  have hp := Phi_lip.dist_le_mul (1/4) 0
  rw [Real.dist_eq,Real.dist_eq,sub_zero,NNReal.coe_one,one_mul,abs_of_pos (by norm_num : (0:ℝ)<1/4)] at hp
  have ht : 1/4 ≤ tail (1/4) := by
    linarith [(abs_le.mp hp).2,tail_zero,tail_eq 0,tail_eq (1/4)]
  let e := (Ioi ((1:ℝ)/4)).indicator (fun _ => (1:ℝ)/2)
  have he : Integrable e seedLaw := (integrable_const _).indicator measurableSet_Ioi
  have h : ∀ y, e y ≤ bump (base y) := by
    intro y
    by_cases hy : y ∈ Ioi ((1:ℝ)/4)
    · have h' : 1/4 < y := hy
      rw [show e y = 1/2 from indicator_of_mem hy _,base,min_eq_right
        (le_trans (by linarith) (le_max_left _ _))]
      exact bump_one
    · rw [show e y = 0 from indicator_of_notMem hy _]
      exact bump_nonneg _
  have hl := integral_mono he prior_integrable h
  have hi : (∫ y, e y ∂seedLaw) = tail (1/4)*(1/2) := by
    unfold e
    rw [integral_indicator_const _ measurableSet_Ioi,smul_eq_mul]
    rfl
  rw [hi] at hl
  exact le_trans (by linarith) hl

def positive (d : ℕ) := {x : Space (d+1) | 0 < x 0}
theorem positive_measurable (d : ℕ) : MeasurableSet (positive d) :=
  (measurableSet_lt measurable_const (PiLp.continuous_apply 2 (fun _ => ℝ) 0).measurable)

def subtotal (L h R : ℝ) (S : Finset (Fin k)) (g : Family k m)
    (x : Space (k*m)) :=
  ∑ i ∈ S, bump (capPotential L h R (unitDir (g i)) (block i x))

theorem subtotal_int (hL : 0 ≤ L) (hg : ∀ i, ‖unitDir (g i)‖ = 1) (h R : ℝ)
    (S : Finset (Fin k)) :
    (∫ x, subtotal L h R S g x ∂gaussian (k*m)) =
      ∑ i ∈ S, signalMass L h R (unitDir (g i)) ∧
      Integrable (subtotal L h R S g) (gaussian (k*m)) := by
  have hi (i : Fin k) (_ : i ∈ S) :
      Integrable (fun x : Space (k*m) =>
        bump (capPotential L h R (unitDir (g i)) (block i x))) (gaussian (k*m)) := by
    have hu := bump_cap_integrable hL (hg i) h R
    exact ((block_preserving i).integrable_comp hu.aestronglyMeasurable).mpr hu
  refine ⟨?_,integrable_finsetSum _ hi⟩
  unfold subtotal
  rw [integral_finsetSum _ hi]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hp := block_preserving (m := m) i
  have hu := bump_cap_integrable hL (hg i) h R
  unfold signalMass
  rw [← hp.map_eq,integral_map hp.measurable.aemeasurable (by
    rw [hp.map_eq]; exact hu.aestronglyMeasurable)]

theorem prior_int (b : ℝ) :
    (∫ y, 1 + (bump (base y) + b) ∂seedLaw) = 1 + (prior + b) := by
  have hi : Integrable (fun y => bump (base y)+b) seedLaw :=
    prior_integrable.add (integrable_const _)
  rw [integral_add (integrable_const _) hi,
    integral_add prior_integrable (integrable_const _)]
  simp [prior]

theorem prior_pos_int (b : ℝ) :
    (∫ y, (Ioi 0).indicator (fun t => 1 + (bump (base t) + b)) y ∂seedLaw) =
      (1+b)/2 + prior := by
  have he (y : ℝ) : (Ioi 0).indicator (fun t => 1 + (bump (base t) + b)) y =
      (Ioi 0).indicator (fun _ => 1+b) y + bump (base y) := by
    by_cases hy : y ∈ Ioi (0:ℝ)
    · rw [indicator_of_mem hy,indicator_of_mem hy]; ring
    · have hy' : y ≤ 0 := le_of_not_gt hy
      rw [indicator_of_notMem hy,indicator_of_notMem hy,base,max_eq_right (by linarith),
        min_eq_left zero_le_one,bump_zero,zero_add]
  simp_rw [he]
  rw [integral_add ((integrable_const _).indicator measurableSet_Ioi) prior_integrable,
    integral_indicator_const _ measurableSet_Ioi,smul_eq_mul,seed_positive]
  unfold prior
  ring

end GaussianTilts.Miss.Joint
