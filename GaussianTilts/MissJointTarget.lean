module

public import GaussianTilts.MissJointMass

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Set Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Miss.Joint

open Paper

open Transport
variable {k m : ℕ} {g : Family k m} {L : ℝ}

theorem hard_join (L h R : ℝ) (S : Finset (Fin k)) (g : Family k m)
    (x : Space (k*m)) (y : ℝ) :
    Real.exp (hard L h R S g (join x y)) = 1 + (bump (base y) + subtotal L h R S g x) := by
  simp [hard_exp,subtotal]

theorem hard_join_pos (L h R : ℝ) (S : Finset (Fin k)) (g : Family k m)
    (x : Space (k*m)) (y : ℝ) :
    (positive (k*m)).indicator (fun z => Real.exp (hard L h R S g z)) (join x y) =
      (Ioi 0).indicator (fun t => 1 + (bump (base t) + subtotal L h R S g x)) y := by
  by_cases hy : 0 < y
  · have hm : join x y ∈ positive (k*m) := by simpa [positive] using hy
    rw [indicator_of_mem hm,indicator_of_mem (show y ∈ Ioi (0:ℝ) from hy)]
    exact hard_join _ _ _ _ _ _ _
  · have hn : join x y ∉ positive (k*m) := by simpa [positive] using hy
    rw [indicator_of_notMem hn,indicator_of_notMem (show y ∉ Ioi (0:ℝ) from hy)]

theorem signal_nonneg (L h R : ℝ) (v : Space m) : 0 ≤ signalMass L h R v :=
  integral_nonneg fun _ => bump_nonneg _

theorem hard_target (hL : 4 ≤ L) (hg : ∀ i, ‖unitDir (g i)‖ = 1)
    (h R : ℝ) (S : Finset (Fin k)) :
    mass (hard L h R S g) (positive (k*m)) =
      1/2 + prior/2 * (1 / ((1+prior) + ∑ i ∈ S, signalMass L h R (unitDir (g i)))) := by
  have hl : 0 ≤ L := by linarith
  have hi := ((lip_iff hl).mp (hard_lip hL h R S hg)).integrable_exp
  obtain ⟨hsub,hint⟩ := subtotal_int hl hg h R S
  have hz : Z (hard L h R S g) =
      (1+prior) + ∑ i ∈ S, signalMass L h R (unitDir (g i)) := by
    unfold Z
    rw [integral_join _ hi]
    simp_rw [hard_join, prior_int]
    have hadd : Integrable (fun x => prior + subtotal L h R S g x) (gaussian (k*m)) :=
      (integrable_const _).add hint
    rw [integral_add (integrable_const _) hadd,integral_add (integrable_const _) hint,hsub]
    simp [add_assoc]
  have hs : (∫ x in positive (k*m), Real.exp (hard L h R S g x) ∂gaussian (k*m+1)) =
      (1 + ∑ i ∈ S, signalMass L h R (unitDir (g i)))/2 + prior := by
    rw [← integral_indicator (positive_measurable _),
      integral_join _ (hi.indicator (positive_measurable _))]
    simp_rw [hard_join_pos,prior_pos_int]
    have hadd : Integrable (fun x => (1 + subtotal L h R S g x)/2) (gaussian (k*m)) :=
      ((integrable_const _).add hint).div_const _
    rw [integral_add hadd (integrable_const _),integral_div,
      integral_add (integrable_const _) hint,hsub]
    simp
  have hp : 0 < (1+prior) + ∑ i ∈ S, signalMass L h R (unitDir (g i)) :=
    add_pos_of_pos_of_nonneg (by linarith [prior_ge]) (Finset.sum_nonneg fun _ _ => signal_nonneg _ _ _ _)
  unfold mass
  rw [hz,hs]
  field_simp
  ring

end GaussianTilts.Miss.Joint
