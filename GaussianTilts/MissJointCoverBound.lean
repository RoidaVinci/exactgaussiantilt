module

public import GaussianTilts.MissJointPeel

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Set Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Miss.Joint

open Paper

variable {k m n : ℕ} {L h R q : ℝ}

theorem cover_le (P : Sampler (k*m+1)) (L : ℝ) (n : ℕ) (hq : 0 ≤ q)
    (hu : ∀ (i : Fin k) (z : Space (k*m+1)), (gaussian m).real (hitsAt h R i z) ≤ q) (t : ℝ) :
    (directions k m).real (Prod.mk t ⁻¹' cover P n L h R) ≤ (2*n*q)^k := by
  have hs : Prod.mk t ⁻¹' cover P n L h R =
      ⋃ S : Finset (Fin k), ⋃ τ : Fin k → Fin n, assigned P L h R S τ t Finset.univ := by
    ext g
    simp [cover,assigned]
  rw [hs]
  refine le_trans (measureReal_iUnion_fintype_le _) ?_
  refine le_trans (Finset.sum_le_sum (s := Finset.univ)
    (fun S _ => (measureReal_iUnion_fintype_le
      (μ := directions k m) (fun τ : Fin k → Fin n =>
        assigned P L h R S τ t Finset.univ)).trans
        (Finset.sum_le_sum fun τ _ => assignment_bound P L hq hu S τ t Finset.univ))) ?_
  simp [Fintype.card_finset,mul_pow,mul_assoc]

theorem cover_upper (P : Sampler (k*m+1)) (L : ℝ) (n : ℕ) (hq : 0 ≤ q)
    (hu : ∀ (i : Fin k) (z : Space (k*m+1)), (gaussian m).real (hitsAt h R i z) ≤ q) :
    (seedLaw.prod (directions k m)).real (cover P n L h R) ≤ (2*n*q)^k := by
  rw [sections _ _ (measurable_cover _ _ _ _ _)]
  have hh := integral_mono_of_nonneg (μ := seedLaw)
    (Eventually.of_forall (fun _ => measureReal_nonneg))
    (integrable_const _) (Eventually.of_forall (cover_le P L n hq hu))
  simpa using hh

theorem good_directions (k : ℕ) (hm : 0 < m) :
    ∀ᵐ g ∂directions k m, ∀ i, ‖unitDir (g i)‖ = 1 := by
  rw [ae_all_iff]
  exact fun i => (measurePreserving_eval (fun _ => gaussian m) i).quasiMeasurePreserving.ae
    (norm_unitDir_ae hm)

end GaussianTilts.Miss.Joint
