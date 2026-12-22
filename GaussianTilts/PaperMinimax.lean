module

public import GaussianTilts.PaperSimulation
public import GaussianTilts.Minimax

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts

namespace Paper
open Set

/-! Identification of the two minimax problems with the infimum over
attainable budgets for measurable finite transcripts. -/

variable {d : ℕ} {B ξ L r ε τ α : ℝ} {f : E d → ℝ}

theorem lip_iff (hL : 0 ≤ L) : Lip L f ↔ IsInput L f := by
  constructor
  · intro h
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [Real.dist_eq,Real.coe_toNNReal _ hL,dist_eq_norm]
    exact h x y
  · intro h x y
    simpa only [Real.norm_eq_abs,Real.coe_toNNReal _ hL,dist_eq_norm] using
      LipschitzWith.dist_le_mul h x y

theorem observed_iff : Observed B ξ f ↔ IsObserved B ξ f := by
  simp only [Observed,IsObserved,lip_iff (Real.sqrt_nonneg B)]

theorem tv_iff {ν : Measure (E d)} (hf : IsInput L f) :
    TV f ε ν ↔ TVLe ν (target f) ε := by
  simp only [TV, mass, Z, TVLe, target, tilted_real_apply hf.integrable_exp]

theorem target_exact (hf : IsObserved B ξ f) : Exact f (target f) :=
  fun s _ => tilted_real_apply hf.integrable_exp s

theorem accuracy_iff {P : Sampler d} :
    Accurate P L ε ↔ ∀ f, IsInput L f → (∀ᵐ t ∂seedLaw, P.Terminates f t) ∧
      TV f ε (seedLaw.map (P.out f)) :=
  forall_congr' fun _ => forall_congr' fun hf => and_congr_right' (tv_iff hf).symm

theorem estimation_iff {P : Estimator d} :
    Estimates P L τ α ↔ ∀ f, IsInput L f → (∀ᵐ t ∂seedLaw, P.Terminates f t) ∧
      estimate τ α f (seedLaw.map (P.out f)) := by
  refine forall_congr' fun f => forall_congr' fun hf => and_congr_right' ?_
  unfold estimate
  have hm : MeasurableSet {x : ℝ | |x - Real.log (Z f)| ≤ τ} :=
    measurableSet_le (measurable_id.sub_const _).abs measurable_const
  rw [measureReal_def,measureReal_def, Measure.map_apply (P.out_measurable hf.measurable) hm]
  rfl

theorem best_eq {Y : Type} [MeasurableSpace Y] [Nonempty Y] (hL : 0 ≤ L)
    (hr : 0 < r) (good : (E d → ℝ) → Measure Y → Prop) (valid : Policy d Y → Prop)
    (hv : ∀ P, valid P ↔ ∀ f, IsInput L f → (∀ᵐ t ∂seedLaw, P.Terminates f t) ∧
      good f (seedLaw.map (P.out f))) :
    best L r good = ⨅ P : Policy d Y, ⨅ _ : valid P, worstCost P L r := by
  apply le_antisymm
  · refine le_iInf fun P => le_iInf fun hp => sInf_le ?_
    refine ⟨readProgram P.asProgram,fun f hf => ?_⟩
    have h := (lip_iff hL).mp hf
    obtain ⟨ht,hg⟩ := (hv P).mp hp f h
    exact readPolicy hr h.measurable ht hg (cost_le_worst P h)
  · refine le_sInf fun b hb => ?_
    obtain ⟨A,hA⟩ := hb
    have hs (f : E d → ℝ) (hf : IsInput L f) :=
      (hA f ((lip_iff hL).mpr hf)).simulate hr
    have hp := (hv A.policy).mpr fun f hf => ⟨(hs f hf).1,(hs f hf).2.1⟩
    exact iInf_le_of_le A.policy (iInf_le_of_le hp
      (iSup_le fun f => iSup_le fun hf => (hs f hf).2.2))

theorem positive_dims (g : ℕ → ℝ≥0∞) :
    (⨆ d : ℕ, ⨆ _ : 0 < d, g d) = ⨆ d : ℕ, g (d+1) := by
  apply le_antisymm
  · refine iSup_le fun d => iSup_le fun h => ?_
    cases d with
    | zero => exact absurd h (Nat.lt_irrefl _)
    | succ n => exact le_iSup (fun k => g (k+1)) n
  · exact iSup_le fun n => le_iSup_of_le (n+1) (le_iSup_of_le (Nat.succ_pos _) le_rfl)

/-- Both directions are essential. This equality also transports lower
bounds against arbitrary admissible finite-transcript decision trees. -/
theorem sampling_eq (hL : 0 ≤ L) (hr : 0 < r) : sampling ε r L = complexity ε r L := by
  unfold sampling complexity
  rw [positive_dims (fun d => best (d := d) L r (fun f => TV f ε))]
  exact iSup_congr fun _ => best_eq hL hr _ _ fun _ => accuracy_iff

theorem estimating_eq (hL : 0 ≤ L) : estimating τ α L = estimationCost τ α L := by
  unfold estimating estimationCost
  rw [positive_dims (fun d => best (d := d) L 1 (estimate τ α))]
  exact iSup_congr fun _ => best_eq hL zero_lt_one _ _ fun _ => estimation_iff

end Paper
end GaussianTilts
