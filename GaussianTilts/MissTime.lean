module

public import GaussianTilts.MissSmooth

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Set Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Miss

open Interpolation

variable {d n : ℕ} {u s : ℝ} {v : Fin n → Space d}

theorem row_linear (v : Fin n → Space d) (u s : ℝ) (i : Fin n) :
    Integrable (fun x => row v u s i x * project (v i) x) (gaussian d) :=
  test_linear_int (row_good v u s i).test (InnerProductSpace.toDual ℝ _ (v i))

theorem score_eq (v : Fin n → Space d) (u s : ℝ) (i : Fin n) :
    score v u s i = fun x =>
      (row v u s i x * project (v i) x - row v u s i x * (u / mag s))/s^2 := by
  funext x
  rw [score,← mul_div_assoc,mul_sub]

theorem score_int (v : Fin n → Space d) (u s : ℝ) (i : Fin n) :
    Integrable (score v u s i) (gaussian d) := by
  rw [score_eq]
  exact ((row_linear v u s i).sub ((row_good v u s i).int.mul_const (u / mag s))).div_const _

theorem score_bound (hv : ∀ i, ‖v i‖ = 1) (i : Fin n) (x : Space d) (u : ℝ)
    {t : ℝ} (ht : 0 < t) (hs : t ≤ s) :
    |score v u s i x| ≤ (‖x‖ + |u|)/t^2 := by
  rw [score,abs_mul,abs_div,abs_of_nonneg (sq_nonneg s)]
  refine (mul_le_of_le_one_left (by positivity) ((row_good _ _ _ _).abs_le _)).trans ?_
  refine div_le_div₀ (by positivity) ?_ (by positivity) (by gcongr)
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · simpa [project,hv] using (abs_real_inner_le_norm (v i) x)
  · rw [abs_div,abs_of_pos (mag_pos s)]
    exact div_le_self (abs_nonneg _) (mag_one s)

theorem smooth_deriv (hv : ∀ i, ‖v i‖ = 1) (u : ℝ) (hs : 0 < s) :
    HasDerivAt (smooth v u) (∑ i, ∫ x, score v u s i x ∂gaussian d) s := by
  let F := fun t => box v u t Finset.univ
  let D := fun t x => ∑ i, score v u t i x
  let B := fun x : Space d => (n:ℝ) * ((‖x‖ + |u|)/(s/2)^2)
  have hb : Integrable B (gaussian d) :=
    ((IsGaussian.integrable_fun_id.norm.add (integrable_const |u|)).div_const _).const_mul _
  have hi : Integrable (D s) (gaussian d) :=
    integrable_finsetSum _ (fun i _ => score_int v u s i)
  have hbound : ∀ᵐ x ∂gaussian d, ∀ t ∈ Ioi (s/2), ‖D t x‖ ≤ B x := by
    refine Eventually.of_forall fun x t ht => ?_
    rw [Real.norm_eq_abs]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
      score_bound hv i x u (half_pos hs) (mem_Ioi.mp ht).le)
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using h
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := D)
    (Ioi_mem_nhds (half_lt_self hs))
    (Eventually.of_forall fun _ => (box_good _ _ _ _).int.aestronglyMeasurable)
    (box_good _ _ _ _).int hi.aestronglyMeasurable hbound hb
    (Eventually.of_forall fun x t ht => box_deriv _ _ _ ((half_pos hs).trans (mem_Ioi.mp ht)))
  rw [← integral_finsetSum _ (fun i _ => score_int v u s i)]
  exact h.2

end GaussianTilts.Miss
