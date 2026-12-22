module

public import GaussianTilts.ProxUpper
public import GaussianTilts.ProxLinear

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Paper.Prox

open Pilot
open scoped MeasureTheory

theorem predictor_scalar {D s b G : ℝ} (hd : 0 < D) (hG : 0 < G) (hs : D ≤ G^2*s)
    (h : b*s ≤ (1-D/(D+1))^2*s + (D/(D+1)*G⁻¹)^2) : b ≤ 1/(D+1) := by
  have hp : 0 < s := pos_of_mul_pos_right (hd.trans_le hs) (sq_nonneg _)
  apply le_of_mul_le_mul_right _ hp
  refine h.trans ?_
  have h₀ := mul_le_mul_of_nonneg_left hs hd.le
  field_simp
  linarith

theorem dimension_bound {d : ℕ} {G α b : ℝ} {V : E d → ℝ}
    (hd : 0 < d) (hG : 0 < G) (h : admissible G V)
    {K : Kernel (E d) (E d)} [IsMarkovKernel K] (hK : Transition G V K)
    (hp : Poincare (equilibrium V) α⁻¹) (hg : hasGap (equilibrium V) K b) :
    b ≤ 1/((d:ℝ)+1) := by
  have := equilibrium_prob h
  obtain ⟨i,hi⟩ := large_coordinate hd h hp
  have he := (hg _ (centered_lp hp i)).trans (linear_bound hG h hK hp i (d/((d:ℝ)+1)))
  unfold centered at he
  rw [variance_sub_const (coordinate i).continuous.measurable.aestronglyMeasurable] at he
  exact predictor_scalar (by positivity) hG hi he

theorem spectral_gap : GapClaim := by
  intro d hd G hG V h K hM hK
  refine ⟨equilibrium_prob h,invariant hG h hK,reversible hG h hK,
    fun _ hf => extend_positive hG h hK hf,fun α ha => ?_⟩
  obtain ⟨ht,hl,hu⟩ := real_gap (lower hG h ha.1 ha.2.1 hK)
    (b := min (4*α/G^2) (1/((d:ℝ)+1))) (fun b hb =>
      le_min (upper hG h hK ha hb) (dimension_bound hd hG h hK ha.2.1 hb))
  exact ⟨ht,hl,hu,alpha_le hd h ha.1 ha.2.1⟩

end GaussianTilts.Paper.Prox
