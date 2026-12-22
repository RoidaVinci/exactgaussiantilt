module

public import GaussianTilts.LatencyHighLaw

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Latency

open Paper (E Search Lip Corrector Correction)
open Paper.Search (H base seed q)
open Bounded

namespace High
variable {d K : ℕ} {S : Search d} {f : E d → ℝ} {L B a c η C : ℝ}
    {A : Corrector d} {D : S.Law f L B a c K}

/-! There is a second charge only on the success branch. Neither
independence of the two charges nor independence of cost and output of
the reverse procedure is required. -/

theorem split_charge {u v c x y : ℝ} (hu : 0 ≤ u) (hc : 2*u ≤ c) (hv : 2*u ≤ v)
    (hx : 0 ≤ x) (hy : 0 ≤ y) : xp (u*(x+y)) ≤ xp (c*x) + xp (v*y) := by
  rcases le_total y x with h|h
  · refine le_add_right (xp_mono ?_)
    nlinarith [mul_le_mul_of_nonneg_right hc hx, mul_le_mul_of_nonneg_left h hu]
  · refine le_add_left (xp_mono ?_)
    nlinarith [mul_le_mul_of_nonneg_right hv hy, mul_le_mul_of_nonneg_left h hu]

theorem split_work (R : Correction A D η C) {u v : ℝ} (hu : 0 ≤ u)
    (hc : 2*u ≤ c) (hv : 2*u ≤ v) (t : Pre) :
    Retry.charge (basic R).work u t ≤ Retry.charge D.work c t.1 +
      (present D).indicator (fun y => Retry.charge R.work v (index D y)) t := by
  simp only [Retry.charge,basic,extra]
  by_cases h : t ∈ present D
  · rw [indicator_of_mem h,indicator_of_mem h,Nat.cast_add]
    exact split_charge hu hc hv (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · rw [indicator_of_notMem h,indicator_of_notMem h,add_zero,add_zero]
    exact xp_mono (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))

theorem cost (R : Correction A D η C) (hL : 0 ≤ L) (hf : Lip L f)
    {u : ℝ} (hu : 0 ≤ u) (hc : 2*u ≤ c) (hv : 2*u ≤ η/(max 1 L)^2) :
    (record R).cost law u ≤ 4 + xp (C*(max 1 L)^2) := by
  let v := η/(max 1 L)^2
  have hm : Measurable (fun t : Pre => Retry.charge D.work c t.1) :=
    (Retry.charge_m D.hmW c).comp measurable_fst
  rw [record,law,Attempt.thin_cost,Attempt.cost]
  refine (lintegral_mono (μ:=preLaw) (split_work R hu hc hv)).trans ?_
  rw [lintegral_add_left hm,lintegral_indicator (present_m D)]
  refine add_le_add ?_ ?_
  · exact (measurePreserving_fst.lintegral_comp (Retry.charge_m D.hmW c)).trans_le D.cost
  · have hg := Retry.charge_m R.mw v
    refine (split D hg (success D)).trans_le ?_
    exact (transfer_le D hL hf
      (F:=fun z => ∫⁻ t, Retry.charge R.work v (z,t) ∂seed)
      hg.lintegral_prod_right').trans R.cost

end High

end GaussianTilts.Latency
