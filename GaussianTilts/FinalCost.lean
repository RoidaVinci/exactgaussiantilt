module

public import GaussianTilts.FinalRecord

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section

namespace GaussianTilts.FinalSampler

/-! Uniform costs for the two path records, their likelihood-weighted
replays, the independent normalizer, and the geometric allocation loop. -/

open Allocation GaussianTilts.Path Normalizer

variable {d : ℕ} {U : Sampler d} {B ξ r D L C : ℝ} {f : Space d → ℝ}
  {Z F R : Type} [MeasurableSpace Z] [MeasurableSpace F] [MeasurableSpace R]
  {M : Operations Z F R} {E : Routines (Space d) Z F R}
  {P : Measure Z} {μ : Measure F} {ν : Measure R}

def feeN (D B : ℝ) := Normalizer.costConstant D * scale B
def reverseFee (D B C : ℝ) := (C + C) + feeN D B
def replayFee (D L B C : ℝ) := pairCap L 7 * (pairCharge L 7 C + feeN D B)
def outer (r L : ℝ) := Allocation.costConstant r (pairCap L 7) (Real.exp (-6))

theorem feeN_pos (hD : 0 ≤ D) (B : ℝ) : 0 < feeN D B :=
  mul_pos (Normalizer.costConstant_pos hD) (scale_pos _)

theorem reverseFee_nonneg (hD : 0 ≤ D) (hC : 0 ≤ C) (B : ℝ) : 0 ≤ reverseFee D B C :=
  add_nonneg (add_nonneg hC hC) (feeN_pos hD B).le

theorem replayFee_nonneg (hD : 0 ≤ D) (hC : 0 ≤ C) (L B : ℝ) : 0 ≤ replayFee D L B C :=
  mul_nonneg (pairCap_pos _ _).le (add_nonneg (pairCharge_nonneg L 7 hC) (feeN_pos hD B).le)

theorem outer_pos (hr : 1 ≤ r) (L : ℝ) : 0 < outer r L :=
  Allocation.costConstant_pos hr (pairCap_pos _ _) (Real.exp_pos _)

theorem combined_reverse_cost [IsProbabilityMeasure ν]
    (h : Assumptions U B ξ r D f) (hC : 0 ≤ C)
    (hu : queryCost ν M.reverseWork r ≤ ENNReal.ofReal (C + C)) :
    queryCost (ν.prod (reverseLaw B)) (combined M U B h.observed.1).reverseWork r ≤
      ENNReal.ofReal (reverseFee D B C) := by
  rw [reverseFee,ENNReal.ofReal_add (add_nonneg hC hC) (feeN_pos h.cost B).le]
  exact (M.merge_reverse_cost _ le_rfl _ _ h.moment).trans (add_le_add hu (h.reverse_cost 7))

theorem combined_weighted [IsProbabilityMeasure P] [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (h : Assumptions U B ξ r D f) (hC : 0 ≤ C)
    (hR : M.ReverseLaw P μ ν) (hk : M.K ≤ pairCap L 7)
    (hv : M.weightedForward P μ r ≤ ENNReal.ofReal (pairCharge L 7 C)) :
    (combined M U B h.observed.1).weightedForward (P.prod (baseLaw U B f))
        (μ.prod (forwardLaw B)) r ≤ ENNReal.ofReal (replayFee D L B C) := by
  have := baseLaw_probability U B h.observed.1
  have hK : (combined M U B h.observed.1).K ≤ pairCap L 7 :=
    (combined_K M U B _).trans_le hk
  rw [replayFee, ENNReal.ofReal_mul (pairCap_pos _ _).le,
    ENNReal.ofReal_add (pairCharge_nonneg _ _ hC) (feeN_pos h.cost B).le]
  refine ((combined_reverse hR U B h.observed.1).weighted_le h.moment).trans
    (mul_le_mul' (ENNReal.ofReal_mono hK) ?_)
  exact (M.merge_replay_cost _ le_rfl _ _ h.moment).trans
    (add_le_add ((hR.replay_le h.moment).trans hv) (h.replay_cost 7))

def coefficient (D L : ℝ) :=
  1 + (2 + Normalizer.costConstant D) +
    pairCap L 7 * (pairCharge L 7 1 + Normalizer.costConstant D)

def constant (r L D : ℝ) := outer r L * coefficient D L

theorem constant_pos (hr : 1 ≤ r) (L : ℝ) (hD : 0 ≤ D) : 0 < constant r L D := by
  have := Normalizer.costConstant_pos hD
  have := pairCharge_nonneg L 7 zero_le_one
  have := pairCap_pos L 7
  exact mul_pos (outer_pos hr L) (by unfold coefficient; positivity)

theorem fee_le (hr : 1 ≤ r) (hB : 0 ≤ B) (hC : 0 ≤ C) (L : ℝ) (hD : 0 ≤ D) :
    outer r L * (1 + reverseFee D B C + replayFee D L B C) ≤ constant r L D * (C + scale B) := by
  have hN := Normalizer.costConstant_pos hD
  have hK := pairCap_pos L 7
  have hS : 1 ≤ scale B := Normalizer.scale_one hB
  have hs := scale_pos B
  have hQ := pairCharge_nonneg L 7 zero_le_one
  have h1 : 1 ≤ C + scale B := hS.trans (le_add_of_nonneg_left hC)
  have h2 : reverseFee D B C ≤ (2 + Normalizer.costConstant D) * (C + scale B) := by
    unfold reverseFee feeN
    nlinarith [mul_nonneg hN.le hC]
  have h3 : replayFee D L B C ≤
      pairCap L 7 * (pairCharge L 7 1 + Normalizer.costConstant D) * (C + scale B) := by
    rw [replayFee, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hK.le
    rw [show pairCharge L 7 C = pairCharge L 7 1 * C by unfold pairCharge; ring, feeN]
    nlinarith [mul_nonneg hQ hs.le, mul_nonneg hN.le hC]
  rw [constant,mul_assoc,coefficient,add_mul,add_mul,one_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add h1 h2) h3) (outer_pos hr L).le

end GaussianTilts.FinalSampler
