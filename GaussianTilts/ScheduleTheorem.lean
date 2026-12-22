module

public import GaussianTilts.ScheduleBlock

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Schedule

/-! A uniform grid for every budget, without truncating recursive calls.
The precision bound only depends on the fixed initial count and unit tolerance.
The loss bound is independent even of the requested contraction coefficient. -/

variable {P : ℝ → ℝ → ℝ → ℝ → Prop} {d N nMin : ℕ}
  {B ξ r A D c c_unit ε : ℝ}

theorem Rules.path (R : Rules P d N nMin B ξ r A D (precision N c_unit))
    (hA : 1 ≤ A) (hr : 1 ≤ r) (hu : 0 < c_unit) (hD : 0 ≤ D) (hB : 1 < B)
    (hN : nMin ≤ N) (hm : 24 ≤ nMin) (ht : ξ ≤ tolerance d B (precision N c_unit))
    (hd : 256*r ≤ √(N:ℝ)) (hε : 0 < ε) (he : recursiveTotal A r N ≤ ε) :
    P 0 B (loss A) ((total A ε N + ε*D)*scale B) := by
  let j := ⌈B⌉₊ - 1
  have hj : 1 < ⌈B⌉₊ := Nat.lt_ceil.mpr (by simpa)
  have hj' : 0 < j := by omega
  have hjB : (j:ℝ) < B := Nat.lt_ceil.mp (by omega)
  have htB : B-(j:ℝ) ≤ 1 := by
    rw [show j = ⌈B⌉₊ - 1 by rfl,Nat.cast_sub (by omega),Nat.cast_one]
    linarith [Nat.le_ceil B]
  have hA' : 0 ≤ A := by linarith
  have hB' : 0 ≤ B := by linarith
  have hN' : 1 ≤ N := by omega
  have hd₁ : ∀ i, 0 ≤ blockLoss A N i := blockLoss_nonneg hA' N
  have hd₂ : ∀ i, 0 ≤ blockCost A r D B N i := blockCost_nonneg hA' hD r B N
  have hblocks : P 0 (j:ℝ) (∑ i ∈ Finset.range j, blockLoss A N i)
      (∑ i ∈ Finset.range j, blockCost A r D B N i) := by
    have hchain := R.chain hj' (fun i => (i:ℝ)) (blockLoss A N) (blockCost A r D B N)
      (by simp) hjB.le Nat.strictMono_cast hd₁ hd₂ (by
        intro i hi
        have hcast : (i:ℝ)+1 ≤ (j:ℝ) := by exact_mod_cast hi
        simpa only [Nat.cast_add,Nat.cast_one] using R.block hA' hD hB hu hN hm ht
          (hcast.trans_lt hjB))
    simpa only [Nat.cast_zero] using hchain
  have hj₀ : (0:ℝ) < j := by exact_mod_cast hj'
  have hb₁ := Finset.sum_nonneg (s := Finset.range j) (fun i _ => hd₁ i)
  have hb₂ := Finset.sum_nonneg (s := Finset.range j) (fun i _ => hd₂ i)
  have hpath := R.add le_rfl hj₀ hjB le_rfl hb₁ hb₂ hA' hA' hblocks
    (R.terminal hj₀.le hjB htB)
  exact R.mono le_rfl (by linarith) le_rfl (add_nonneg hb₁ hA') (add_nonneg hb₂ hA')
    (by unfold loss; linarith [blockLoss_sum hA' hN' j])
    (blockCost_sum hA' hr hD hB' hd hε he j) hpath

/-- Choose the grid, precision and ordinary cost once for all dimensions and
budgets. The remaining recursive coefficient is at most ε. -/
theorem schedule (hA : 1 ≤ A) (hr : 1 ≤ r) (hmin : 24 ≤ nMin)
    (hu : 0 < c_unit) (he : 0 < ε) :
    ∃ (N : ℕ) (c C : ℝ), Good A r c_unit nMin ε N c C := by
  obtain ⟨N, hN, hn, hd, hrec⟩ := choose_count A hr nMin he
  refine ⟨N, precision N c_unit, total A ε N, hN, hn, precision_pos hN hu,
    total_pos (by linarith) he hN, precision_le_unit _ _, by unfold loss; linarith, ?_, ?_⟩
  · exact fun hB _ ht => precision_small hN hu hB ht
  · exact fun hB hD _ ht R => R.path hA hr hu hD hB hn hmin ht hd he hrec

end GaussianTilts.Schedule
