module

public import GaussianTilts.BalancedTotals

@[expose] public section

/-! Kernel-checked rational arithmetic for the two schedules. -/

open Finset Real
noncomputable section
namespace GaussianTilts.Paper.Balanced.Scheme

set_option maxHeartbeats 2200000 in
theorem base_mass_bound : base.total < 1.6 := by
  apply base.total_estimate.trans_lt
  norm_num [upperTotal, upperTail, upperTerm, cutoff, upperMass, upperExp, lowEuler, order,
    lowerGap, threshold, gap, entries, start, size, initial, sum_range_succ, Nat.doubleFactorial]

set_option maxHeartbeats 2200000 in
theorem base_volume_bound : base.volume < 159 := by
  apply base.volume_estimate.trans_lt
  norm_num [upperTotal, upperTail, upperTerm, cutoff, upperMass, upperExp, lowEuler, order,
    lowerGap, threshold, gap, entries, start, size, initial, sum_range_succ, Nat.doubleFactorial]

set_option maxHeartbeats 2200000 in
theorem fast_mass_bound : fast.total < 1.404 := by
  apply fast.total_estimate.trans_lt
  norm_num [upperTotal, upperTail, upperTerm, cutoff, upperMass, upperExp, lowEuler, order,
    lowerGap, threshold, gap, entries, start, size, initial, sum_range_succ, Nat.doubleFactorial]

set_option maxHeartbeats 2200000 in
theorem fast_extra_1 : fast.additional 1 < 258.08 := by
  apply (fast.additional_estimate 1).trans_lt
  norm_num [upperAdditional, exponent, upperTail, upperTerm, cutoff, upperMass, upperExp, lowEuler, order,
    lowerGap, threshold, gap, entries, start, size, initial, sum_range_succ, Nat.doubleFactorial]

set_option maxHeartbeats 2200000 in
theorem fast_extra_2 : fast.additional 2 < 95.91 := by
  apply (fast.additional_estimate 2).trans_lt
  norm_num [upperAdditional, exponent, upperTail, upperTerm, cutoff, upperMass, upperExp, lowEuler, order,
    lowerGap, threshold, gap, entries, start, size, initial, sum_range_succ, Nat.doubleFactorial]

set_option maxHeartbeats 2200000 in
theorem fast_extra_4 : fast.additional 4 < 2.014 := by
  apply (fast.additional_estimate 4).trans_lt
  norm_num [upperAdditional, exponent, upperTail, upperTerm, cutoff, upperMass, upperExp, lowEuler, order,
    lowerGap, threshold, gap, entries, start, size, initial, sum_range_succ, Nat.doubleFactorial]

set_option maxHeartbeats 2200000 in
theorem fast_extra_6 : fast.additional 6 < 0.963 := by
  apply (fast.additional_estimate 6).trans_lt
  norm_num [upperAdditional, exponent, upperTail, upperTerm, cutoff, upperMass, upperExp, lowEuler, order,
    lowerGap, threshold, gap, entries, start, size, initial, sum_range_succ, Nat.doubleFactorial]

set_option maxHeartbeats 2200000 in
theorem fast_extra_8 : fast.additional 8 < 0.333 := by
  apply (fast.additional_estimate 8).trans_lt
  norm_num [upperAdditional, exponent, upperTail, upperTerm, cutoff, upperMass, upperExp, lowEuler, order,
    lowerGap, threshold, gap, entries, start, size, initial, sum_range_succ, Nat.doubleFactorial]

end GaussianTilts.Paper.Balanced.Scheme

namespace GaussianTilts.Paper.Balanced

open Scheme in
theorem lemma18 : DyadicEnvelope :=
  ⟨initial_envelope,positive_envelope,Scheme.valid,base_mass_bound,base_volume_bound,
    fast_mass_bound,fast_extra_1,fast_extra_2,fast_extra_4,fast_extra_6,fast_extra_8⟩

end GaussianTilts.Paper.Balanced
