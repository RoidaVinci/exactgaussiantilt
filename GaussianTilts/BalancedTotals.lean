module

public import GaussianTilts.BalancedEnclose

@[expose] public section

open Finset Real
noncomputable section
namespace GaussianTilts.Paper.Balanced.Scheme

variable (s : Scheme)

theorem total_estimate : s.total ≤ s.upperTotal 0 := by
  simpa only [total, term, pow_zero, one_mul] using
    (s.total_upper (show 0 ≤ 2 by decide))

theorem volume_estimate : s.volume ≤ s.upperTotal 1 := by
  simpa only [volume, term, pow_one] using
    (s.total_upper (show 1 ≤ 2 by decide))

def extra (p j : ℕ) :=
  if s.exponent j = p then ((s.size j:ℝ)-1)*s.mass j else 0

theorem size_one (j : ℕ) : (1:ℝ) ≤ s.size j := by exact_mod_cast s.size_pos j

theorem extra_bounds (p j : ℕ) : 0 ≤ s.extra p j ∧ s.extra p j ≤ s.term 1 j := by
  have h := s.mass_pos j
  have hz := sub_nonneg.mpr (s.size_one j)
  rw [extra,term,pow_one]
  split
  · exact ⟨by positivity,mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one) h.le⟩
  · exact ⟨le_rfl,by positivity⟩

theorem extra_summable (p : ℕ) : Summable (s.extra p) :=
  Summable.of_nonneg_of_le (fun _ => (s.extra_bounds p _).1)
    (fun _ => (s.extra_bounds p _).2) (s.term_summable (by decide : 1 ≤ 2))

theorem extra_tail (p : ℕ) :
    (∑' n, s.extra p (n+s.cutoff)) ≤ if p = 8 then s.upperTail 1 else 0 := by
  split
  · apply le_trans _ (s.tail_upper (by decide : 1 ≤ 2))
    exact hasSum_le (fun n => (s.extra_bounds p (n+s.cutoff)).2)
      ((summable_nat_add_iff s.cutoff).mpr (s.extra_summable p)).hasSum
      ((summable_nat_add_iff s.cutoff).mpr (s.term_summable (by decide : 1 ≤ 2))).hasSum
  · rename_i h
    have hn (j : ℕ) : s.exponent (j+s.cutoff) = 8 := by
      have hv := s.cutoff_ge
      rw [exponent, ite_eq_right (by omega), s.order_tail (by omega)]
    simp only [extra,hn,ite_eq_right (Ne.symm h),tsum_zero,le_refl]

def upperAdditional (p : ℕ) :=
  (∑ j ∈ range s.cutoff,
    if s.exponent j = p then ((s.size j:ℝ)-1)*s.upperMass j else 0) +
    if p = 8 then s.upperTail 1 else 0

theorem additional_estimate (p : ℕ) : s.additional p ≤ s.upperAdditional p := by
  change (∑' j, s.extra p j) ≤ _
  rw [← (s.extra_summable p).sum_add_tsum_nat_add s.cutoff]
  refine add_le_add (sum_le_sum fun j _ => ?_) (s.extra_tail p)
  unfold extra
  split
  · exact mul_le_mul_of_nonneg_left (s.mass_le_upper j) (sub_nonneg.mpr (s.size_one j))
  · exact le_rfl

end GaussianTilts.Paper.Balanced.Scheme
