module

public import GaussianTilts.ScheduleModel
public import GaussianTilts.NormalizerDecay

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Schedule

/-! Summed per-block loss and costs. The two costs have separate absolute
majorants, of which the second tends to zero as the initial count grows. -/

open Normalizer (decay decay_pos decay_summable decay_tsum_pos)

def steps (N k : ℕ) := N*(k+1)^2

def damp (r : ℝ) (n : ℕ) := Real.exp (-(√(n:ℝ))/(256*r))

def blockLoss (A : ℝ) (N k : ℕ) := A/(steps N k:ℝ)

def ordinary (A : ℝ) (N k : ℕ) :=
  A*(steps N k:ℝ)^11 * Real.exp (-(k:ℝ)/8)

def recursive (A r : ℝ) (N k : ℕ) :=
  A*(steps N k:ℝ)*damp r (steps N k)

def blockCost (A r D B : ℝ) (N k : ℕ) :=
  ordinary A N k * scale B + recursive A r N k * (1+D*scale B)

def ordinaryTotal (A : ℝ) (N : ℕ) :=
  (A*(N:ℝ)^11) * ∑' k, decay 22 (1/8) k

def recursiveTotal (A r : ℝ) (N : ℕ) :=
  (A*(N:ℝ)*damp r N) * ∑' k, decay 2 1 k

variable {A r ε D B : ℝ} {N k : ℕ}

theorem steps_ge (N k : ℕ) : N ≤ steps N k :=
  le_mul_of_one_le_right (Nat.zero_le _) (one_le_pow₀ (by omega))

theorem steps_cast (N k : ℕ) : (steps N k:ℝ) = N*((k:ℝ)+1)^2 := by
  unfold steps
  push_cast
  rfl

theorem blockLoss_nonneg (hA : 0 ≤ A) (N k : ℕ) : 0 ≤ blockLoss A N k := by
  unfold blockLoss
  positivity

theorem blockLoss_sum (hA : 0 ≤ A) (hN : 1 ≤ N) (j : ℕ) :
    ∑ k ∈ Finset.range j, blockLoss A N k ≤ 2*A := by
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  let g := fun k : ℕ => 1/((k:ℝ)+1)
  have h (k : ℕ) : blockLoss A N k ≤ A * (2 * (g k - g (k+1))) := by
    rw [blockLoss,steps_cast,← mul_one_div]
    apply mul_le_mul_of_nonneg_left _ hA
    refine (one_div_le_one_div_of_le (show 0 < ((k:ℝ)+1)^2 by positivity)
      (le_mul_of_one_le_left (by positivity) hN')).trans ?_
    unfold g
    push_cast
    field_simp
    linarith
  refine (Finset.sum_le_sum (fun k _ => h k)).trans ?_
  rw [← Finset.mul_sum,← Finset.mul_sum,Finset.sum_range_sub',mul_comm 2 A]
  have hg : 0 ≤ g j := by unfold g; positivity
  have h0 : g 0 = 1 := by norm_num [g]
  exact mul_le_mul_of_nonneg_left (by linarith) hA

theorem blockCost_nonneg (hA : 0 ≤ A) (hD : 0 ≤ D) (r B : ℝ) (N k : ℕ) :
    0 ≤ blockCost A r D B N k := by
  unfold blockCost ordinary recursive damp scale
  positivity

theorem ordinaryTotal_pos (hA : 0 < A) (hN : 1 ≤ N) : 0 < ordinaryTotal A N :=
  mul_pos (by positivity) (decay_tsum_pos 22 (by norm_num))

theorem ordinary_eq (A : ℝ) (N k : ℕ) :
    ordinary A N k = (A*(N:ℝ)^11)*decay 22 (1/8) k := by
  rw [ordinary, steps_cast, mul_pow, ← pow_mul, decay,
    show -(k:ℝ)/8 = -(1/8:ℝ)*k by ring, show 2*11 = (22:ℕ) by decide]
  simp only [mul_assoc]

theorem ordinary_sum (hA : 0 ≤ A) (N j : ℕ) :
    ∑ k ∈ Finset.range j, ordinary A N k ≤ ordinaryTotal A N := by
  simp_rw [ordinary_eq]
  rw [← Finset.mul_sum, ordinaryTotal]
  exact mul_le_mul_of_nonneg_left
    ((decay_summable 22 (by norm_num : (0:ℝ) < 1/8)).sum_le_tsum _
      (fun k _ => (decay_pos _ _ k).le)) (by positivity)

theorem recursive_le (hA : 0 ≤ A) (hr : 1 ≤ r) (hN : 256*r ≤ √(N:ℝ)) (k : ℕ) :
    recursive A r N k ≤ (A*(N:ℝ)*damp r N)*decay 2 1 k := by
  have hr' : 0 < 256*r := by linarith
  have hrN : √(steps N k:ℝ) = √(N:ℝ)*((k:ℝ)+1) := by
    rw [steps_cast,Real.sqrt_mul (by positivity),Real.sqrt_sq (by positivity)]
  have hu : damp r (steps N k) ≤ damp r N * Real.exp (-1*(k:ℝ)) := by
    rw [damp,damp,← Real.exp_add,Real.exp_le_exp,hrN]
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right hN (Nat.cast_nonneg (α:=ℝ) k)]
  rw [recursive,decay]
  refine (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ A*(steps N k:ℝ))).trans_eq ?_
  rw [steps_cast]
  ac_rfl

theorem recursive_sum (hA : 0 ≤ A) (hr : 1 ≤ r) (hN : 256*r ≤ √(N:ℝ)) (j : ℕ) :
    ∑ k ∈ Finset.range j, recursive A r N k ≤ recursiveTotal A r N := by
  refine (Finset.sum_le_sum (fun k _ => recursive_le hA hr hN k)).trans ?_
  rw [← Finset.mul_sum,recursiveTotal]
  exact mul_le_mul_of_nonneg_left
    ((decay_summable 2 zero_lt_one).sum_le_tsum _ (fun k _ => (decay_pos _ _ k).le))
    (by unfold damp; positivity)

/-- A quantitative limit suffices to choose an arbitrarily small recursive
coefficient independently of the largest block. We take square grid sizes. -/
theorem recursive_limit (A : ℝ) (hr : 1 ≤ r) :
    Tendsto (fun m : ℕ => recursiveTotal A r (m^2)) atTop (𝓝 0) := by
  have hr' : 0 < 1/(256*r) := by positivity
  have h := ((Real.summable_pow_mul_exp_neg_nat_mul 2 hr').tendsto_atTop_zero.const_mul A).mul_const
    (∑' k, decay 2 1 k)
  simp only [mul_zero,zero_mul] at h
  refine h.congr' (Eventually.of_forall fun m => ?_)
  simp only [recursiveTotal,damp,Nat.cast_pow,Real.sqrt_sq (Nat.cast_nonneg m)]
  simp only [mul_assoc, show -(1/(256*r))*(m:ℝ) = -(m:ℝ)/(256*r) by ring]

theorem choose_count (A : ℝ) (hr : 1 ≤ r) (nMin : ℕ) (hε : 0 < ε) :
    ∃ N : ℕ, 1 ≤ N ∧ nMin ≤ N ∧ 256*r ≤ √(N:ℝ) ∧ recursiveTotal A r N ≤ ε := by
  have h := ((recursive_limit A hr).eventually (gt_mem_nhds hε)).and
    ((eventually_ge_atTop (1:ℕ)).and ((eventually_ge_atTop nMin).and
      (eventually_ge_atTop ⌈256*r⌉₊)))
  obtain ⟨m, h1, h2, h3, h4⟩ := h.exists
  refine ⟨m^2,one_le_pow₀ h2,h3.trans (le_self_pow₀ h2 (by decide)),?_,h1.le⟩
  rw [Nat.cast_pow, Real.sqrt_sq (by positivity)]
  exact (Nat.le_ceil _).trans (Nat.cast_le.mpr h4)

def total (A ε : ℝ) (N : ℕ) := ordinaryTotal A N + ε + A

theorem total_pos (hA : 0 < A) (hε : 0 < ε) (hN : 1 ≤ N) : 0 < total A ε N :=
  add_pos (add_pos (ordinaryTotal_pos hA hN) hε) hA

theorem blockCost_sum (hA : 0 ≤ A) (hr : 1 ≤ r) (hD : 0 ≤ D) (hB : 0 ≤ B)
    (hN : 256*r ≤ √(N:ℝ)) (hε : 0 < ε) (he : recursiveTotal A r N ≤ ε) (j : ℕ) :
    (∑ k ∈ Finset.range j, blockCost A r D B N k) + A ≤ (total A ε N + ε * D)*scale B := by
  have hb := Normalizer.scale_one hB
  have hb' : 0 ≤ scale B := by linarith
  simp only [blockCost,Finset.sum_add_distrib,← Finset.sum_mul]
  calc
    _ ≤ ordinaryTotal A N * scale B + ε * (1+D*scale B) + A :=
      add_le_add_left (add_le_add (mul_le_mul_of_nonneg_right (ordinary_sum hA N j) hb')
        (mul_le_mul_of_nonneg_right ((recursive_sum hA hr hN j).trans he) (by positivity))) _
    _ ≤ _ := by
      unfold total
      linarith [mul_le_mul_of_nonneg_left hb (add_nonneg hε.le hA)]

end GaussianTilts.Schedule
