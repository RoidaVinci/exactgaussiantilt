module

public import GaussianTilts.LocalDecision

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Local

/-! Dyadic ancestry and probabilities of reaching and stopping at a fixed
interval when its entire ancestry has been preselected. -/

variable {d i j k n : ℕ} {β : Type*} {δ : ℝ} {l : Space d → β → ℝ}

def pathIndex (i j k : ℕ) := j / 2^(i-k)
@[simp] theorem path_self (i j : ℕ) : pathIndex i j i = j := by simp [pathIndex]
@[simp] theorem path_zero (i j : ℕ) : pathIndex i j 0 = ancestor i j := by simp [pathIndex, ancestor]
@[simp] theorem path_parent (i j : ℕ) : pathIndex (i+1) j i = j/2 := by simp [pathIndex]

theorem path_path (hi : i ≤ n) (hk : k ≤ i) (j : ℕ) :
    pathIndex i (pathIndex n j i) k = pathIndex n j k := by
  unfold pathIndex
  rw [Nat.div_div_eq_div_mul, ← pow_add, show n-i+(i-k) = n-k by omega]

theorem ancestor_path (hi : i ≤ n) (j : ℕ) :
    ancestor i (pathIndex n j i) = ancestor n j := by
  simpa only [path_zero] using path_path hi (Nat.zero_le i) j

theorem ancestor_parent (i j : ℕ) : ancestor (i+1) j = ancestor i (j/2) := by
  simpa only [path_parent] using (ancestor_path (Nat.le_succ i) j).symm

theorem interval_even (j : ℕ) : (2*j)/2 = j := by omega
theorem interval_odd (j : ℕ) : (2*j+1)/2 = j := by omega

def reach (l : Space d → β → ℝ) (δ : ℝ) (p : Pair d) (i j : ℕ) (v : β) :=
  ∏ k ∈ Finset.range i, pass l δ p k (pathIndex i j k) v

def stopMass (l : Space d → β → ℝ) (δ : ℝ) (p : Pair d) (i j : ℕ) (v : β) :=
  reach l δ p i j v * (1-pass l δ p i j v)

theorem reach_nonneg (l : Space d → β → ℝ) (δ : ℝ) (p : Pair d) (i j : ℕ) (v : β) :
    0 ≤ reach l δ p i j v := Finset.prod_nonneg fun _ _ => pass_nonneg _ _ _ _ _ _

theorem reach_le_one (l : Space d → β → ℝ) (δ : ℝ) (p : Pair d) (i j : ℕ) (v : β) :
    reach l δ p i j v ≤ 1 :=
  Finset.prod_le_one₀ (fun _ _ => pass_nonneg _ _ _ _ _ _) (fun _ _ => pass_le_one _ _ _ _ _ _)

theorem reach_initial (l : Space d → β → ℝ) (δ : ℝ) (p : Pair d) (j : ℕ) (v : β) :
    reach l δ p 0 j v = 1 := by simp [reach]

theorem reach_succ (l : Space d → β → ℝ) (δ : ℝ) (p : Pair d) (i j : ℕ) (v : β) :
    reach l δ p (i+1) j v = reach l δ p i (j/2) v * pass l δ p i (j/2) v := by
  rw [reach, Finset.prod_range_succ, path_parent, reach]
  refine congrArg (fun r => r * pass l δ p i (j/2) v) (Finset.prod_congr rfl (fun k hk => ?_))
  rw [← path_parent i j, path_path (Nat.le_succ i) (Finset.mem_range.mp hk).le]

theorem reach_succ_le (l : Space d → β → ℝ) (δ : ℝ) (p : Pair d) (i j : ℕ) (v : β) :
    reach l δ p (i+1) j v ≤ pass l δ p i (j/2) v := by
  rw [reach_succ]
  exact mul_le_of_le_one_left (pass_nonneg _ _ _ _ _ _) (reach_le_one _ _ _ _ _ _)

theorem reach_last (l : Space d → β → ℝ) (δ : ℝ) (p : Pair d) (j : ℕ) (v : β) :
    reach l δ p (lastLevel d+1) j v = 0 := by
  rw [reach_succ, pass_forced _ _ _ le_rfl, mul_zero]

theorem stopMass_nonneg (l : Space d → β → ℝ) (δ : ℝ) (p : Pair d) (i j : ℕ) (v : β) :
    0 ≤ stopMass l δ p i j v :=
  mul_nonneg (reach_nonneg _ _ _ _ _ _) (sub_nonneg.mpr (pass_le_one _ _ _ _ _ _))

theorem stopMass_le_reach (l : Space d → β → ℝ) (δ : ℝ) (p : Pair d) (i j : ℕ) (v : β) :
    stopMass l δ p i j v ≤ reach l δ p i j v :=
  mul_le_of_le_one_right (reach_nonneg _ _ _ _ _ _) (sub_le_self _ (pass_nonneg _ _ _ _ _ _))

theorem stopMass_le_one (l : Space d → β → ℝ) (δ : ℝ) (p : Pair d) (i j : ℕ) (v : β) :
    stopMass l δ p i j v ≤ 1 :=
  (stopMass_le_reach _ _ _ _ _ _).trans (reach_le_one _ _ _ _ _ _)

theorem reach_measurable [MeasurableSpace β] (hl : Measurable (Function.uncurry l))
    (δ : ℝ) (i j : ℕ) :
    Measurable (fun x : Pair d × β => reach l δ x.1 i j x.2) :=
  Finset.measurable_fun_prod _ fun k _ => pass_measurable hl _ k _

theorem stopMass_measurable [MeasurableSpace β] (hl : Measurable (Function.uncurry l))
    (δ : ℝ) (i j : ℕ) :
    Measurable (fun x : Pair d × β => stopMass l δ x.1 i j x.2) :=
  (reach_measurable hl δ i j).mul (measurable_const.sub (pass_measurable hl δ i j))

def stopLog (l : Space d → β → ℝ) (δ : ℝ) (p : Pair d) (i j : ℕ) (v : β) :=
  stopMass l δ p i j v * freshLog l δ p i j v

def potential (l l₀ : Space d → β → ℝ) (δ : ℝ) (p : Pair d) (i j : ℕ) (v : β) :=
  reach l δ p i j v * bound i (arcSlope l₀ δ p i j v)

namespace Regular
variable [MeasurableSpace β] {ν : Measure β} {l₀ : Space d → β → ℝ} {ξ : ℝ} {p : Pair d}
  (H : Regular ν l l₀ δ ξ)
include H

theorem potential_step (hd : 0 < d) (hξ : ξ ≤ tol d δ) (hp : inside p)
    (hi : i ≤ lastLevel d) (j : ℕ) (v : β) :
    potential l l₀ δ p i j v ≤ stopLog l δ p i j v +
      (potential l l₀ δ p (i+1) (2*j) v + potential l l₀ δ p (i+1) (2*j+1) v)/2 + loss i := by
  have hs := mul_le_mul_of_nonneg_left (H.step_bound hd hξ hp hi j v)
    (reach_nonneg l δ p i j v)
  have hl := mul_le_of_le_one_left (loss_pos i).le (reach_le_one l δ p i j v)
  simp only [potential, stopLog, stopMass, reach_succ, interval_even, interval_odd]
  linarith

end Regular
end GaussianTilts.Local
