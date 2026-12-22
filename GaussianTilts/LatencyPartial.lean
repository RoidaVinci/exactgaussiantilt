module

public import GaussianTilts.LatencyScales

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Latency.Bounded

/-! The unobserved finite-horizon means used in the proof. -/

structure Rare (b : ℝ) (p : ℕ → ℝ) : Prop where
  large : 1000000000000 ≤ b
  nonneg : ∀ j, 0 ≤ p j
  bound : ∀ j, p j ≤ exp (-exponent b j)

def totalMass (p : ℕ → ℝ) (i : ℕ) := ∑ j ∈ Finset.range i, p j
def F (p : ℕ → ℝ) (i : ℕ) := 1/(1-totalMass p i)
def increment (p : ℕ → ℝ) (i : ℕ) := F p (i+1) - F p i

namespace Rare
variable {p : ℕ → ℝ} {b : ℝ} (h : Rare b p)
include h

theorem small (j : ℕ) : p j ≤ 1/(100*(blocks j:ℝ)) :=
  (h.bound j).trans (factory_small h.large j)
theorem geometric (j : ℕ) : p j ≤ chance j / 4 :=
  (h.bound j).trans (exp_small h.large j)
theorem summable : Summable p :=
  Summable.of_nonneg_of_le h.nonneg h.geometric (chance_sum.summable.div_const 4)
theorem sum_le : ∑' j, p j ≤ 1/4 :=
  (h.summable.tsum_le_tsum h.geometric (chance_sum.summable.div_const 4)).trans_eq
    (by rw [tsum_div_const, chance_sum.tsum_eq])
theorem partial_le (i : ℕ) : totalMass p i ≤ 1/4 :=
  (h.summable.sum_le_tsum _ (fun j _ => h.nonneg j)).trans h.sum_le
theorem partial_nonneg (i : ℕ) : 0 ≤ totalMass p i :=
  Finset.sum_nonneg (fun j _ => h.nonneg j)
theorem room (i : ℕ) : 0 < 1-totalMass p i := by linarith [h.partial_le i]
theorem F_ge (i : ℕ) : 1 ≤ F p i :=
  (le_div_iff₀ (h.room i)).mpr (by linarith [h.partial_nonneg i])
theorem F_le (i : ℕ) : F p i ≤ 2 :=
  (div_le_iff₀ (h.room i)).mpr (by linarith [h.partial_le i])

omit h in
@[simp] theorem F_zero (p : ℕ → ℝ) : F p 0 = 1 := by simp [F,totalMass]

theorem increment_eq (j : ℕ) : increment p j = p j * F p j * F p (j+1) := by
  have e : totalMass p (j+1) = totalMass p j + p j := Finset.sum_range_succ _ _
  have u := h.room j
  have v := h.room (j+1)
  unfold increment F
  field_simp
  linarith

theorem increment_nonneg (j : ℕ) : 0 ≤ increment p j := by
  rw [h.increment_eq]
  exact mul_nonneg (mul_nonneg (h.nonneg j) (by linarith [h.F_ge j]))
    (by linarith [h.F_ge (j+1)])

omit h in
theorem telescoping (i : ℕ) : ∑ j ∈ Finset.range i, increment p j = F p i - 1 := by
  induction i with
  | zero => simp
  | succ i ih => rw [Finset.sum_range_succ, ih,increment]; ring

theorem increment_sum : HasSum (increment p) (1/(1-∑' j, p j) - 1) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg h.increment_nonneg]
  simp_rw [telescoping (p:=p)]
  have e : Tendsto (totalMass p) atTop (𝓝 (∑' j, p j)) := h.summable.hasSum.tendsto_sum_nat
  have r : 1 - (∑' j, p j) ≠ 0 := by linarith [h.sum_le]
  exact (tendsto_const_nhds.div (tendsto_const_nhds.sub e) r).sub_const _

theorem amplified (j : ℕ) :
    ticket j * (factor j * (p j * (F p j / 2)) / (1-2*(p j * (F p j / 2))) *
        (F p j / 2)) = increment p j := by
  have e : totalMass p (j+1) = totalMass p j + p j := Finset.sum_range_succ _ _
  have u := h.room j
  have v := h.room (j+1)
  have e' : 1-2*(p j * (F p j / 2)) = (1-totalMass p (j+1))/(1-totalMass p j) := by
    unfold F
    field_simp
    linarith
  rw [e',h.increment_eq]
  unfold F
  field_simp
  linear_combination (p j) * factor_ticket j

end Rare

end GaussianTilts.Latency.Bounded
