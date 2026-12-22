module

public import GaussianTilts.LatencyCoinLaw

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Latency.Coin

/-! Extinction needs only a scalar contraction. The decrement of the
extinction probability per additional job is iteratively bounded by
(np)^j, uniformly over the initial queue length. -/

variable (μ : Measure Bool) [IsProbabilityMeasure μ] {n : ℕ}

def extinct (n u : ℕ) := (tosses μ).real (⋃ m, finish n u m)

theorem B_sum (hn : 0 < n) (u : ℕ) : HasSum (B μ n u) (extinct μ n u) := by
  have he := measure_iUnion (μ := tosses μ) (finish_disjoint hn u) (finish_measurable n u)
  rw [extinct,measureReal_def,he,ENNReal.tsum_toReal_eq fun _ => measure_ne_top _ _]
  exact ENNReal.hasSum_toReal (he.symm.trans_ne (measure_ne_top _ _))

theorem extinct_zero (n : ℕ) : extinct μ n 0 = 1 := by
  have he : (⋃ m, finish n 0 m) = univ := Set.eq_univ_of_forall fun x =>
    Set.mem_iUnion.mpr ⟨0,by simp⟩
  rw [extinct,he,probReal_univ]

theorem extinct_step (hn : 0 < n) (u : ℕ) :
    extinct μ n (u+1) = (1-μ.real {true}) * extinct μ n u + μ.real {true} * extinct μ n (u+n) := by
  have h₁ := (hasSum_nat_add_iff' 1).mpr (B_sum μ hn u)
  have h₂ := (hasSum_nat_add_iff' 1).mpr (B_sum μ hn (u+1))
  have h₃ := (h₁.mul_left (1-μ.real {true})).add ((B_sum μ hn (u+n)).mul_left (μ.real {true}))
  have he := h₂.unique (h₃.congr_fun fun i => B_step μ n u i)
  simp only [Finset.range_one,Finset.sum_singleton,B_zero_step] at he
  linarith

theorem extinct_decrease (hn : 0 < n) (j u : ℕ) :
    extinct μ n u - extinct μ n (u+1) ≤ (n * μ.real {true})^j := by
  induction j generalizing u with
  | zero =>
    rw [pow_zero]
    exact (sub_le_self _ measureReal_nonneg).trans measureReal_le_one
  | succ j ih =>
    have h := Finset.sum_le_sum (s := Finset.range n) fun i _ => ih (u+i)
    simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at h
    have he := Finset.sum_range_sub' (fun i => extinct μ n (u+i)) n
    simp only [Nat.add_zero,← Nat.add_assoc] at he
    rw [he] at h
    rw [extinct_step μ hn u,pow_succ]
    linarith [mul_le_mul_of_nonneg_left h (measureReal_nonneg (μ := μ) (s := {true}))]

theorem extinct_one (hn : 0 < n) (hp : n * μ.real {true} < 1) (u : ℕ) :
    extinct μ n u = 1 := by
  induction u with
  | zero => exact extinct_zero μ n
  | succ u ih =>
    have h : extinct μ n u - extinct μ n (u+1) ≤ 0 :=
      le_of_tendsto_of_tendsto' tendsto_const_nhds
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hp)
        (fun j => extinct_decrease μ hn j u)
    exact le_antisymm measureReal_le_one (by linarith)

theorem B_total (hn : 0 < n) (hp : n * μ.real {true} < 1) (u : ℕ) :
    HasSum (B μ n u) 1 := extinct_one μ hn hp u ▸ B_sum μ hn u

theorem E_total (hn : 0 < n) (hp : n * μ.real {true} < 1) (u : ℕ) :
    HasSum (E μ n u) (1 - (1-μ.real {true})^u) := by
  induction u with
  | zero =>
    have he : E μ n 0 = fun _ => 0 := by ext; simp [E]
    rw [he,pow_zero,sub_self]
    exact hasSum_zero
  | succ u ih =>
    have h := (ih.mul_left (1-μ.real {true})).add ((B_total μ hn hp u).mul_left (μ.real {true}))
    rw [show 1 - (1-μ.real {true})^(u+1) =
        (1-μ.real {true}) * (1 - (1-μ.real {true})^u) + μ.real {true} * 1 by ring]
    exact h.congr_fun fun m => E_step μ n u m

end GaussianTilts.Latency.Coin
