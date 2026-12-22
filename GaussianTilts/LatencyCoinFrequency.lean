module

public import GaussianTilts.LatencyCoinLaw
public import GaussianTilts.LatencyCoinRates

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Latency.Coin

variable (μ : Measure Bool) [IsProbabilityMeasure μ] {n : ℕ}

theorem B_formula (hn : 0 < n) (u m : ℕ) :
    B μ n u m =
      words n u m * μ.real {true}^m * (1-μ.real {true})^(u+(n-1)*m) := by
  induction m generalizing u with
  | zero =>
    induction u with
    | zero => simp [B]
    | succ u ih =>
      rw [B_zero_step,ih]
      simp [pow_succ,mul_comm]
  | succ m ih =>
    induction u with
    | zero => simp [B,finish_empty_succ hn,empty_succ hn]
    | succ u hu =>
      rw [B_step,hu,ih,words_step hn,
        show u+1+(n-1)*(m+1) = (u+(n-1)*(m+1))+1 by omega,
        show u+n+(n-1)*m = (u+(n-1)*(m+1))+1 by rw [Nat.mul_succ]; omega,
        pow_succ (1 - μ.real {true}),pow_succ (μ.real {true})]
      ring

theorem E_formula (hn : 0 < n) (u m : ℕ) :
    E μ n (u+1) m =
      (∑ i ∈ Finset.range (u+1), words n i m) * μ.real {true}^(m+1) *
        (1-μ.real {true})^(u+(n-1)*m) := by
  induction u with
  | zero =>
    rw [E_step,B_formula μ hn,show E μ n 0 m = 0 by simp [E]]
    simp only [Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty,zero_add,pow_succ (μ.real {true})]
    ring
  | succ u ih =>
    rw [E_step,ih,B_formula μ hn,Finset.sum_range_succ _ (u+1),
      show u+1+(n-1)*m = (u+(n-1)*m)+1 by omega,
      pow_succ (1-μ.real {true}),pow_succ (μ.real {true})]
    ring

theorem E_diagonal (hn : 0 < n) (m : ℕ) :
    E μ n n m = capacity n m * μ.real {true}^(m+1) * (1-μ.real {true})^((n-1)*(m+1)) := by
  have h := E_formula μ hn (n-1) m
  rw [Nat.sub_add_cancel hn,show n-1+(n-1)*m = (n-1)*(m+1) by ring] at h
  exact h

end GaussianTilts.Latency.Coin
