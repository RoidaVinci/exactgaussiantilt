module

public import GaussianTilts.LatencyCoinSeries

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts

namespace Latency.Coin
open Paper.BlockCoin

variable {n : ℕ} (μ : Measure Bool) [IsProbabilityMeasure μ]

theorem initial_stop (hn : 0 < n) :
    (tosses μ).real (stop n 0) = B μ n n 0 + E μ n n 0 := by
  have hz : finish n n 0 = {x | ones x n = 0} := by
    ext x
    simp only [finish,Set.mem_ofPred_eq,mul_zero,add_zero]
    exact and_iff_left (fun i hi => by omega)
  have h : stop n 0 = finish n n 0 ∪ escape n n 0 := by
    rw [hz,← positive_event hn,stop_zero]
    ext x
    simp only [Set.mem_ofPred_eq,Set.mem_union,Set.mem_inter_iff,mul_one,zero_add]
    omega
  have hd : Disjoint (finish n n 0) (escape n n 0) := by
    rw [hz,← positive_event hn]
    exact Set.disjoint_left.mpr fun x hx hy => by
      have h' := hy.2
      simp [show ones x n = 0 from hx] at h'
  rw [h,measureReal_union hd (escape_measurable _ _ _)]
  rfl

theorem stop_total (hn : 0 < n) (hp : n * μ.real {true} < 1) :
    HasSum (fun m => (tosses μ).real (stop n m)) 1 := by
  have he := (hasSum_nat_add_iff' 1).mpr (E_total μ hn hp n)
  apply (hasSum_nat_add_iff' 1).mp
  simp only [Finset.range_one,Finset.sum_singleton,initial_stop μ hn] at he ⊢
  rw [B_formula μ hn]
  simp only [words_zero,pow_zero,mul_one,one_mul,mul_zero,add_zero]
  rw [show 1 - ((1-μ.real {true})^n + E μ n n 0) =
    1 - (1-μ.real {true})^n - E μ n n 0 by ring]
  exact he.congr_fun fun m => by rw [stop_succ hn];rfl

theorem win_mass (hn : 0 < n) (a : ℕ → unitInterval) (m : ℕ) :
    ((tosses μ).prod volume).real (win n a m) = (a m : ℝ) * E μ n n m := by
  rw [win,measureReal_prod_prod,positive_event hn,
    measureReal_def (volume : Measure unitInterval),unitInterval.volume_Iic,
    ENNReal.toReal_ofReal (a m).property.1,mul_comm]
  rfl

end Latency.Coin

namespace Paper
open Latency.Coin

/-- The block rule has the required exact response. Its continuation
condition in fact holds already after one completed block. -/
theorem lemma27 : CoinClaim := by
  intro A hA n
  have h₁ : 10^5 * A ≤ (n:ℝ) := Nat.le_ceil _
  have hn : 16 ≤ n := by
    exact_mod_cast (show (16:ℝ) ≤ n by linarith)
  have hn' : 0 < n := by omega
  have hA' : 0 ≤ A := by linarith
  let a : ℕ → unitInterval := fun m => ⟨Latency.Coin.rate n A m,rate_range hn hA' (by linarith) m⟩
  refine ⟨a,fun m => ⟨stop_measurable n m, win_measurable n m a⟩,
    stop_disjoint n,continuation n,?_⟩
  intro μ _ hp
  have hs : (n:ℝ)*μ.real {true} < 1 := by
    rw [le_div_iff₀ (by positivity)] at hp
    linarith
  have hp' : μ.real {true} < 1/2 := by
    have hn'' : (16:ℝ) ≤ n := by exact_mod_cast hn
    linarith [mul_le_mul_of_nonneg_right hn'' (measureReal_nonneg (μ := μ) (s := {true}))]
  refine ⟨stop_total μ hn' hs,?_⟩
  exact (success_total μ hn hp' hs hA').congr_fun fun m => win_mass μ hn' a m

end Paper

end GaussianTilts
