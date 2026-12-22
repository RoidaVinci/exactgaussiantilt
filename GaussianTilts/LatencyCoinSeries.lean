module

public import GaussianTilts.LatencyCoinFrequency
public import GaussianTilts.LatencyCoinExtinction

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Latency.Coin

/-! The requested probability is a sum of powers of the odds p/(1-p).
Row i represents the (i+1)st power using n(i+1) initial jobs. Summing
instead by the column m charges each term to an actual return time. -/

variable (μ : Measure Bool) [IsProbabilityMeasure μ] {n : ℕ} {A : ℝ}

def odds := μ.real {true} / (1-μ.real {true})

def entry (n : ℕ) (A : ℝ) (ij : ℕ × ℕ) :=
  if ij.1 ≤ ij.2 then
    A * odds μ ^ (ij.1+1) * B μ n (n*(ij.1+1)) (ij.2-ij.1)
  else 0

theorem row (hn : 0 < n) (hp : n * μ.real {true} < 1) (A : ℝ) (i : ℕ) :
    HasSum (fun m => entry μ n A (i,m)) (A * odds μ ^ (i+1)) := by
  apply (hasSum_nat_add_iff' i).mp
  have hz : (∑ j ∈ Finset.range i, entry μ n A (i,j)) = 0 := by
    exact Finset.sum_eq_zero fun j hj => ite_eq_right (not_le.mpr (Finset.mem_range.mp hj))
  rw [hz,sub_zero]
  have h := (B_total μ hn hp (n*(i+1))).mul_left (A * odds μ ^ (i+1))
  rw [mul_one] at h
  exact h.congr_fun fun m => by simp [entry]

omit [IsProbabilityMeasure μ] in
theorem row_total (hp : μ.real {true} < 1/2) (A : ℝ) :
    HasSum (fun i : ℕ => A * odds μ ^ (i+1)) (A*μ.real {true}/(1-2*μ.real {true})) := by
  have hq : 0 < 1-μ.real {true} := by linarith
  have hr : 0 ≤ odds μ := div_nonneg measureReal_nonneg hq.le
  have hs : odds μ < 1 := (div_lt_one hq).mpr (by linarith)
  have h := (hasSum_geometric_of_lt_one hr hs).mul_left (A * odds μ)
  have he : A*μ.real {true}/(1-2*μ.real {true}) = A * odds μ * (1-odds μ)⁻¹ := by
    unfold odds
    have : 0 < 1-2*μ.real {true} := by linarith
    field_simp
    ring
  rw [he]
  exact h.congr_fun fun i => by rw [pow_succ]; ring

theorem entry_value (hn : 0 < n) (hp : μ.real {true} < 1/2)
    (A : ℝ) {i m : ℕ} (hi : i ≤ m) :
    entry μ n A (i,m) =
      A * term n m i * μ.real {true}^(m+1) * (1-μ.real {true})^((n-1)*(m+1)) := by
  have hq : 0 < 1-μ.real {true} := by linarith
  have he : n*(i+1)+(n-1)*(m-i) = (i+1)+(n-1)*(m+1) := by
    rw [show n*(i+1) = (i+1)+(n-1)*(i+1) by
      rw [add_comm (i+1) ((n-1)*(i+1)),← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_one_add_one hn.ne']]
    rw [add_assoc,← Nat.mul_add,show i+1+(m-i) = m+1 by omega]
  have he' : μ.real {true}^(m+1) = μ.real {true}^(i+1) * μ.real {true}^(m-i) := by
    rw [← pow_add,show i+1+(m-i) = m+1 by omega]
  rw [entry,ite_eq_left hi,B_formula μ hn,he,pow_add,he',odds,div_pow,term]
  field_simp
  ring

theorem column (hn : 16 ≤ n) (hp : μ.real {true} < 1/2) (A : ℝ) (m : ℕ) :
    HasSum (fun i => entry μ n A (i,m)) (rate n A m * E μ n n m) := by
  have hn' : 0 < n := by omega
  have h : HasSum (fun i => entry μ n A (i,m))
      (∑ i ∈ Finset.range (m+1), entry μ n A (i,m)) := by
    refine hasSum_sum_of_ne_finset_zero fun i hi => ?_
    exact ite_eq_right (not_le.mpr (by simp at hi; omega))
  have he : (∑ i ∈ Finset.range (m+1), entry μ n A (i,m)) =
        rate n A m * E μ n n m := by
    rw [E_diagonal μ hn',← mul_assoc,← mul_assoc,rate_capacity hn,request,
      Finset.sum_mul,Finset.sum_mul]
    exact Finset.sum_congr rfl fun i hi =>
      entry_value μ hn' hp A (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
  rwa [← he]

theorem success_total (hn : 16 ≤ n) (hp : μ.real {true} < 1/2)
    (hs : n * μ.real {true} < 1) (hA : 0 ≤ A) :
    HasSum (fun m => rate n A m * E μ n n m) (A*μ.real {true}/(1-2*μ.real {true})) := by
  have ho : 0 ≤ odds μ := div_nonneg measureReal_nonneg (by linarith)
  have hnn : 0 ≤ entry μ n A := by
    intro ij
    simp only [entry,Pi.zero_apply]
    split
    · exact mul_nonneg (by positivity) measureReal_nonneg
    · exact le_rfl
  have hr := row μ (show 0 < n by omega) hs A
  have hsum := row_total μ hp A
  have he (i : ℕ) : ∑' m, entry μ n A (i,m) = A * odds μ ^ (i+1) := (hr i).tsum_eq
  have htot : Summable (entry μ n A) := by
    refine (summable_prod_of_nonneg hnn).mpr ⟨fun i => (hr i).summable,?_⟩
    simp_rw [he]
    exact hsum.summable
  have hout : HasSum (entry μ n A) (A*μ.real {true}/(1-2*μ.real {true})) := by
    refine htot.hasSum_iff.mpr ?_
    rw [htot.tsum_prod]
    simp_rw [he]
    exact hsum.tsum_eq
  exact ((Equiv.prodComm ℕ ℕ).hasSum_iff.mpr hout).prod_fiberwise (column μ hn hp A)

end GaussianTilts.Latency.Coin
