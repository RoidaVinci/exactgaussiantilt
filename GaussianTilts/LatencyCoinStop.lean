module

public import GaussianTilts.LatencyCoinPaths

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Latency.Coin

open Paper.BlockCoin
variable {n : ℕ}

theorem stop_measurable (n b : ℕ) : MeasurableSet (stop n b) := by
  have h : MeasurableSet {x | ∀ i < b, i+1 < ones x (n*(i+1))} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
      measurableSet_lt measurable_const (ones_measurable _)
  exact (measurableSet_le (ones_measurable _) measurable_const).inter h

theorem win_measurable (n b : ℕ) (a : ℕ → unitInterval) : MeasurableSet (win n a b) :=
  ((stop_measurable n b).inter (measurableSet_lt measurable_const (ones_measurable _))).prod
    measurableSet_Iic

theorem stop_disjoint (n : ℕ) : Pairwise (fun i j => Disjoint (stop n i) (stop n j)) := by
  have h {i j : ℕ} (hij : i < j) : Disjoint (stop n i) (stop n j) :=
    Set.disjoint_left.mpr fun _ hx hy => (hy.2 _ hij).not_ge hx.1
  exact fun _ _ hij => (lt_or_gt_of_ne hij).elim (fun h' => h h') fun h' => (h h').symm

theorem continuation (n : ℕ) (x : Tape) (k : ℕ) (hk : 64 ≤ k) (h : ∀ b < k, x ∉ stop n b) :
    k ≤ 2 * ones x (n*k) := by
  have ha (i : ℕ) (hi : i < k) : i+1 < ones x (n*(i+1)) := by
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      exact lt_of_not_ge fun he => h i hi ⟨he,fun j hj => ih _ hj (hj.trans hi)⟩
  have := ha (k-1) (by omega)
  rw [Nat.sub_add_cancel (show 1 ≤ k by omega)] at this
  omega

theorem positive_stop {x : Tape} {b : ℕ} (hx : x ∈ stop n b) (hp : 0 < ones x (n*(b+1))) :
    ones x (n*(b+1)) = b+1 := by
  refine le_antisymm hx.1 ?_
  cases b with
  | zero => exact hp
  | succ b =>
    exact (hx.2 b (by omega)).trans_le
      (ones_mono x (Nat.mul_le_mul_left n (Nat.le_succ _)))

theorem positive_event (hn : 0 < n) (b : ℕ) :
    stop n b ∩ {x | 0 < ones x (n*(b+1))} = escape n n b := by
  ext x
  have hs : n+n*b = n*(b+1) := by ring
  simp only [Set.mem_inter_iff,Set.mem_ofPred_eq,escape,hs]
  constructor
  · rintro ⟨hx,hp⟩
    refine ⟨positive_stop hx hp,fun i hi => ?_⟩
    by_cases ht : i < n
    · omega
    have hi' : i/n < b+1 := (Nat.div_lt_iff_lt_mul hn).mpr (by rw [mul_comm];exact hi)
    have hk : 1 ≤ i/n := (Nat.le_div_iff_mul_le hn).mpr (by omega)
    have h₁ := hx.2 (i/n-1) (by omega)
    rw [Nat.sub_add_cancel hk] at h₁
    have h₂ := h₁.trans_le (ones_mono x (Nat.mul_div_le i n))
    have h₃ := (Nat.div_lt_iff_lt_mul hn).mp h₂
    rwa [add_comm n,← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (show 1 ≤ ones x i by omega),mul_comm]
  · rintro ⟨he,h⟩
    refine ⟨⟨he.le,fun i hi => ?_⟩,by omega⟩
    have h₁ := h (n*(i+1)) (Nat.mul_lt_mul_of_pos_left (by omega) hn)
    have h₂ : i+1 < ones x (n*(i+1))-1+1 := by
      apply (Nat.mul_lt_mul_left hn).mp
      rw [Nat.mul_succ n (ones x (n*(i+1))-1),add_comm _ n]
      exact h₁
    omega

theorem stop_zero (n : ℕ) : stop n 0 = {x | ones x n ≤ 1} := by
  ext
  simp [stop]

theorem stop_succ (hn : 0 < n) (m : ℕ) : stop n (m+1) = escape n n (m+1) := by
  rw [← positive_event hn]
  refine (Set.inter_eq_left.mpr ?_).symm
  intro x hx
  exact ((show 0 < m+1 by omega).trans (hx.2 m (by omega))).trans_le
    (ones_mono x (Nat.mul_le_mul_left n (Nat.le_succ _)))

end GaussianTilts.Latency.Coin
