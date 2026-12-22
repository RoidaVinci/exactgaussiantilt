module

public import GaussianTilts.Additional
public import GaussianTilts.Basic

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Latency.Coin

open Paper.BlockCoin

def tail (x : Tape) : Tape := fun i => x (i+1)

theorem ones_measurable (m : ℕ) : Measurable (fun x => ones x m) :=
  Finset.measurable_sum _ (f := fun i (x : Tape) => (x i).toNat)
    fun i _ => (measurable_of_countable Bool.toNat).comp (measurable_pi_apply i)

@[simp] theorem ones_zero (x : Tape) : ones x 0 = 0 := by simp [ones]

theorem ones_head (x : Tape) (m : ℕ) :
    ones x (m+1) = (x 0).toNat + ones (tail x) m := by
  rw [ones,Finset.sum_range_succ',add_comm]
  rfl

theorem ones_mono (x : Tape) : Monotone (ones x) :=
  fun _ _ h => Finset.sum_le_sum_of_subset (Finset.range_mono h)

def finish (n u m : ℕ) : Set Tape :=
  {x | ones x (u+n*m) = m ∧ ∀ i < u+n*m, i < u+n * ones x i}

/-- The first one in the initial batch does not create any further work. -/
def escape (n u m : ℕ) : Set Tape :=
  {x | ones x (u+n*m) = m+1 ∧ ∀ i < u+n*m, i < u+n * (ones x i - 1)}

theorem finish_measurable (n u m : ℕ) : MeasurableSet (finish n u m) := by
  have h : MeasurableSet {x | ∀ i < u+n*m, i < u+n * ones x i} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
      measurableSet_lt measurable_const (measurable_const.add
        (measurable_const.mul (ones_measurable i)))
  exact (measurableSet_eq_fun (ones_measurable _) measurable_const).inter h

theorem escape_measurable (n u m : ℕ) : MeasurableSet (escape n u m) := by
  have h : MeasurableSet {x | ∀ i < u+n*m, i < u+n * (ones x i - 1)} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
      measurableSet_lt measurable_const (measurable_const.add
        (measurable_const.mul ((ones_measurable i).sub measurable_const)))
  exact (measurableSet_eq_fun (ones_measurable _) measurable_const).inter h

theorem finish_disjoint {n : ℕ} (hn : 0 < n) (u : ℕ) :
    Pairwise (fun i j => Disjoint (finish n u i) (finish n u j)) := by
  have h {i j : ℕ} (hij : i < j) : Disjoint (finish n u i) (finish n u j) := by
    refine Set.disjoint_left.mpr fun x hx hy => ?_
    have he := hy.2 _ (Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hij hn) u)
    rw [hx.1] at he
    exact lt_irrefl _ he
  intro i j hij
  exact (lt_or_gt_of_ne hij).elim (fun h' => h h') fun h' => (h h').symm

@[simp] theorem finish_empty (n : ℕ) : finish n 0 0 = univ := by
  ext x
  simp [finish]

theorem finish_empty_succ {n : ℕ} (hn : 0 < n) (m : ℕ) : finish n 0 (m+1) = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun x hx => ?_
  have h := hx.2 0 (by positivity)
  simp at h

@[simp] theorem escape_empty (n m : ℕ) : escape n 0 m = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun x hx => ?_
  by_cases h : 0+n*m = 0
  · have he := hx.1
    simp [h] at he
  · have he := hx.2 0 (Nat.pos_of_ne_zero h)
    simp at he

theorem all_succ (k : ℕ) (P : ℕ → Prop) :
    (∀ i < k+1, P i) ↔ P 0 ∧ ∀ i < k, P (i+1) := by
  constructor
  · exact fun h => ⟨h 0 (by omega), fun i hi => h (i+1) (by omega)⟩
  · rintro ⟨h0,h⟩ (_|i) hi
    · exact h0
    · exact h i (by omega)

theorem finish_false {x : Tape} (hx : x 0 = false) (n u m : ℕ) :
    x ∈ finish n (u+1) m ↔ tail x ∈ finish n u m := by
  simp only [finish,Set.mem_ofPred_eq,show u+1+n*m = u+n*m+1 by omega,all_succ,
    ones_head,ones_zero,hx,Bool.toNat_false,Nat.zero_add]
  constructor
  · rintro ⟨he,_,h⟩
    exact ⟨he,fun i hi => by have := h i hi; omega⟩
  · rintro ⟨he,h⟩
    exact ⟨he,by omega,fun i hi => by have := h i hi; omega⟩

theorem finish_true {x : Tape} (hx : x 0 = true) (n u m : ℕ) :
    x ∈ finish n (u+1) (m+1) ↔ tail x ∈ finish n (u+n) m := by
  simp only [finish,Set.mem_ofPred_eq,show u+1+n*(m+1) = u+n+n*m+1 by ring,all_succ,
    ones_head,ones_zero,hx,Bool.toNat_true]
  simp only [mul_add,mul_one]
  constructor
  · rintro ⟨he,_,h⟩
    exact ⟨by omega,fun i hi => by have := h i hi; omega⟩
  · rintro ⟨he,h⟩
    exact ⟨by omega,by omega,fun i hi => by have := h i hi; omega⟩

theorem finish_true_zero {x : Tape} (hx : x 0 = true) (n u : ℕ) :
    x ∉ finish n (u+1) 0 := by
  intro h
  have he := h.1
  simp [ones_head,hx] at he

theorem escape_false {x : Tape} (hx : x 0 = false) (n u m : ℕ) :
    x ∈ escape n (u+1) m ↔ tail x ∈ escape n u m := by
  simp only [escape,Set.mem_ofPred_eq,show u+1+n*m = u+n*m+1 by omega,all_succ,
    ones_head,ones_zero,hx,Bool.toNat_false,Nat.zero_add]
  constructor
  · rintro ⟨he,_,h⟩
    exact ⟨he,fun i hi => by have := h i hi; omega⟩
  · rintro ⟨he,h⟩
    exact ⟨he,by omega,fun i hi => by have := h i hi; omega⟩

theorem escape_true {x : Tape} (hx : x 0 = true) (n u m : ℕ) :
    x ∈ escape n (u+1) m ↔ tail x ∈ finish n u m := by
  simp only [escape,finish,Set.mem_ofPred_eq,show u+1+n*m = u+n*m+1 by omega,all_succ,
    ones_head,ones_zero,hx,Bool.toNat_true, Nat.one_add,Nat.succ_sub_one]
  constructor
  · rintro ⟨he,_,h⟩
    exact ⟨by omega,fun i hi => by have := h i hi; omega⟩
  · rintro ⟨he,h⟩
    exact ⟨by omega,by omega,fun i hi => by have := h i hi; omega⟩

end GaussianTilts.Latency.Coin
