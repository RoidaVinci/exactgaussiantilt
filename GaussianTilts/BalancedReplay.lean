module
public import GaussianTilts.BalancedScan

@[expose] public section

/-! A marked row is generated once and reused. The control bit records whether all its predecessors passed. -/

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal BigOperators
noncomputable section
namespace GaussianTilts.Paper.Balanced.Wrapper

open Arc

variable {d : ℕ} {f : E d → ℝ}

open Classical Finset

def marked (k : ℕ) : Skip := fun i => decide (i = k)

def save (k : ℕ) (v : Row k) : Cache := Function.update 0 k v

theorem save_meas (k : ℕ) : Measurable (save k) := by
  apply Measurable.of_eval
  intro i
  by_cases h : i = k
  · subst i
    simp [save]; exact measurable_id
  · simp [save,Function.update_of_ne h]

def prepare (k : ℕ) (b : Bool) (p : Branch d k × Row k) : Machine d :=
  (restored p.1.1.1 k (selectSign _ (tilt k b) p.2 p.1.2) p.1.1.2,save k p.2)

theorem prepare_meas (k : ℕ) (b : Bool) : Measurable (prepare (d := d) k b) := by
  let choose := fun p : Branch d k × Row k => selectSign (halfCount fast k) (tilt k b)
    p.2 p.1.2
  have hm : Measurable choose := (selectSign_meas (halfCount fast k) (tilt k b)).comp
    (measurable_snd.prodMk measurable_fst.snd)
  let v := fun p : Branch d k × Row k => (p.1.1.1,p.1.1.2,choose p)
  have h : Measurable v := measurable_fst.fst.fst.prodMk (measurable_fst.fst.snd.prodMk hm)
  exact ((rebuildScene_meas k).comp h).prodMk ((save_meas k).comp measurable_snd)

def prepareCode (k : ℕ) (b : Bool) : Program (Query d) (Branch d k) (Machine d) :=
  (markedRead k).map (prepare k b) (prepare_meas k b)

theorem prepareCode_runs (f : E d → ℝ) (k : ℕ) (b : Bool) (u : Branch d k) :
    (prepareCode k b).Runs (f ∘ point) u
      (promote f k b u,save k (paid f k u.1)) (size fast k) :=
  (markedRead_runs f k u).map (prepare_meas k b)

theorem save_ready (f : E d → ℝ) (k : ℕ) (b : Bool) (u : Branch d k) :
    ready (marked k) f (promote f k b u) (save k (paid f k u.1)) := by
  intro i h
  have hh : i = k := of_decide_eq_true h
  subst i
  simp [save,promote_entries]

def extraFee (f : E d → ℝ) (x : Scene d) :=
  ∑ i ∈ range (length x), if i = 0 then 0 else if reach f x i then size fast i else 0

theorem extraFee_meas (hf : Measurable f) : Measurable (extraFee f) := by
  refine switch (j := length) (F := fun n x => ∑ i ∈ range n,
    if i = 0 then 0 else if reach f x i then size fast i else 0) length_meas ?_
  intro n
  refine Finset.measurable_sum _ (fun i _ => ?_)
  by_cases h : i = 0
  · simp [h]
  · simp only [ite_eq_right h]
    exact Measurable.ite (reach_meas hf i) measurable_const measurable_const

variable (f : E d → ℝ) (x : Scene d)

theorem fee_split : fee f x = 48 + extraFee f x := by
  have h (i : ℕ) :
      (if reach f x i then size fast i else 0) =
      (if i = 0 then 48 else 0) + (if i = 0 then 0 else if reach f x i then size fast i else 0) := by
    by_cases hi : i = 0
    · subst i; simp [reach_zero,size,halfCount,fast]
    · simp [hi]
  unfold fee
  rw [sum_congr (s₂ := range (length x)) rfl (fun i _ => h i)]
  rw [sum_add_distrib]
  simp [length,extraFee]

theorem scanFee_le (k : ℕ) :
    scanFee (marked k) f x ≤ (if k = 0 then 0 else 48) + extraFee f x := by
  by_cases h : k = 0
  · subst k
    simp only [ite_true,zero_add,scanFee,extraFee]
    refine sum_le_sum fun i _ => ?_
    by_cases hi : i = 0 <;> simp [marked,billed,hi]
  rw [ite_eq_right h,← fee_split,scanFee,fee]
  exact sum_le_sum fun i _ => by unfold billed; split_ifs <;> omega

theorem seen_mark (k n : ℕ) : seen (marked k) f x n = true ↔ k < n ∧ reach f x k := by
  induction n with
  | zero => simp [seen]
  | succ n ih =>
    rw [seen]
    by_cases hn : reach f x n
    · simp only [ite_eq_left hn,Bool.or_eq_true,ih,marked,decide_eq_true_eq]
      rcases lt_trichotomy k n with h|h|h
      · simp [h,h.ne',h.trans (Nat.lt_succ_self _)]
      · subst n; simp [hn]
      · simp [h.ne,Nat.not_lt.mpr h.le,Nat.not_lt.mpr h]
    · rw [ite_eq_right hn,ih]
      by_cases h : k = n
      · subst n; simp [hn]
      · rw [show k < n+1 ↔ k < n by omega]

theorem seen_iff (k : ℕ) :
    (state (marked k) f x (length x)).2.2 = true ↔ reach f x k := by
  change seen _ _ _ _ = true ↔ _
  rw [seen_mark]
  exact ⟨And.right,fun h => ⟨reach_finite _ _ _ h,h⟩⟩

end GaussianTilts.Paper.Balanced.Wrapper
