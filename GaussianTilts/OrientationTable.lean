module

public import GaussianTilts.AllocTape

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Allocation.SignDP

/-! The backward pass in the sign sampler from the appendix. The index 0
denotes the first pair. A table for l differences contains l+1 rows, with
only the p+1 moments of orders 0 through p stored in each row. -/

abbrev Coeff (l : ℕ) := Fin l → ℝ
abbrev Signs (l : ℕ) := Fin l → Bool
abbrev Row (p : ℕ) := Fin (p+1) → ℝ
abbrev Table (p l : ℕ) := Fin (l+1) → Row p

variable {l p : ℕ}

def get (r : Row p) (k : ℕ) := if h : k ≤ p then r ⟨k,Nat.lt_succ_iff.mpr h⟩ else 0

def lastRow (p : ℕ) : Row p := fun k => (0:ℝ)^k.val

def update (x : ℝ) (r : Row p) : Row p := fun k =>
  ∑ t ∈ Finset.range (k.val+1),
    if Even t then (k.val.choose t:ℝ) * x^t * get r (k.val-t) else 0

/-- Build a row once from the already formed suffix. -/
def table (p : ℕ) : {l : ℕ} → Coeff l → Table p l
  | 0, _ => fun _ => lastRow p
  | _+1, d =>
    let rest := table p (Fin.tail d)
    Fin.cons (update (d 0) (rest 0)) rest

theorem table_tail (p : ℕ) (d : Coeff (l+1)) :
    Fin.tail (table p d) = table p (Fin.tail d) := by
  rw [table, Fin.tail_cons]

theorem table_head (p : ℕ) (d : Coeff (l+1)) :
    table p d 0 = update (d 0) (table p (Fin.tail d) 0) := by
  rw [table, Fin.cons_zero]

theorem table_last (p : ℕ) (d : Coeff l) : table p d (Fin.last l) = lastRow p := by
  induction l with
  | zero => rfl
  | succ l ih =>
    rw [table,← Fin.succ_last, Fin.cons_succ]
    exact ih _

theorem table_base (d : Coeff l) {k : ℕ} (hk : k ≤ p) :
    get (table p d (Fin.last l)) k = if k = 0 then 1 else 0 := by
  rw [table_last,get,dite_eq_left hk,lastRow]
  cases k <;> simp

theorem table_step (d : Coeff (l+1)) {k : ℕ} (hk : k ≤ p) :
    get (table p d 0) k = ∑ t ∈ Finset.range (k+1),
      if Even t then (k.choose t:ℝ) * d 0^t * get (table p (Fin.tail d) 0) (k-t) else 0 := by
  rw [table_head,get,dite_eq_left hk]
  rfl

theorem signs_cons (d : Coeff (l+1)) (b : Bool) (σ : Signs l) :
    signSum d (Fin.cons b σ) = sign b * d 0 + signSum (Fin.tail d) σ := by
  rw [signSum, Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  rfl

theorem signs_split (d : Coeff (l+1)) (σ : Signs (l+1)) :
    signSum d σ = sign (σ 0) * d 0 + signSum (Fin.tail d) (Fin.tail σ) := by
  simpa only [Fin.cons_self_tail] using signs_cons d (σ 0) (Fin.tail σ)

/-- Uniform orientations separate into an independent first fair sign
and a uniform orientation of the remaining pairs. -/
theorem fair_split (f : Signs (l+1) → ℝ) :
    (𝔼 σ, f σ) = ((𝔼 σ : Signs l, f (Fin.cons false σ)) +
      (𝔼 σ : Signs l, f (Fin.cons true σ)))/2 := by
  let e := Fin.consEquiv (fun _ : Fin (l+1) => Bool)
  rw [← Fintype.expect_equiv e (fun b => f (e b)) f (fun _ => rfl)]
  simp only [Fintype.expect_eq_sum_div_card,Fintype.sum_prod_type,Fintype.sum_bool,
    Fintype.card_prod,Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat]
  change ((∑ σ : Signs l, f (Fin.cons true σ)) +
    (∑ σ : Signs l, f (Fin.cons false σ))) / (2 * (Fintype.card (Signs l):ℝ)) = _
  ring

theorem average_binomial (x y : ℝ) (k : ℕ) :
    ((x+y)^k + (-x+y)^k)/2 =
    ∑ t ∈ Finset.range (k+1), if Even t then
      (k.choose t:ℝ)*x^t*y^(k-t) else 0 := by
  rw [add_pow,add_pow,← Finset.sum_add_distrib,Finset.sum_div]
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases he : Even t
  · rw [ite_eq_left he,he.neg_pow]
    ring
  · rw [ite_eq_right he,(Nat.not_even_iff_odd.mp he).neg_pow]
    ring

/-- Correctness of every stored order on the current suffix. -/
theorem table_moment (d : Coeff l) {k : ℕ} (hk : k ≤ p) :
    get (table p d 0) k = 𝔼 σ : Signs l, signSum d σ ^ k := by
  induction l generalizing k with
  | zero =>
    rw [get,dite_eq_left hk]
    simp [table,lastRow,signSum]
  | succ l ih =>
    rw [table_step d hk,fair_split]
    simp only [signs_cons,sign,Bool.false_eq_true,ite_false,ite_true,one_mul,neg_one_mul]
    rw [← Finset.expect_add_distrib,Finset.expect_div]
    simp_rw [average_binomial]
    rw [Finset.expect_sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases he : Even t
    · simp only [ite_eq_left he, ← Finset.mul_expect]
      rw [ih _ ((Nat.sub_le k t).trans hk)]
    · simp [he]

/-- Binomial expansion used when a prefix is already known. -/
def shifted (r : Row p) (u : ℝ) :=
  ∑ t ∈ Finset.range (p+1), (p.choose t:ℝ) * u^(p-t) * get r t

theorem shifted_moment (p : ℕ) (d : Coeff l) (u : ℝ) :
    shifted (table p d 0) u = 𝔼 σ : Signs l, (u+signSum d σ)^p := by
  simp_rw [add_comm u,add_pow]
  rw [Finset.expect_sum_comm]
  refine Finset.sum_congr rfl fun t ht => ?_
  have h := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
  rw [table_moment d h,Finset.mul_expect]
  exact Finset.expect_congr rfl fun _ _ => by ring

theorem shifted_zero (p : ℕ) (d : Coeff l) :
    shifted (table p d 0) 0 = get (table p d 0) p := by
  rw [shifted_moment,table_moment d le_rfl]
  simp

end GaussianTilts.Allocation.SignDP
