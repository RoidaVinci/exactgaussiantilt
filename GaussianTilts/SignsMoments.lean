module

public import GaussianTilts.SignsSplit

@[expose] public section

open Set
noncomputable section
namespace GaussianTilts.Paper.Signs

open scoped BigOperators

variable {m p : ℕ}

theorem next_twice (a : ℤ) (R : Row p) (q : Fin (p+1)) :
    2*next a R q = shift (-a) R q + shift a R q := by
  rw [next,shift,shift,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases Nat.even_or_odd i with h|h
  · rw [ite_eq_left (Nat.even_iff.mp h),h.neg_pow]
    ring
  · rw [ite_eq_right (show ¬i % 2 = 0 by obtain ⟨t,ht⟩ := h; omega),h.neg_pow]
    ring

/-- Adjoining an integer prefix to a row of exact moments. -/
theorem shift_rule (R : Row p) {X : Vector Bool m → ℝ}
    (h : ∀ q, (R q:ℝ) = 𝔼 u, (X u)^q.val) (x : ℤ) (q : Fin (p+1)) :
    (shift x R q:ℝ) = 𝔼 u, ((x:ℝ)+X u)^q.val := by
  simp only [shift,Int.cast_sum,Int.cast_mul,Int.cast_pow,Int.cast_natCast,add_pow]
  rw [Finset.expect_sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h,Finset.mul_expect,Finset.expect_mul]
  rfl

/-- All suffix moments are integers. No intermediate division by two
is needed when averaging over the next balanced pair. -/
theorem row_rule (d : Vector ℤ m) (q : Fin (p+1)) :
    (rows p d 0 q:ℝ) = 𝔼 u, (signedSum (realVec d) u)^q.val := by
  induction m generalizing q with
  | zero =>
    simp only [empty_sum, Fintype.expect_const, rows]
    by_cases h : q.val = 0
    · simp [h]
    · simp [h, zero_pow h]
  | succ m ih =>
    rw [rows_zero,split_bool,eq_div_iff (by norm_num),mul_comm]
    have ht := next_twice (d 0) (rows p (Fin.tail d) 0) q
    have he := congrArg (Int.cast (R := ℝ)) ht
    simp only [Int.cast_mul,Int.cast_ofNat,Int.cast_add] at he
    rw [he,shift_rule _ (ih (Fin.tail d)),shift_rule _ (ih (Fin.tail d))]
    simp only [sum_cons,Int.cast_neg,ite_true,Bool.false_eq_true,ite_false]

def value (B x : ℤ) (d : Vector ℤ m) (p : ℕ) (σ : Vector Bool m) :=
  (B:ℝ) + ((x:ℝ) + signedSum (realVec d) σ)^p

def total (B x : ℤ) (d : Vector ℤ m) (p : ℕ) := 𝔼 σ, value B x d p σ

theorem mass_rule (d : Vector ℤ m) (B x : ℤ) :
    (mass B x (rows p d 0):ℝ) = total B x d p := by
  rw [mass,Int.cast_add,shift_rule _ (row_rule d),total]
  simp only [value, Fin.last, Finset.expect_add_distrib,Fintype.expect_const]

theorem value_pos {B : ℤ} (hb : 0 < B) (x : ℤ) (d : Vector ℤ m) (k : ℕ)
    (σ : Vector Bool m) : 0 < value B x d (2*k) σ :=
  add_pos_of_pos_of_nonneg (by exact_mod_cast hb) ((even_two_mul k).pow_nonneg _)

theorem total_pos {B : ℤ} (hb : 0 < B) (x : ℤ) (d : Vector ℤ m) (k : ℕ) :
    0 < total B x d (2*k) :=
  Finset.expect_pos (fun _ _ => value_pos hb _ _ _ _) Finset.univ_nonempty

theorem value_cons (B x : ℤ) (d : Vector ℤ (m+1)) (p : ℕ) (b : Bool) (u : Vector Bool m) :
    value B x d p (Fin.cons b u) =
      value B (addSign b x (d 0)) (Fin.tail d) p u := by
  rw [value,value,sum_cons,← add_assoc]
  cases b <;> simp [addSign,sub_eq_add_neg]

end GaussianTilts.Paper.Signs
