module

public import GaussianTilts.Additional
public import GaussianTilts.MissRamExec

@[expose] public section

open Set
noncomputable section
namespace GaussianTilts.Paper.Signs.Code

open scoped BigOperators
open RAM

variable {w : ℕ} {σ : Store w} {x y : Expr} {a b : ℤ}

def Rep (σ : Store w) (x : Expr) (a : ℤ) :=
  ((x.eval σ).val : ZMod (2^w)) = (a : ZMod (2^w))

theorem rep_lit (σ : Store w) (n : ℕ) : Rep σ (.lit n) n := by
  unfold Rep
  rw [Expr.eval,word, ZMod.natCast_mod, Int.cast_natCast]

theorem rep_load {j : ℕ} (h : residue σ j a) : Rep σ (load j) a := h

theorem rep_get {j : ℕ} (hx : (x.eval σ).val = j) (h : residue σ j a) : Rep σ (.get x) a := by
  exact (congrArg (fun n : ℕ => (n : ZMod (2^w))) (eval_get σ hx)).trans h

namespace Rep

theorem add (hx : Rep σ x a) (hy : Rep σ y b) : Rep σ (plus x y) (a+b) := by
  unfold Rep at *
  rw [plus, Expr.eval, Op.calc, word, ZMod.natCast_mod,Nat.cast_add,hx,hy,Int.cast_add]

theorem mul (hx : Rep σ x a) (hy : Rep σ y b) : Rep σ (times x y) (a*b) := by
  unfold Rep at *
  rw [times, Expr.eval, Op.calc, word, ZMod.natCast_mod,Nat.cast_mul,hx,hy,Int.cast_mul]

theorem pow (hx : Rep σ x a) (n : ℕ) : Rep σ (power x n) (a^n) := by
  induction n with
  | zero =>
    rw [power,pow_zero]
    exact rep_lit σ 1
  | succ i ih =>
    rw [power,pow_succ]
    exact ih.mul hx

theorem recover {n : ℕ} (hx : Rep σ x n) (hn : n < 2^w) :
    (x.eval σ).val = n := by
  unfold Rep at hx
  rw [Int.cast_natCast] at hx
  have h := congrArg ZMod.val hx
  rw [ZMod.val_natCast_of_lt (x.eval σ).isLt, ZMod.val_natCast_of_lt hn] at h
  exact h

theorem recover_int (hx : Rep σ x a) (ha : 0 ≤ a) (hu : a < (2^w:ℕ)) :
    (x.eval σ).val = a.toNat := by
  have h : Rep σ x a.toNat := by rw [Int.toNat_of_nonneg ha]; exact hx
  exact h.recover (by omega)

end Rep

theorem rep_sum (f : ℕ → Expr) (g : ℕ → ℤ) (n : ℕ)
    (h : ∀ i, i < n → Rep σ (f i) (g i)) :
    Rep σ (sumCode f n) (∑ i ∈ Finset.range n, g i) := by
  induction n with
  | zero =>
    rw [sumCode, Finset.range_zero, Finset.sum_empty]
    exact rep_lit σ 0
  | succ n ih =>
    rw [sumCode, Finset.sum_range_succ]
    exact (ih (fun i hi => h i (by omega))).add (h n (by omega))

theorem rep_nat {n : ℕ} (he : (x.eval σ).val = n) : Rep σ x n := by
  unfold Rep
  rw [he,Int.cast_natCast]

theorem address_eval {p i j : ℕ} (hx : (x.eval σ).val = i)
    (h : address p i j < 2^w) : ((addressExpr p x j).eval σ).val = address p i j := by
  apply Rep.recover _ h
  rw [address,Nat.cast_add,Nat.cast_add,Nat.cast_mul]
  exact ((rep_lit σ 16).add ((rep_nat hx).mul (rep_lit σ (p+4)))).add (rep_lit σ j)

theorem store_residue {i : ℕ} (h : Rep σ x a) : residue (σ.put i (x.eval σ).val) i a := by
  unfold residue stored
  change (((σ.put i (x.eval σ).val).read i:ℕ) : ZMod (2^w)) = _
  rw [read_put _ _ (x.eval σ).isLt]
  exact h

end GaussianTilts.Paper.Signs.Code
