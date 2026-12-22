module

public import GaussianTilts.MissRamClock

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Set Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Paper.RAM

/-! Arithmetic expressions and indexed storage. -/

variable {w : ℕ}

def Store.read (σ : Store w) (i : ℕ) : ℕ := (σ (word w i)).val

def Store.put (σ : Store w) (i n : ℕ) : Store w :=
  Function.update σ (word w i) (word w n)

def Expr.load (i : ℕ) : Expr := .get (.lit i)
def Expr.sum (x y : Expr) : Expr := .bin .add x y
def Expr.diff (x y : Expr) : Expr := .bin .sub x y
def Expr.mul (x y : Expr) : Expr := .bin .mul x y
def Expr.div (x y : Expr) : Expr := .bin .div x y
def Expr.rem (x y : Expr) : Expr := .bin .rem x y
def Expr.lt (x y : Expr) : Expr := .bin .lt x y

theorem word_val {n : ℕ} (h : n < 2^w) : (word w n).val = n :=
  Nat.mod_eq_of_lt h

theorem word_eq {x : Reg w} {n : ℕ} (h : x.val = n) : x = word w n := by
  subst n
  exact Fin.ext (word_val x.isLt).symm

theorem read_bound (σ : Store w) (i : ℕ) : σ.read i < 2^w :=
  (σ (word _ i)).isLt

theorem read_put (σ : Store w) (i : ℕ) {n : ℕ} (hn : n < 2^w) :
    (σ.put i n).read i = n := by
  rw [Store.read,Store.put,Function.update_self,word_val hn]

theorem read_put_of_ne (σ : Store w) {i j : ℕ} (n : ℕ)
    (hne : j ≠ i) (hj : j < 2^w) (hi : i < 2^w) :
    (σ.put i n).read j = σ.read j := by
  have he : word w j ≠ word w i := fun h => hne ((word_val hj).symm.trans
    ((congrArg Fin.val h).trans (word_val hi)))
  rw [Store.read,Store.put,Function.update_of_ne he]
  rfl

theorem eval_lit (σ : Store w) {n : ℕ} (h : n < 2^w) :
    (Expr.eval σ (.lit n)).val = n := word_val h

@[simp] theorem eval_load (σ : Store w) (i : ℕ) :
    (Expr.eval σ (.load i)).val = σ.read i := rfl

theorem eval_get (σ : Store w) {x : Expr} {i : ℕ} (hx : (x.eval σ).val = i) :
    (Expr.eval σ (.get x)).val = σ.read i := by
  rw [Expr.eval,word_eq hx];rfl

theorem eval_sum {σ : Store w} {x y : Expr} {i j : ℕ}
    (hx : (x.eval σ).val = i) (hy : (y.eval σ).val = j) (h : i+j < 2^w) :
    (Expr.eval σ (.sum x y)).val = i+j := by
  rw [Expr.sum,Expr.eval,Op.calc,hx,hy,word_val h]

theorem eval_diff {σ : Store w} {x y : Expr} {i j : ℕ}
    (hx : (x.eval σ).val = i) (hy : (y.eval σ).val = j) :
    (Expr.eval σ (.diff x y)).val = i-j := by
  have hi : i < 2^w := hx ▸ (x.eval σ).isLt
  rw [Expr.diff,Expr.eval,Op.calc,hx,hy,word_val (lt_of_le_of_lt (Nat.sub_le _ j) hi)]

theorem eval_mul {σ : Store w} {x y : Expr} {i j : ℕ}
    (hx : (x.eval σ).val = i) (hy : (y.eval σ).val = j) (h : i*j < 2^w) :
    (Expr.eval σ (.mul x y)).val = i*j := by
  rw [Expr.mul,Expr.eval,Op.calc,hx,hy,word_val h]

theorem eval_div {σ : Store w} {x y : Expr} {i j : ℕ}
    (hx : (x.eval σ).val = i) (hy : (y.eval σ).val = j) :
    (Expr.eval σ (.div x y)).val = i/j := by
  have hi : i < 2^w := hx ▸ (x.eval σ).isLt
  rw [Expr.div,Expr.eval,Op.calc,hx,hy,word_val (lt_of_le_of_lt (Nat.div_le_self _ j) hi)]

theorem eval_rem {σ : Store w} {x y : Expr} {i j : ℕ}
    (hx : (x.eval σ).val = i) (hy : (y.eval σ).val = j) :
    (Expr.eval σ (.rem x y)).val = i%j := by
  have hi : i < 2^w := hx ▸ (x.eval σ).isLt
  rw [Expr.rem,Expr.eval,Op.calc,hx,hy,word_val (lt_of_le_of_lt (Nat.mod_le _ j) hi)]

theorem eval_lt {σ : Store w} {x y : Expr} {i j : ℕ}
    (hx : (x.eval σ).val = i) (hy : (y.eval σ).val = j) (h : 1 < 2^w) :
    (Expr.eval σ (.lt x y)).val = if i < j then 1 else 0 := by
  rw [Expr.lt,Expr.eval,Op.calc,hx,hy,word_val (by split <;> omega)]

end GaussianTilts.Paper.RAM
