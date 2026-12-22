module

public import GaussianTilts.SignsModular

@[expose] public section

open Set
noncomputable section
namespace GaussianTilts.Paper.Signs.Code

open scoped BigOperators
open RAM

variable {w p m i j k l : ℕ} {σ τ : Store w}

def Room (w p m : ℕ) := 16+(m+1)*(p+4) ≤ 2^w

theorem Room.small (h : Room w p m) : 16 < 2^w := by
  unfold Room at h
  rw [Nat.succ_mul] at h
  omega

theorem Room.size (h : Room w p m) : m < 2^w := by
  have h' : m+1 ≤ (m+1)*(p+4) := Nat.le_mul_of_pos_right _ (by omega)
  unfold Room at h
  omega

theorem low (p i j : ℕ) : 16 ≤ address p i j := by unfold address; omega

theorem before (h : i < k) (hj : j < p+4) (l : ℕ) :
    address p i j < address p k l := by
  have hv := Nat.mul_le_mul_right (p+4) (show i+1 ≤ k by omega)
  rw [Nat.succ_mul] at hv
  unfold address
  omega

theorem Room.cell (h : Room w p m) (hi : i ≤ m) (hj : j < p+4) :
    address p i j < 2^w :=
  (before (k := m+1) (by omega) hj 0).trans_le (by simpa [address,Room] using h)

theorem different (hi : i ≠ k ∨ j ≠ l) (hj : j < p+4) (hl : l < p+4) :
    address p i j ≠ address p k l := by
  rcases lt_trichotomy i k with h|h|h
  · exact (before h hj _).ne
  · subst k
    unfold address
    omega
  · exact (before h hl _).ne'

def Kept (σ τ : Store w) (i : ℕ) := τ.read i = σ.read i

theorem Kept.trans {υ : Store w} (h : Kept σ τ i) (h' : Kept τ υ i) : Kept σ υ i :=
  Eq.trans h' h

theorem Kept.res {a : ℤ} (h : Kept σ τ i) (hx : residue σ i a) : residue τ i a :=
  (congrArg (fun n : ℕ => (n : ZMod (2^w))) (show τ.read i = σ.read i from h)).trans hx

theorem kept_put (σ : Store w) (n : ℕ) (hne : i ≠ j) (hi : i < 2^w) (hj : j < 2^w) :
    Kept σ (σ.put j n) i := read_put_of_ne σ n hne hi hj

def PairAt (σ : Store w) (p i : ℕ) (a : ℤ) :=
  residue σ (address p i 0) a ∧ residue σ (address p i 1) (-a)

def RowAt (σ : Store w) (i : ℕ) (R : Row p) :=
  ∀ q : Fin (p+1), residue σ (address p i (3+q.val)) (R q)

theorem PairAt.copy {a : ℤ} (hd : PairAt σ p i a)
    (h : ∀ j, j < 2 → Kept σ τ (address p i j)) : PairAt τ p i a :=
  ⟨(h 0 (by decide)).res hd.1,(h 1 (by decide)).res hd.2⟩

theorem RowAt.copy {R : Row p} (hr : RowAt σ i R)
    (h : ∀ j, 3 ≤ j → j < p+4 → Kept σ τ (address p i j)) : RowAt τ i R :=
  fun q => (h _ (by omega) (by omega)).res (hr q)

theorem eval_cursor (σ : Store w) : (cursor.eval σ).val = σ.read 8 := rfl

theorem eval_successor (h : Room w p m) (hi : i < m) (hc : σ.read 8 = i) :
    (successor.eval σ).val = i+1 :=
  eval_sum (x := cursor) (y := .lit 1) ((eval_cursor σ).trans hc)
    (eval_lit σ (by have := h.small; omega)) (by have := h.size; omega)

theorem read_current {a : ℤ} (h : Room w p m) (hi : i ≤ m) (hc : σ.read 8 = i)
    (hj : j < p+4) (hd : residue σ (address p i j) a) :
    Rep σ (get p j) a :=
  rep_get (address_eval ((eval_cursor σ).trans hc) (h.cell hi hj)) hd

theorem read_next {R : Row p} (h : Room w p m) (hi : i < m) (hc : σ.read 8 = i)
    (hr : RowAt σ (i+1) R) (q : Fin (p+1)) : Rep σ (entry p q.val) (R q) :=
  rep_get (address_eval (eval_successor h hi hc) (h.cell (by omega) (by omega))) (hr q)

end GaussianTilts.Paper.Signs.Code
