module

public import GaussianTilts.SignsBackward
public import GaussianTilts.SignsDraw

@[expose] public section

open Set
noncomputable section
namespace GaussianTilts.Paper.Signs.Code

open scoped BigOperators
open RAM

variable {m p i n D : ℕ} {d : Vector ℤ m}

def suffix (d : Vector ℤ m) (i n : ℕ) (h : i+n=m) : Vector ℤ n :=
  fun j => d ⟨i+j.val,by omega⟩

theorem suffix_zero (d : Vector ℤ m) :
    suffix d 0 m (Nat.zero_add _) = d := by
  funext j
  simp [suffix]

theorem suffix_tail (d : Vector ℤ m) (h : i+(n+1)=m) :
    Fin.tail (suffix d i (n+1) h) = suffix d (i+1) n (by omega) := by
  funext j
  simp only [Fin.tail,suffix,Fin.val_succ]
  exact congrArg d (Fin.ext (by simp only; omega))

theorem suffix_top (d : Vector ℤ m) (h : i+(n+1)=m) :
    suffix d i (n+1) h 0 = d ⟨i,by omega⟩ := rfl

theorem suffix_row (p : ℕ) (d : Vector ℤ m) (h : i+n=m) :
    rows p (suffix d i n h) 0 = rows p d ⟨i,by omega⟩ := by
  induction n generalizing i with
  | zero =>
    rw [show (⟨i,by omega⟩ : Fin (m+1)) = Fin.last m by
      apply Fin.ext; simp only [Fin.val_last]; omega]
    funext q
    rw [rows_last]
    rfl
  | succ n ih =>
    let j : Fin m := ⟨i,by omega⟩
    rw [rows_zero,suffix_top,suffix_tail,ih (i := i+1) (by omega)]
    exact (rows_step d j).symm

theorem Ready.suffix_row_at {w r : ℕ} {B : ℤ} {σ : Store w} (h : Ready p r B d 0 σ)
    (hi : i+n=m) : RowAt σ i (rows p (suffix d i n hi) 0) := by
  rw [suffix_row]
  exact h.row ⟨i,by omega⟩ (Nat.zero_le _)

def cap (m D p : ℕ) (B : ℤ) := B.toNat + (m*D)^p

structure Safe (w r k D : ℕ) (B : ℤ) (d : Vector ℤ m) : Prop where
  pos : 0 < B
  size : (2^r+2)*cap m D (2*k) B < 2^w
  valid : ∀ j, |d j| ≤ (D:ℤ)

variable {w r k : ℕ} {B x : ℤ}

theorem pos_mass (hb : 0 < B) (k : ℕ) (x : ℤ) (d : Vector ℤ n) :
    0 < mass B x (rows (2*k) d 0) := by
  have ht := total_pos hb x d k
  rw [← mass_rule] at ht
  exact_mod_cast ht

theorem Safe.mass_bound (h : Safe w r k D B d) (hi : i+n=m)
    (hx : |x| ≤ (i:ℤ)*D) :
    let v := mass B x (rows (2*k) (suffix d i n hi) 0)
    0 < v ∧ v.toNat ≤ cap m D (2*k) B := by
  have hs : ∀ j, |suffix d i n hi j| ≤ (D:ℤ) := fun _ => h.valid _
  have hp := pos_mass h.pos k x (suffix d i n hi)
  refine ⟨hp,?_⟩
  have h₁ := (le_abs_self _).trans (shift_bound hs (Fin.last (2*k)) x)
  have h₂ : |x| + (n:ℤ)*D ≤ (m:ℤ)*D := by
    rw [← hi,Nat.cast_add,add_mul]
    exact add_le_add hx le_rfl
  have h₃ := h₁.trans (pow_le_pow_left₀ (by positivity) h₂ (2*k))
  have hv : mass B x (rows (2*k) (suffix d i n hi) 0) ≤ B + ((m:ℤ)*D)^(2*k) :=
    add_le_add le_rfl h₃
  have hv' := Int.toNat_le_toNat hv
  unfold cap
  simpa [Int.toNat_add h.pos.le (show (0:ℤ) ≤ ((m:ℤ)*D)^(2*k) by positivity),
    Int.toNat_pow_of_nonneg (by positivity : (0:ℤ) ≤ m*D),max_eq_left
    (by positivity : (0:ℤ) ≤ m*D)] using hv'

theorem prefix_bound {a : ℤ} (hx : |x| ≤ (i:ℤ)*D) (ha : |a| ≤ (D:ℤ)) (b : Bool) :
    |addSign b x a| ≤ ((i+1:ℕ):ℤ)*D := by
  rw [Nat.cast_succ,add_mul,one_mul]
  cases b
  · exact (abs_add_le _ _).trans (add_le_add hx ha)
  · exact (abs_sub _ _).trans (add_le_add hx ha)

end GaussianTilts.Paper.Signs.Code
