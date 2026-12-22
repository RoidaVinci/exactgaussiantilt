module

public import GaussianTilts.SignsAddresses

@[expose] public section

open Set
noncomputable section
namespace GaussianTilts.Paper.Signs.Code

open scoped BigOperators
open RAM

variable {w p m i : ℕ} {σ τ υ : Store w}

/-- Outside a single destination row, every word is preserved. -/
def Frame (p i : ℕ) (σ τ : Store w) :=
  ∀ j, j < 2^w → (∀ q, q ≤ p → j ≠ address p i (3+q)) → Kept σ τ j

namespace Frame

theorem refl (σ : Store w) (p i : ℕ) : Frame p i σ σ := fun _ _ _ => rfl

theorem trans (h : Frame p i σ τ) (h' : Frame p i τ υ) :
    Frame p i σ υ := fun j hj he => (h j hj he).trans (h' j hj he)

theorem write (σ : Store w) (h : Room w p m) (hi : i ≤ m)
    {q : ℕ} (hq : q ≤ p) (n : ℕ) :
    Frame p i σ (σ.put (address p i (3+q)) n) :=
  fun _ hj he => kept_put σ n (he q hq) hj (h.cell hi (by omega))

theorem small (f : Frame p i σ τ) (h : Room w p m) {j : ℕ} (hj : j < 16) :
    Kept σ τ j :=
  f _ (hj.trans h.small) (fun _ _ => (hj.trans_le (low _ _ _)).ne)

theorem pair (f : Frame p i σ τ) (h : Room w p m) {j : ℕ} (hj : j ≤ m)
    {a : ℤ} (ha : PairAt σ p j a) : PairAt τ p j a :=
  ha.copy fun _ hl => f _ (h.cell hj (by omega)) (fun _ _ =>
    different (Or.inr (by omega)) (by omega) (by omega))

theorem row (f : Frame p i σ τ) (h : Room w p m) {j : ℕ} (hj : j ≤ m)
    (hne : j ≠ i) {R : Row p} (hr : RowAt σ j R) : RowAt τ j R :=
  hr.copy fun _ _ hl => f _ (h.cell hj hl) (fun _ _ =>
    different (Or.inl hne) hl (by omega))

end Frame

variable {z : Tape w} {R : Row p} {f : ℕ → Expr}

theorem write_initial (h : Room w p m) (hi : i ≤ m) (hc : σ.read 8 = i)
    (he : ∀ τ, Frame p i σ τ → ∀ q : Fin (p+1), Rep τ (f q.val) (R q))
    (t n : ℕ) (hn : n ≤ p+1) :
    ∃ τ, Exec z t (writeRows p f n) σ τ (2*n+1) ∧ Frame p i σ τ ∧
      ∀ q : Fin (p+1), q.val < n → residue τ (address p i (3+q.val)) (R q) := by
  induction n generalizing t with
  | zero =>
    refine ⟨σ,.skip,Frame.refl _ _ _,fun _ h => False.elim ?_⟩
    omega
  | succ n ih =>
    obtain ⟨τ,ht,hf,hq⟩ := ih (t+1) (by omega)
    let a := address p i (3+n)
    have ha : a < 2^w := h.cell hi (by omega)
    have hc' : τ.read 8 = i := Eq.trans (hf.small h (by norm_num : 8 < 16)) hc
    let y := ((f n).eval τ).val
    let υ := τ.put a y
    refine ⟨υ,?_,hf.trans (Frame.write τ h hi (q := n) (by omega) y),?_⟩
    · rw [writeRows,show 2*(n+1)+1=2*n+1+1+1 by omega]
      exact ht.seq (.put (address_eval ((eval_cursor _).trans hc') ha) rfl)
    · intro q hqn
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hqn) with hlt|heq
      · refine (kept_put τ y ?_ (h.cell hi (by omega)) ha).res (hq q hlt)
        unfold a address
        omega
      · have heq' : q = ⟨n,Nat.lt_of_succ_le hn⟩ := Fin.ext heq
        rw [heq']
        exact store_residue (he τ hf ⟨n,Nat.lt_of_succ_le hn⟩)

theorem write_all (h : Room w p m) (hi : i ≤ m) (hc : σ.read 8 = i)
    (he : ∀ τ, Frame p i σ τ → ∀ q : Fin (p+1), Rep τ (f q.val) (R q))
    (t : ℕ) :
    ∃ τ, Exec z t (writeRows p f (p+1)) σ τ (2*(p+1)+1) ∧ Frame p i σ τ ∧ RowAt τ i R := by
  obtain ⟨τ,ht,hf,hr⟩ := write_initial (z := z) h hi hc he t (p+1) le_rfl
  exact ⟨τ,ht,hf,fun q => hr q q.isLt⟩

end GaussianTilts.Paper.Signs.Code
