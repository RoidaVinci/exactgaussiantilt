module

public import GaussianTilts.SignsStep

@[expose] public section

open Set
noncomputable section
namespace GaussianTilts.Paper.Signs.Code

open scoped BigOperators
open RAM

variable {w m k r D i n : ℕ} {B x : ℤ} {σ : Store w} {d : Vector ℤ m}

def gather (n r t : ℕ) (z : Tape w) : Vector (Fin (2^r)) n :=
  fun j => digit r (z (word w (t+2+9*j.val)))

def slice (k n i : ℕ) (τ : Store w) : Vector Bool n :=
  fun j => decide (τ.read (address (2*k) (i+j.val) 2) ≠ 0)

theorem gather_cons (n r t : ℕ) (z : Tape w) :
    gather (n+1) r t z = Fin.cons (digit r (z (word w (t+2)))) (gather n r (t+9) z) := by
  funext j
  refine Fin.cases ?_ (fun l => ?_) j
  · simp [gather]
  · simp only [gather,Fin.cons_succ,Fin.val_succ]
    rw [show t+2+9*(l.val+1) = t+9+2+9*l.val by omega]

theorem slice_cons {b : Bool} (hb : σ.read (address (2*k) i 2) = encode b) :
    slice k (n+1) i σ = Fin.cons b (slice k n (i+1) σ) := by
  funext j
  refine Fin.cases ?_ (fun l => ?_) j
  · simp only [slice,Fin.cons_zero,Fin.val_zero,add_zero,hb]
    cases b <;> decide
  · simp only [slice,Fin.cons_succ,Fin.val_succ]
    simp only [show i+(l.val+1) = i+1+l.val by omega]

theorem step_result (z : Tape w) (t : ℕ) (hi : i+(n+1)=m) (x B : ℤ)
    (k r : ℕ) (d : Vector ℤ m) :
    let y := suffix d i (n+1) hi
    let b := decision k r B x y (z (word w (t+2)))
    let y' := suffix d (i+1) n (by omega)
    draw r B y (rows (2*k) y) x (gather (n+1) r t z) =
      Fin.cons b (draw r B y' (rows (2*k) y') (addSign b x (d ⟨i,by omega⟩))
        (gather n r (t+9) z)) := by
  dsimp only
  rw [gather_cons,draw_cons]
  simp only [suffix_tail,suffix_top,decision]

theorem forward_loop (h : Safe w r k D B d) (z : Tape w) (t : ℕ)
    (hr : Ready (2*k) r B d 0 σ) (hi : i+n=m) (hc : σ.read 8 = i)
    (hs : residue σ 9 x) (hx : |x| ≤ (i:ℤ)*D) :
    ∃ τ, Exec z t (.loop test (forwardStep (2*k))) σ τ (9*n+1) ∧
      KeptBits (2*k) i σ τ ∧
      slice k n i τ = draw r B (suffix d i n hi) (rows (2*k) (suffix d i n hi))
        x (gather n r t z) := by
  induction n generalizing σ i x t with
  | zero =>
    have ht := test_eval hr hc
    rw [ite_eq_right (by omega)] at ht
    exact ⟨σ,.stop ht,fun _ _ => rfl,funext (fun j => Fin.elim0 j)⟩
  | succ n ih =>
    let j : Fin m := ⟨i,by omega⟩
    let b := decision k r B x (suffix d i (n+1) hi) (z (word w (t+2)))
    obtain ⟨υ,hu,hυ,hc',hs',hb,hb'⟩ := one_step h z (t+1) hr hi hc hs hx
    have hx' := prefix_bound hx (h.valid j) b
    obtain ⟨τ,ht,hg,he⟩ := ih (t+9) hυ (by omega) hc' hs' hx'
    refine ⟨τ,?_,hb'.trans (hg.mono (Nat.le_succ _)),?_⟩
    · have hn := test_eval hr hc
      rw [ite_eq_left (show i < m by omega)] at hn
      rw [show 9*(n+1)+1 = 8+(9*n+1)+1 by omega]
      exact .step (ne_of_eq_of_ne hn one_ne_zero) hu ht
    · have hbit : τ.read (address (2*k) i 2) = encode b := Eq.trans (hg i (by omega)) hb
      rw [slice_cons hbit,he,step_result z t hi]

end GaussianTilts.Paper.Signs.Code
