module

public import GaussianTilts.SignsSuffix

@[expose] public section

open Set
noncomputable section
namespace GaussianTilts.Paper.Signs.Code

open scoped BigOperators
open RAM

variable {w m r k D i n : ℕ} {B x : ℤ} {d : Vector ℤ m} {σ : Store w}

theorem Safe.fit (h : Safe w r k D B d) {a b : ℤ}
    (ha : a.toNat ≤ cap m D (2*k) B) (hb : b.toNat ≤ cap m D (2*k) B) :
    a < (2^w:ℕ) ∧ b < (2^w:ℕ) ∧ 2^r * a.toNat < 2^w ∧ a.toNat+b.toNat < 2^w := by
  have hp := h.size
  rw [add_mul] at hp
  have ht := Nat.mul_le_mul_left (2^r) ha
  omega

theorem Safe.evaluate (h : Safe w r k D B d) (hr : Ready (2*k) r B d 0 σ)
    (hi : i+(n+1)=m) (hc : σ.read 8 = i) (hs : residue σ 9 x)
    (hx : |x| ≤ (i:ℤ)*D) :
    ((thresholdExpr (2*k)).eval σ).val = threshold r k B x (suffix d i (n+1) hi) := by
  let j : Fin m := ⟨i,by omega⟩
  have he : i+1+n=m := by omega
  have hR := hr.suffix_row_at he
  have hp := hr.pair j
  have hm : i < m := by omega
  have h₀ := rep_plus hr.room hm.le hc hs hp
  have h₁ := rep_minus hr.room hm.le hc hs hp
  have hx₀ : |x+d j| ≤ ((i+1:ℕ):ℤ)*D := prefix_bound hx (h.valid j) false
  have hx₁ : |x-d j| ≤ ((i+1:ℕ):ℤ)*D := prefix_bound hx (h.valid j) true
  obtain ⟨hl,hu⟩ := h.mass_bound he hx₁
  obtain ⟨hl',hu'⟩ := h.mass_bound he hx₀
  obtain ⟨ht,hf,hp',hs'⟩ := h.fit hu hu'
  have ht' := (rep_price hr.room hm hc hR hr.reg 1 h₁).recover_int hl.le ht
  have hf' := (rep_price hr.room hm hc hR hr.reg 0 h₀).recover_int hl'.le hf
  rw [threshold,suffix_tail,suffix_top]
  exact eval_div (eval_mul (x := load 6) (σ := σ) hr.digits ht' hp')
    (eval_sum ht' hf' hs')

def encode (b : Bool) := if b then (1:ℕ) else 0

def decision (k r : ℕ) (B x : ℤ) (d : Vector ℤ (n+1)) (u : Reg w) :=
  decide ((digit r u).val < threshold r k B x d)

theorem Safe.pick (h : Safe w r k D B d) (hr : Ready (2*k) r B d 0 σ)
    (hi : i+(n+1)=m) (hc : σ.read 8 = i) (hs : residue σ 9 x)
    (hx : |x| ≤ (i:ℤ)*D) {u : Reg w} (hu : σ.read 10 = u.val) :
    ((Code.pick (2*k)).eval σ).val = encode (decision k r B x (suffix d i (n+1) hi) u) := by
  have hd : ((Expr.bin .rem (load 10) (load 6)).eval σ).val = (digit r u).val :=
    eval_rem (x := load 10) (y := load 6) (σ := σ) hu hr.digits
  have ht := h.evaluate hr hi hc hs hx
  have hq := eval_lt hd ht (lt_trans (by decide : 1 < 16) hr.room.small)
  refine hq.trans ?_
  simp only [encode,decision,decide_eq_true_eq]

end GaussianTilts.Paper.Signs.Code
