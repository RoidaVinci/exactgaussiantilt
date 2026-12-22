module

public import GaussianTilts.SignsAdvance

@[expose] public section

open Set
noncomputable section
namespace GaussianTilts.Paper.Signs.Code

open scoped BigOperators
open RAM

variable {w m k r D i n : ℕ} {B x : ℤ} {σ : Store w} {d : Vector ℤ m}

theorem one_step (h : Safe w r k D B d) (z : Tape w) (t : ℕ)
    (hr : Ready (2*k) r B d 0 σ) (hi : i+(n+1)=m) (hc : σ.read 8 = i)
    (hs : residue σ 9 x) (hx : |x| ≤ (i:ℤ)*D) :
    let b := decision k r B x (suffix d i (n+1) hi) (z (word w (t+1)))
    ∃ τ, Exec z t (forwardStep (2*k)) σ τ 8 ∧ Ready (2*k) r B d 0 τ ∧
      τ.read 8 = i+1 ∧ residue τ 9 (addSign b x (d ⟨i,by omega⟩)) ∧
      τ.read (address (2*k) i 2) = encode b ∧ KeptBits (2*k) i σ τ := by
  let a := z (word w (t+1))
  let b := decision k r B x (suffix d i (n+1) hi) a
  let η := σ.put 10 a.val
  have hη : Ready (2*k) r B d 0 η := hr.small (j := 10) (by decide) (by decide) _
  have hc' : η.read 8 = i := Eq.trans (keep_register σ hr.room _
    (by decide : 8 < 16) (by decide : 10 < 16) (by decide)) hc
  have hs' : residue η 9 x := (keep_register σ hr.room _
    (by decide : 9 < 16) (by decide : 10 < 16) (by decide)).res hs
  have hp : ((pick (2*k)).eval η).val = encode b :=
    h.pick hη hi hc' hs' hx (u := a) (read_put σ _ a.isLt)
  have he : i < m := by omega
  let dst := address (2*k) i 2
  have hd : dst < 2^w := hr.room.cell he.le (by omega)
  let υ := η.put dst (encode b)
  have hυ : Ready (2*k) r B d 0 υ := hη.setBit he _
  have hc'' : υ.read 8 = i := Eq.trans (bit_keep η hr.room _ he (by decide : 8 < 16)) hc'
  have hs'' : residue υ 9 x := (bit_keep η hr.room _ he (by decide : 9 < 16)).res hs'
  have hb : υ.read dst = encode b := read_put η dst (hp ▸ ((pick (2*k)).eval η).isLt)
  obtain ⟨τ,ht,hτ,hc₁,hs₁,hkept⟩ := advance_step z (t+1+1+1+1) hυ he hc'' hs'' b hb
  have ht' : Exec z (t+1+1+1) (.put (addressExpr (2*k) cursor 2) (pick (2*k))) η υ 1 :=
    .put (address_eval ((eval_cursor η).trans hc') hd) hp
  have h₁₀ : 10 < 2^w := lt_trans (by decide : 10 < 16) hr.room.small
  refine ⟨τ,(Exec.draw_at (t+1) h₁₀).seq (ht'.seq ht),hτ,hc₁,hs₁,Eq.trans (hkept _ he) hb,?_⟩
  exact (((keep_bits σ hr.room a.val (by decide : 10 < 16)).mono he.le).trans
    (earlier_bits η hr.room (encode b) he)).trans (hkept.mono he.le)

theorem test_eval (hr : Ready (2*k) r B d 0 σ) (hc : σ.read 8 = i) :
    (test.eval σ).val = if i < m then 1 else 0 :=
  eval_lt (x := cursor) (y := load 5) (σ := σ) hc hr.size
    (lt_trans (by decide : 1 < 16) hr.room.small)

end GaussianTilts.Paper.Signs.Code
