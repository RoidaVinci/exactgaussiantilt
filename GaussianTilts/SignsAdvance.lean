module

public import GaussianTilts.SignsDecision

@[expose] public section

open Set
noncomputable section
namespace GaussianTilts.Paper.Signs.Code

open scoped BigOperators
open RAM

variable {w p m i j r : ℕ} {B x : ℤ} {σ τ υ : Store w} {d : Vector ℤ m}

def KeptBits (p i : ℕ) (σ τ : Store w) :=
  ∀ j, j < i → Kept σ τ (address p j 2)

theorem KeptBits.trans (h : KeptBits p i σ τ) (h' : KeptBits p i τ υ) :
    KeptBits p i σ υ := fun j hj => (h j hj).trans (h' j hj)

theorem KeptBits.mono (h : KeptBits p i σ τ) (hj : j ≤ i) :
    KeptBits p j σ τ := fun _ he => h _ (he.trans_le hj)

theorem keep_register (σ : Store w) (h : Room w p m) (n : ℕ)
    {a b : ℕ} (ha : a < 16) (hb : b < 16) (he : a ≠ b) :
    Kept σ (σ.put b n) a := kept_put _ _ he (ha.trans h.small) (hb.trans h.small)

theorem keep_bits (σ : Store w) (h : Room w p m) (n : ℕ) (ha : j < 16) :
    KeptBits p m σ (σ.put j n) :=
  fun _ hi => kept_put _ _ (ha.trans_le (low _ _ _)).ne'
    (h.cell hi.le (by omega)) (ha.trans h.small)

theorem bit_keep (σ : Store w) (h : Room w p m) (n : ℕ)
    (hi : i < m) (hj : j < 16) :
    Kept σ (σ.put (address p i 2) n) j :=
  kept_put _ _ (hj.trans_le (low _ _ _)).ne (hj.trans h.small) (h.cell hi.le (by omega))

theorem earlier_bits (σ : Store w) (h : Room w p m) (n : ℕ) (hi : i < m) :
    KeptBits p i σ (σ.put (address p i 2) n) :=
  fun _ hj => kept_put _ _ (before hj (by omega) 2).ne
    (h.cell (by omega) (by omega)) (h.cell hi.le (by omega))

def advance (p : ℕ) : Cmd :=
  .seq (.branch (get p 2) (.put (.lit 9) (move p 1)) (.put (.lit 9) (move p 0)))
    (.put (.lit 8) successor)

theorem advance_step (z : Tape w) (t : ℕ) (hr : Ready p r B d 0 σ)
    (hi : i < m) (hc : σ.read 8 = i) (hs : residue σ 9 x)
    (b : Bool) (hb : σ.read (address p i 2) = encode b) :
    ∃ τ, Exec z t (advance p) σ τ 4 ∧ Ready p r B d 0 τ ∧
      τ.read 8 = i+1 ∧ residue τ 9 (addSign b x (d ⟨i,hi⟩)) ∧ KeptBits p m σ τ := by
  let e := move p (if b then 1 else 0)
  have h₉ : 9 < 2^w := lt_trans (by decide : 9 < 16) hr.room.small
  have h₈ : 8 < 2^w := lt_trans (by decide : 8 < 16) hr.room.small
  have he : Rep σ e (addSign b x (d ⟨i,hi⟩)) := by
    cases b
    · exact rep_plus hr.room hi.le hc hs (hr.pair ⟨i,hi⟩)
    · exact rep_minus hr.room hi.le hc hs (hr.pair ⟨i,hi⟩)
  have hg : ((get p 2).eval σ).val = encode b :=
    (eval_get σ (address_eval ((eval_cursor σ).trans hc)
      (hr.room.cell hi.le (by omega : 2 < p+4)))).trans hb
  let υ := σ.put 9 (e.eval σ).val
  have hυ : Ready p r B d 0 υ := hr.small (j := 9) (by decide) (by decide) _
  have hc' : υ.read 8 = i := Eq.trans
    (keep_register σ hr.room _ (by decide : 8 < 16) (by decide : 9 < 16) (by decide)) hc
  have hstep : Exec z (t+1) (.branch (get p 2) (.put (.lit 9) (move p 1))
      (.put (.lit 9) (move p 0))) σ υ 2 := by
    cases b
    · exact .no hg (.put_at _ h₉ rfl)
    · exact .yes (ne_of_eq_of_ne hg (by decide)) (.put_at _ h₉ rfl)
  have hn : i+1 < 2^w := lt_of_le_of_lt hi hr.room.size
  refine ⟨υ.put 8 (i+1),hstep.seq (.put_at _ h₈ (eval_successor hr.room hi hc')),
    hυ.small le_rfl (by decide) _, read_put υ 8 hn,?_,?_⟩
  · exact (keep_register υ hr.room _ (by decide : 9 < 16)
      (by decide : 8 < 16) (by decide)).res (store_residue he)
  · exact (keep_bits σ hr.room _ (by decide : 9 < 16)).trans
      (keep_bits υ hr.room _ (by decide : 8 < 16))

end GaussianTilts.Paper.Signs.Code
