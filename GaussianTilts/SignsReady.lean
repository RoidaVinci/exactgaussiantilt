module

public import GaussianTilts.SignsExpressions
public import GaussianTilts.SignsFrame

@[expose] public section

open Set
noncomputable section
namespace GaussianTilts.Paper.Signs.Code

open scoped BigOperators
open RAM

variable {w p m r i : ℕ} {σ τ : Store w} {d : Vector ℤ m} {B : ℤ}

/-- The first three header registers, both representations of every
difference, and the suffix of the table already written. -/
structure Ready (p r : ℕ) (B : ℤ) (d : Vector ℤ m) (i : ℕ) (σ : Store w) : Prop where
  room : Room w p m
  size : σ.read 5 = m
  digits : σ.read 6 = 2^r
  reg : residue σ 7 B
  pair : ∀ j, PairAt σ p j.val (d j)
  row : ∀ j : Fin (m+1), i ≤ j.val → RowAt σ j.val (rows p d j)

namespace Ready

theorem copy (h : Ready p r B d i σ)
    (h₀ : ∀ a, 5 ≤ a → a ≤ 7 → Kept σ τ a)
    (h₁ : ∀ j, j ≤ m → ∀ a, a < p+4 → a ≠ 2 → Kept σ τ (address p j a)) :
    Ready p r B d i τ where
  room := h.room
  size := Eq.trans (h₀ 5 le_rfl (by decide)) h.size
  digits := Eq.trans (h₀ 6 (by decide) (by decide)) h.digits
  reg := (h₀ 7 (by decide) le_rfl).res h.reg
  pair j := (h.pair j).copy fun _ h' => h₁ _ j.isLt.le _ (by omega) (by omega)
  row j hj := (h.row j hj).copy fun _ hl hu => h₁ _ (by omega) _ hu (by omega)

theorem small (h : Ready p r B d i σ) {j : ℕ} (hl : 8 ≤ j) (hu : j < 16) (n : ℕ) :
    Ready p r B d i (σ.put j n) := by
  have hj := hu.trans h.room.small
  refine h.copy (fun a _ ha => kept_put _ _ (by omega) (by omega) hj) ?_
  intro b hb a ha _
  exact kept_put _ _ (hu.trans_le (low _ _ _)).ne' (h.room.cell hb ha) hj

theorem setBit (h : Ready p r B d i σ) {j : ℕ} (hj : j < m) (n : ℕ) :
    Ready p r B d i (σ.put (address p j 2) n) := by
  have hu := h.room.cell hj.le (show 2 < p+4 by omega)
  refine h.copy (fun a _ ha => kept_put _ _ ?_ ?_ hu) ?_
  · exact (lt_of_le_of_lt ha (lt_of_lt_of_le (by decide : 7 < 16) (low _ _ _))).ne
  · have := h.room.small
    omega
  · intro b hb a ha hn
    exact kept_put _ _ (different (Or.inr hn) ha (by omega)) (h.room.cell hb ha) hu

theorem prepend (h : Ready p r B d (i+1) σ) (hi : i ≤ m) (hf : Frame p i σ τ)
    (hr : RowAt τ i (rows p d ⟨i,Nat.lt_succ_of_le hi⟩)) :
    Ready p r B d i τ where
  room := h.room
  size := Eq.trans (hf.small h.room (by decide)) h.size
  digits := Eq.trans (hf.small h.room (by decide)) h.digits
  reg := (hf.small h.room (by decide)).res h.reg
  pair j := hf.pair h.room j.isLt.le (h.pair j)
  row j hj := by
    rcases eq_or_lt_of_le hj with he|hlt
    · rw [show j = ⟨i,Nat.lt_succ_of_le hi⟩ from Fin.ext he.symm]
      exact hr
    · exact hf.row h.room (by omega) hlt.ne' (h.row j hlt)

end Ready

theorem one_row (z : Tape w) (t : ℕ) (h : Ready p r B d (i+1) σ)
    (hi : i < m) (hc : σ.read 8 = i) :
    ∃ τ, Exec z t (writeRows p (update p) (p+1)) σ τ (2*(p+1)+1) ∧
      Ready p r B d i τ ∧ τ.read 8 = i := by
  let j : Fin m := ⟨i,hi⟩
  have hf (τ : Store w) (ht : Frame p i σ τ) (q : Fin (p+1)) :
      Rep τ (update p q.val) (rows p d j.castSucc q) := by
    rw [rows_step]
    have hc' : τ.read 8 = i := Eq.trans (ht.small h.room (by decide)) hc
    exact rep_update h.room hi hc'
      (ht.row h.room hi (Nat.succ_ne_self i) (h.row j.succ le_rfl))
      (ht.pair h.room hi.le (h.pair j)) q
  obtain ⟨τ,he,ht,hr⟩ := write_all (z := z) h.room hi.le hc hf t
  exact ⟨τ,he,h.prepend hi.le ht hr,Eq.trans (ht.small h.room (by decide)) hc⟩

end GaussianTilts.Paper.Signs.Code
