module

public import GaussianTilts.SignsAddresses
public import GaussianTilts.SignsBounds

@[expose] public section

open Set
noncomputable section
namespace GaussianTilts.Paper.Signs.Code

open scoped BigOperators
open RAM

variable {w p m i : ℕ} {σ : Store w} {R : Row p} {x : Expr} {a B : ℤ}

theorem rep_term (h : Room w p m) (hi : i < m) (hc : σ.read 8 = i)
    (hr : RowAt σ (i+1) R) (hx : Rep σ x a) (q : Fin (p+1)) (j : ℕ) :
    Rep σ (term p q.val x j) (a^j * R (index q j) * (q.val.choose j:ℤ)) :=
  ((hx.pow j).mul (read_next h hi hc hr (index q j))).mul (rep_lit σ _)

theorem rep_update (h : Room w p m) (hi : i < m) (hc : σ.read 8 = i)
    (hr : RowAt σ (i+1) R) (hd : PairAt σ p i a) (q : Fin (p+1)) :
    Rep σ (update p q.val) (next a R q) := by
  have hx := read_current h hi.le hc (by omega) hd.1
  unfold update next
  apply rep_sum
  intro j _
  by_cases hj : j%2 = 0
  · simp only [ite_eq_left hj]
    exact rep_term h hi hc hr hx q j
  · simp only [ite_eq_right hj]
    exact rep_lit σ 0

theorem rep_price (h : Room w p m) (hi : i < m) (hc : σ.read 8 = i)
    (hr : RowAt σ (i+1) R) (hb : residue σ 7 B)
    (j : ℕ) (hx : Rep σ (move p j) a) :
    Rep σ (price p j) (mass B a R) :=
  (rep_load hb).add (rep_sum _ _ _ fun q _ => rep_term h hi hc hr hx (Fin.last p) q)

theorem rep_plus (h : Room w p m) (hi : i ≤ m) (hc : σ.read 8 = i)
    {s : ℤ} (hs : residue σ 9 s) (hd : PairAt σ p i a) :
    Rep σ (move p 0) (s+a) :=
  (rep_load hs).add (read_current h hi hc (by omega) hd.1)

theorem rep_minus (h : Room w p m) (hi : i ≤ m) (hc : σ.read 8 = i)
    {s : ℤ} (hs : residue σ 9 s) (hd : PairAt σ p i a) :
    Rep σ (move p 1) (s-a) := by
  rw [sub_eq_add_neg]
  exact (rep_load hs).add (read_current h hi hc (by omega) hd.2)

theorem rows_step (d : Vector ℤ m) (j : Fin m) :
    rows p d j.castSucc = next (d j) (rows p d j.succ) := by
  induction m with
  | zero => exact Fin.elim0 j
  | succ m ih =>
    refine Fin.cases ?_ (fun i => ?_) j
    · rw [Fin.castSucc_zero,rows_zero,row_one]
    · rw [Fin.castSucc_succ,show rows p d i.castSucc.succ =
          rows p (Fin.tail d) i.castSucc from congrFun (tail_rows d) i.castSucc,
        show rows p d i.succ.succ =
          rows p (Fin.tail d) i.succ from congrFun (tail_rows d) i.succ]
      exact ih (Fin.tail d) i

theorem rows_last (d : Vector ℤ m) (q : Fin (p+1)) :
    rows p d (Fin.last m) q = if q.val = 0 then 1 else 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [← Fin.succ_last]
    exact (congrFun (congrFun (tail_rows d) (Fin.last m)) q).trans (ih _)

theorem rep_base (σ : Store w) (d : Vector ℤ m) (q : Fin (p+1)) :
    Rep σ (base q.val) (rows p d (Fin.last m) q) := by
  rw [rows_last,base]
  split
  · exact rep_lit σ 1
  · exact rep_lit σ 0

end GaussianTilts.Paper.Signs.Code
