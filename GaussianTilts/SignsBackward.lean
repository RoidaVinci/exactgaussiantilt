module

public import GaussianTilts.SignsReady

@[expose] public section

open Set
noncomputable section
namespace GaussianTilts.Paper.Signs.Code

open scoped BigOperators
open RAM

variable {w p m r i : ℕ} {σ : Store w} {d : Vector ℤ m} {B : ℤ}

theorem back_loop (z : Tape w) (t : ℕ) (h : Ready p r B d i σ) (hi : i ≤ m)
    (hc : σ.read 8 = i) :
    ∃ τ, Exec z t (.loop cursor (backStep p)) σ τ (1+i*(2*p+6)) ∧
      Ready p r B d 0 τ ∧ τ.read 8 = 0 := by
  induction i generalizing σ t with
  | zero =>
    rw [zero_mul,add_zero]
    exact ⟨σ,.stop hc,h,hc⟩
  | succ i ih =>
    have h₈ : 8 < 2^w := lt_trans (by decide : 8 < 16) h.room.small
    have hd : ((Expr.bin .sub cursor (.lit 1)).eval σ).val = i :=
      (eval_diff (x := cursor) ((eval_cursor σ).trans hc)
        (eval_lit σ (by omega : 1 < 2^w))).trans (Nat.succ_sub_one i)
    have hc' := read_put σ 8 (show i < 2^w by have := h.room.size; omega)
    obtain ⟨υ,he,hυ,hu⟩ := one_row z (t+1+1+1)
      (h.small (j := 8) le_rfl (by decide) i) hi hc'
    have hs : Exec z (t+1) (backStep p) σ υ (2*p+5) := by
      rw [show 2*p+5 = 1+(2*(p+1)+1)+1 by omega]
      exact (Exec.put_at _ h₈ hd).seq he
    obtain ⟨τ,ht,hr,hc₀⟩ := ih (t+1+(2*p+5)) hυ (by omega) hu
    refine ⟨τ,?_,hr,hc₀⟩
    rw [Nat.succ_mul,show 1+(i*(2*p+6)+(2*p+6)) = 2*p+5+(1+i*(2*p+6))+1 by omega]
    exact .step (ne_of_eq_of_ne hc (Nat.succ_ne_zero _)) hs ht

theorem backward_exec (z : Tape w) (t : ℕ)
    (h : Ready p r B d (m+1) σ) :
    ∃ τ, Exec z t (backward p) σ τ (backTicks p m) ∧
      Ready p r B d 0 τ ∧ τ.read 8 = 0 := by
  have h₈ : 8 < 2^w := lt_trans (by decide : 8 < 16) h.room.small
  let υ := σ.put 8 m
  have hs : Exec z (t+1) (.put (.lit 8) (load 5)) σ υ 1 :=
    Exec.put_at _ h₈ (show ((load 5).eval σ).val = m from h.size)
  have hc : υ.read 8 = m := read_put _ _ h.room.size
  have hv : Ready p r B d (m+1) υ := h.small (j := 8) le_rfl (by decide) m
  obtain ⟨η,he,hf,hr⟩ := write_all (z := z) (f := base) (R := rows p d (Fin.last m))
    h.room le_rfl hc (fun τ _ q => rep_base τ d q) (t+1+1+1)
  have he' : Ready p r B d m η := hv.prepend le_rfl hf hr
  have hc' : η.read 8 = m := Eq.trans (hf.small h.room (by decide)) hc
  obtain ⟨τ,ht,hτ,ht₀⟩ := back_loop z (t+1+1+1+(2*(p+1)+1)) he' le_rfl hc'
  refine ⟨τ,?_,hτ,ht₀⟩
  rw [show backTicks p m = 1+(2*(p+1)+1+(1+m*(2*p+6))+1)+1 by unfold backTicks;omega]
  exact hs.seq (he.seq ht)

theorem initial_ready {k H : ℕ} (h : Room w (2*k) m) (hd : inputs k r H d σ) :
    Ready (2*k) r ((m:ℤ)^k*(H:ℤ)^(2*k)) d (m+1) σ :=
  ⟨h,hd.1,hd.2.1,hd.2.2.1,hd.2.2.2,fun _ hj => False.elim (by omega)⟩

end GaussianTilts.Paper.Signs.Code
