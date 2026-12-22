module

public import GaussianTilts.SignsLoop

@[expose] public section

open Set
noncomputable section
namespace GaussianTilts.Paper.Signs.Code

open scoped BigOperators
open RAM

variable {w m r k D : ℕ} {d : Vector ℤ m} {B : ℤ} {σ : Store w}

theorem execute_all (hr : Ready (2*k) r B d (m+1) σ) (h : Safe w r k D B d)
    (t : ℕ) (z : Tape w) :
    ∃ τ, Exec z t (code k) σ τ (ticks k m) ∧
      outputs k m τ = draw r B d (rows (2*k) d) 0 (stream k m r t z) := by
  obtain ⟨υ,hb,hu,hc⟩ := backward_exec z (t+1) hr
  let η := υ.put 9 0
  have h₉ : 9 < 2^w := lt_trans (by decide : 9 < 16) hr.room.small
  have he : Ready (2*k) r B d 0 η := hu.small (j := 9) (by decide) (by decide) 0
  have hc' : η.read 8 = 0 :=
    Eq.trans (keep_register υ hr.room 0 (by decide : 8 < 16) (by decide : 9 < 16)
      (by decide)) hc
  have hs : residue η 9 0 := by
    change (η.read 9 : ZMod (2^w)) = ((0:ℤ) : ZMod (2^w))
    rw [show η.read 9 = 0 from read_put _ _ (by omega)]
    simp
  let u := t+1+backTicks (2*k) m
  obtain ⟨τ,ht,_,hv⟩ := forward_loop h z (u+1+1) he (Nat.zero_add m) hc' hs (by simp)
  refine ⟨τ,?_,?_⟩
  · have hz : Exec z (u+1) (.put (.lit 9) (.lit 0)) υ η 1 :=
      Exec.put_at _ h₉ (eval_lit υ (by omega : 0 < 2^w))
    rw [show ticks k m = backTicks (2*k) m+(1+(9*m+1)+1)+1 by unfold ticks;omega]
    exact hb.seq (hz.seq ht)
  · have hs' : gather m r (u+1+1) z = stream k m r t z := by
      funext j
      unfold gather stream u
      rw [show t+1+backTicks (2*k) m+1+1+2 = t+backTicks (2*k) m+5 by omega]
    rw [suffix_zero,hs'] at hv
    refine Eq.trans ?_ hv
    funext j
    simp only [outputs, slice, zero_add, stored, Store.read]
    congr 1

theorem execution : ExecutionClaim := by
  intro w m r k H D t hm hH room size hclock d hd σ hh z
  let B := (m:ℤ)^k*(H:ℤ)^(2*k)
  have hp : 0 < B := by unfold B; positivity
  have he : B.toNat = m^k * H^(2*k) := by
    apply Int.ofNat_inj.mp
    rw [Int.toNat_of_nonneg hp.le]
    push_cast
    rfl
  have h : Safe w r k D B d := ⟨hp,by rw [cap,he];exact size,hd⟩
  obtain ⟨τ,ht,hout⟩ := execute_all (initial_ready room hh) h t z
  exact ⟨τ,hout,fun _ _ _ v q _ hf => ht.run_eq v q hf hclock⟩

end GaussianTilts.Paper.Signs.Code
