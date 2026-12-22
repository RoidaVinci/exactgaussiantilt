module

public import GaussianTilts.MissRamArithmetic

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Set Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Paper.RAM

/-! Compositional, exact-tick semantics for an arithmetic subroutine.
It stays within the clock whenever its initial offset plus its cost
does not exceed the tape size. -/
variable {w : ℕ}

inductive Exec (z : Tape w) : ℕ → Cmd → Store w → Store w → ℕ → Prop
  | skip {t σ} : Exec z t .skip σ σ 1
  | put {t σ x y i n} (hx : (Expr.eval σ x).val = i) (hy : (Expr.eval σ y).val = n) :
      Exec z t (.put x y) σ (σ.put i n) 1
  | draw {t σ x i} (hx : (Expr.eval σ x).val = i) :
      Exec z t (.draw x) σ (σ.put i (z (word w t)).val) 1
  | seq {t σ τ ρ a b m n} (ha : Exec z (t+1) a σ τ m)
      (hb : Exec z (t+1+m) b τ ρ n) : Exec z t (.seq a b) σ ρ (m+n+1)
  | yes {t σ τ e a b n} (he : (Expr.eval σ e).val ≠ 0) (ha : Exec z (t+1) a σ τ n) :
      Exec z t (.branch e a b) σ τ (n+1)
  | no {t σ τ e a b n} (he : (Expr.eval σ e).val = 0) (hb : Exec z (t+1) b σ τ n) :
      Exec z t (.branch e a b) σ τ (n+1)
  | stop {t σ e a} (he : (Expr.eval σ e).val = 0) : Exec z t (.loop e a) σ σ 1
  | step {t σ τ ρ e a m n} (he : (Expr.eval σ e).val ≠ 0)
      (ha : Exec z (t+1) a σ τ m) (hb : Exec z (t+1+m) (.loop e a) τ ρ n) :
      Exec z t (.loop e a) σ ρ (m+n+1)

namespace Exec
variable {z : Tape w} {t m : ℕ} {p : Cmd} {σ τ : Store w}

theorem positive (h : Exec z t p σ τ m) : 0 < m := by
  cases h <;> omega

theorem put_at (t : ℕ) {x : Expr} {i n : ℕ} (hi : i < 2^w) (hx : (x.eval σ).val = n) :
    Exec z t (.put (.lit i) x) σ (σ.put i n) 1 := .put (eval_lit σ hi) hx

theorem draw_at (t : ℕ) {i : ℕ} (hi : i < 2^w) :
    Exec z t (.draw (.lit i)) σ (σ.put i (z (word w t)).val) 1 := .draw (eval_lit σ hi)

theorem run_eq {d M N : ℕ} (v : CodePoint d M → Code N)
    (h : Exec z t p σ τ m) (q : ℕ) {fuel : ℕ} (hf : m ≤ fuel) (ht : t+m ≤ 2^w) :
    run v z fuel p ⟨σ,t,q,none⟩ = ⟨τ,t+m,q,none⟩ := by
  induction h generalizing fuel with
  | @skip t σ =>
    cases fuel with
    | zero => omega
    | succ n => simp [run,show ¬2^w ≤ t by omega]
  | @put t σ x y i n hx hy =>
    cases fuel with
    | zero => omega
    | succ k =>
      simp [run,show ¬2^w ≤ t by omega,word_eq hx,word_eq hy,State.write,Store.put]
  | @draw t σ x i hx =>
    cases fuel with
    | zero => omega
    | succ k =>
      have h' : z (word w t) = word w (z (word w t)).val := word_eq rfl
      simp only [run,Option.isSome_none,Bool.false_eq_true,false_or,
        show ¬2^w ≤ t by omega,ite_false,word_eq hx,State.write,Store.put]
      rw [← h']
  | @seq t σ τ ρ a b m n ha hb iha ihb =>
    cases fuel with
    | zero => omega
    | succ k =>
      simp only [run,Option.isSome_none,Bool.false_eq_true,false_or,
        show ¬2^w ≤ t by omega,ite_false]
      rw [iha (by omega) (by omega),ihb (by omega) (by omega),
        show t+1+m+n = t+(m+n+1) by omega]
  | @yes t σ τ e a b n he ha iha =>
    cases fuel with
    | zero => omega
    | succ k =>
      simp only [run,Option.isSome_none,Bool.false_eq_true,false_or,
        show ¬2^w ≤ t by omega,ite_false,he]
      rw [iha (by omega) (by omega),show t+1+n = t+(n+1) by omega]
  | @no t σ τ e a b n he hb ihb =>
    cases fuel with
    | zero => omega
    | succ k =>
      simp only [run,Option.isSome_none,Bool.false_eq_true,false_or,
        show ¬2^w ≤ t by omega,ite_false,he,ite_true]
      rw [ihb (by omega) (by omega),show t+1+n = t+(n+1) by omega]
  | @stop t σ e a he =>
    cases fuel with
    | zero => omega
    | succ k => simp [run,show ¬2^w ≤ t by omega,he]
  | @step t σ τ ρ e a m n he ha hb iha ihb =>
    cases fuel with
    | zero => omega
    | succ k =>
      simp only [run,Option.isSome_none,Bool.false_eq_true,false_or,
        show ¬2^w ≤ t by omega,ite_false,he]
      rw [iha (by omega) (by omega),ihb (by omega) (by omega),
        show t+1+m+n = t+(m+n+1) by omega]

end Exec
end GaussianTilts.Paper.RAM
