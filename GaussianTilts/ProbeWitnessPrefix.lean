module

public import GaussianTilts.ProbeWitnessSpec
public import GaussianTilts.BalancedExplicit

@[expose] public section

/-! Query prefixes for finite blocks and for a succession of cost-free failures. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal
noncomputable section
namespace GaussianTilts.Paper.Balanced.Wrapper.First

open Arc Allocation.Restart
open scoped GaussianTilts.Program
set_option synthInstance.maxSize 4096

section Prefix

variable {Q X Y Z : Type} [MeasurableSpace Q] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace Z] {x : X} {r : ℕ} {h : Replies} {a : Q}
    {p : Program Q X Y}

theorem post_query {g : Y → Z} {hg : Measurable g}
    (hp : p.call x r h = .inl a) : (p.post g hg).call x r h = .inl a :=
  congrArg (Sum.map id (fun z : ℕ × Y => (z.1,g z.2))) hp

theorem bind_query {q : Program Q (X × Y) Z} (hp : p.call x r h = .inl a) :
    (p.bind q).call x r h = .inl a := by
  rw [Program.call_bind,hp]
  rfl

/-- Each one-call program reads a fixed point for its first request and
returns without further calls. Its output need not be the unmodified reply. -/
theorem collect_query {n : ℕ} {f : Fin n → Program Q X Y} {u : Fin n → Q}
    (h₀ : ∀ j h, (f j).call x 0 h = .inl (u j))
    (h₁ : ∀ j k h, ∃ y, (f j).call x (k+1) h = .inr (1,y))
    (j : Fin n) (h : Replies) :
    (Program.collectFin n f).call x j.val h = .inl (u j) := by
  induction n generalizing h with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    rw [Program.collectFin]
    apply post_query
    rw [Program.pair,Program.call_bind]
    cases j using Fin.cases with
    | zero => rw [Fin.val_zero,h₀]; rfl
    | succ j =>
      obtain ⟨y,hy⟩ := h₁ 0 j.val h
      rw [Fin.val_succ,hy,Sum.elim_inr,Nat.add_sub_cancel]
      have ht := ih (f := fun k => f k.succ) (u := fun k => u k.succ)
        (fun k => h₀ k.succ) (fun k => h₁ k.succ) j (Program.shift 1 h)
      rw [Program.map,Program.call_bind]
      change Program.addCost 1 (Sum.elim _ _ ((Program.collectFin n _).call x _ _)) = _
      rw [ht]
      rfl

/-- A zero-query failure does not change the prefix of the next attempt. -/
theorem repeat_query [Nonempty Q] {P : Program Q X (Unit ⊕ Y)} {t : ℕ → X} {n : ℕ}
    (hz : ∀ i < n, ∀ k u, P.call (t i) k u = .inr (0,.inl ()))
    (hp : P.call (t n) r h = .inl a) : P.repeatTrials.call t r h = .inl a := by
  let p := fun i => P.pre (fun s : ℕ → X => s i) (measurable_pi_apply i)
  let U := Program.unroll (Program.retryInit Q (ℕ → X) Y) (Program.retryStep p)
  have hu (m : ℕ) (hm : m ≤ n) : (U m).call t r h = .inr (0,.inl ()) := by
    induction m with
    | zero => rfl
    | succ m ih =>
      change ((U m).bind _).call t r h = _
      rw [Program.call_bind,ih (by omega),Sum.elim_inr]
      change Program.addCost 0 (P.call (t m) (r-0) (Program.shift 0 h)) = _
      rw [hz m hm]
      rfl
  have he : (U (n+1)).call t r h = .inl a := by
    change ((U n).bind _).call t r h = _
    rw [Program.call_bind,hu n le_rfl,Sum.elim_inr]
    change Program.addCost 0 (P.call (t n) (r-0) (Program.shift 0 h)) = _
    rw [Nat.sub_zero,show Program.shift 0 h = h by ext j; simp [Program.shift],hp]
    rfl
  have hr : (U (n+1)).call t r h ∈ Program.ready Q Unit Y := he.symm ▸ Program.query_ready a
  exact (Program.until_call hr).trans (congrArg Program.finish he)

end Prefix

variable {d : ℕ}

theorem panel_query (i : ℕ) (w : Panel d i) (j : Fin (size fast i)) (h : Replies) :
    (readPanel i).call w j.val h = .inl (request i j w) := by
  apply post_query
  exact collect_query (f := readOne i) (u := fun k => request i k w)
    (fun _ _ => rfl) (fun _ k h => ⟨_,rfl⟩) j h

theorem leaf_query (i : ℕ) (b : Bool) (w : Branch d i) (j : Fin (size fast i)) (h : Replies) :
    (leaf i b).call w j.val h = .inl (request i j (markedPanel i w)) := by
  apply bind_query
  apply bind_query
  exact panel_query i (markedPanel i w) j h

theorem ordinary_query {p : Plan} (hp : p.Valid) (v : Leave.Ordinary d (Forward d)) (h : Replies) :
    ∃ x, (Leave.ordinary hp (primitives d)).call v 0 h = .inl (.inl x) := by
  let e := Fintype.equivFin Leave.Index
  let j : Fin (Fintype.card Leave.Index) := ⟨0,by simp [Leave.Index]⟩
  refine ⟨v.1.1 (e.symm j),?_⟩
  apply bind_query
  change (Leave.inspect hp d).call v.1 0 h = _
  apply bind_query
  unfold Leave.calls Program.collect
  apply post_query
  exact collect_query (u := fun k => Sum.inl (v.1.1 (e.symm k)))
    (fun _ _ => rfl) (fun _ k h => ⟨_,rfl⟩) j h

end GaussianTilts.Paper.Balanced.Wrapper.First
