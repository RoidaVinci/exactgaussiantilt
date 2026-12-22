module

public import GaussianTilts.ProgramCore

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts

namespace Program
variable {A B X Y W Z : Type*} [MeasurableSpace A] [MeasurableSpace B]
  [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace W] [MeasurableSpace Z]

def shift (n : ℕ) (h : Replies) : Replies := fun i => h (n+i)

theorem measurable_shift {n : W → ℕ} {h : W → Replies}
    (hn : Measurable n) (hh : Measurable h) :
    Measurable (fun w => shift (n w) (h w)) := by
  have hm : Measurable (fun p : Replies × ℕ => shift p.2 p.1) :=
    measurable_from_prod_countable_left fun i =>
      Measurable.of_eval fun j => measurable_pi_apply (i+j)
  exact hm.comp (hh.prodMk hn)

def addCost (n : ℕ) (v : Action A Y) :=
  Sum.map id (fun t : ℕ × Y => (n+t.1,t.2)) v

theorem measurable_addCost {n : W → ℕ} {v : W → Action A Y}
    (hn : Measurable n) (hv : Measurable v) :
    Measurable (fun w => addCost (n w) (v w)) := by
  let l : W × A → Action A Y := fun x => .inl x.2
  let r : W × (ℕ × Y) → Action A Y := fun x => .inr (n x.1 + x.2.1,x.2.2)
  have hl : Measurable l := measurable_inl.comp measurable_snd
  have hr : Measurable r := measurable_inr.comp
    (((hn.comp measurable_fst).add measurable_snd.fst).prodMk measurable_snd.snd)
  convert measurable_cases hv hl hr using 1
  funext w
  cases v w <;> rfl

def resume (q : Program A (X × Y) Z) (v : (X × ℕ × Replies) × (ℕ × Y)) :=
  addCost v.2.1 (q.call (v.1.1,v.2.2) (v.1.2.1 - v.2.1) (shift v.2.1 v.1.2.2))

theorem measurable_resume (q : Program A (X × Y) Z) :
    Measurable (resume q) :=
  measurable_addCost measurable_snd.fst (q.measurable_call
    (measurable_fst.fst.prodMk measurable_snd.snd)
    (measurable_fst.snd.fst.sub measurable_snd.fst)
    (measurable_shift measurable_snd.fst measurable_fst.snd.snd))

/-- Sequence two programs. The second sees both the original parameter and
the first program's result, and only the unused part of the reply stream. -/
def bind (p : Program A X Y) (q : Program A (X × Y) Z) : Program A X Z where
  step u := Sum.elim Sum.inl (fun v => resume q (u,v)) (p.step u)
  measurable_step := measurable_cases (l := fun x => Sum.inl x.2)
    p.measurable_step (measurable_inl.comp measurable_snd) (measurable_resume q)

theorem call_bind (p : Program A X Y) (q : Program A (X × Y) Z)
    (x : X) (i : ℕ) (h : Replies) :
    (p.bind q).call x i h = Sum.elim Sum.inl
      (fun v : ℕ × Y => addCost v.1 (q.call (x,v.2) (i-v.1) (shift v.1 h)))
      (p.call x i h) := rfl

def concat (n : ℕ) (u v : ℕ → A) (i : ℕ) := if i < n then u i else v (i-n)

variable {p : Program A X Y} {q : Program A (X × Y) Z} {x : X} {y : Y} {z : Z}
  {n m : ℕ} {f : A → ℝ} {u v : ℕ → A} {h : Replies} {i : ℕ}

omit [MeasurableSpace A] in
theorem Agrees.left {j : ℕ} (hh : Agrees f (concat n u v) i h) (hji : j ≤ i) (hjn : j ≤ n) :
    Agrees f u j h := by
  intro k hk
  simpa only [concat,ite_eq_left (hk.trans_le hjn)] using hh k (hk.trans_le hji)

omit [MeasurableSpace A] in
theorem Agrees.right {j : ℕ} (hh : Agrees f (concat n u v) i h) (hj : n+j ≤ i) :
    Agrees f v j (shift n h) := by
  intro k hk
  have he := hh (n+k) (by omega)
  simpa only [shift,concat,ite_eq_right (Nat.not_lt.mpr (Nat.le_add_right n k)),
    Nat.add_sub_cancel_left] using he

theorem Runs.bind (hp : p.Runs f x y n) (hq : q.Runs f (x,y) z m) :
    (p.bind q).Runs f x z (n+m) := by
  obtain ⟨u,hu,hd⟩ := hp
  obtain ⟨v,hv,he⟩ := hq
  refine ⟨concat n u v, ?_, ?_⟩
  · intro i hi h hh
    rw [call_bind]
    by_cases hin : i < n
    · rw [hu i hin h (hh.left le_rfl hin.le),concat,ite_eq_left hin]
      rfl
    · rw [hd i (by omega) h (hh.left (by omega) le_rfl),Sum.elim_inr,
        hv (i-n) (by omega) _ (hh.right (by omega)),concat,ite_eq_right hin]
      rfl
  · intro i hi h hh
    rw [call_bind,hd i (by omega) h (hh.left (by omega) le_rfl),Sum.elim_inr,
      he (i-n) (by omega) _ (hh.right le_rfl)]
    rfl

def map (p : Program A X Y) (g : X × Y → Z) (hg : Measurable g) : Program A X Z :=
  p.bind (pure A g hg)

theorem Runs.map [Nonempty A] (hp : p.Runs f x y n)
    {g : X × Y → Z} (hg : Measurable g) :
    (p.map g hg).Runs f x (g (x,y)) n := by
  exact hp.bind (runs_pure A f hg _)

/-- Execute two programs on a common input, collecting both results. -/
def pair (p : Program A X Y) (q : Program A X Z) : Program A X (Y × Z) :=
  p.bind ((q.pre Prod.fst measurable_fst).map
    (fun t : (X × Y) × Z => (t.1.2,t.2)) (measurable_fst.snd.prodMk measurable_snd))

theorem Runs.pair [Nonempty A] {q : Program A X Z} (hp : p.Runs f x y n)
    (hq : q.Runs f x z m) : (p.pair q).Runs f x (y,z) (n+m) := by
  have hq' : (q.pre (Prod.fst : X × Y → X) measurable_fst).Runs f (x,y) z m := hq
  exact hp.bind (hq'.map (measurable_fst.snd.prodMk measurable_snd))

end Program

end GaussianTilts
