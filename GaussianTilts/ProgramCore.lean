module

public import GaussianTilts.Oracle

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts

/-! Adaptive programs, independent of the unknown scalar oracle.

A program may read an ordinary measurable parameter X, which includes its
random tape. With n replies available it either asks for a point of A, or
returns a value and the number of replies consumed. The certificate Runs
requires the same behavior under every extension of a valid prefix.
It is therefore safe to use unread replies for subsequent programs. -/

abbrev Replies := ℕ → ℝ
abbrev Action (A Y : Type*) := A ⊕ (ℕ × Y)

structure Program (A X Y : Type*) [MeasurableSpace A] [MeasurableSpace X] [MeasurableSpace Y] where
  step : X × ℕ × Replies → Action A Y
  measurable_step : Measurable step

namespace Program
variable {A B X Y W Z : Type*} [MeasurableSpace A] [MeasurableSpace B]
  [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace W] [MeasurableSpace Z]

abbrev call (p : Program A X Y) (x : X) (n : ℕ) (h : Replies) :=
  p.step (x,n,h)

theorem measurable_call (p : Program A X Y) {u : W → X} {n : W → ℕ} {h : W → Replies}
    (hu : Measurable u) (hn : Measurable n) (hh : Measurable h) :
    Measurable (fun w => p.call (u w) (n w) (h w)) :=
  p.measurable_step.comp (hu.prodMk (hn.prodMk hh))

def Agrees (f : A → ℝ) (q : ℕ → A) (i : ℕ) (h : Replies) : Prop :=
  ∀ j < i, h j = f (q j)

/-- All valid prefixes shorter than n request exactly the indicated next
point. The full prefix already fixes the value and its cost, even when
surplus replies are available. This is a pathwise statement. -/
def Runs (p : Program A X Y) (f : A → ℝ) (x : X) (y : Y) (n : ℕ) : Prop :=
  ∃ q : ℕ → A,
    (∀ i < n, ∀ h, Agrees f q i h → p.call x i h = .inl (q i)) ∧
    (∀ i ≥ n, ∀ h, Agrees f q n h → p.call x i h = .inr (n,y))

variable {p : Program A X Y} {x : X} {y : Y} {n : ℕ} {f : A → ℝ}

theorem Runs.unique {z : Y} {m : ℕ}
    (h₁ : p.Runs f x y n) (h₂ : p.Runs f x z m) : n = m ∧ y = z := by
  obtain ⟨q,hq,hd⟩ := h₁
  obtain ⟨u,hu,hv⟩ := h₂
  let h : Replies := fun i => f (q i)
  have ha (i : ℕ) : Agrees f q i h := fun _ _ => rfl
  have hb (i : ℕ) (hi : i ≤ min n m) : Agrees f u i h := by
    induction i with
    | zero => exact fun _ h => (Nat.not_lt_zero _ h).elim
    | succ i ih =>
      have h' := ih (by omega)
      intro j hj
      by_cases hj' : j = i
      · subst j
        exact congrArg f (Sum.inl.inj ((hq i (by omega) h (ha i)).symm.trans
          (hu i (by omega) h h')))
      · exact h' _ (by omega)
  rcases lt_trichotomy n m with hlt|he|hgt
  · have hne := (hd n le_rfl h (ha n)).symm.trans (hu n hlt h (hb n (by omega)))
    contradiction
  · subst m
    have e := (hd n le_rfl h (ha n)).symm.trans (hv n le_rfl h (hb n (by omega)))
    exact ⟨rfl, (Prod.mk.inj (Sum.inr.inj e)).2⟩
  · have hne := (hv m le_rfl h (hb m (by omega))).symm.trans (hq m hgt h (ha m))
    contradiction

/-- Eliminate a sum together with a measurable parameter. -/
theorem measurable_cases {e : W → A ⊕ B} {l : W × A → Z} {r : W × B → Z}
    (he : Measurable e) (hl : Measurable l) (hr : Measurable r) :
    Measurable fun w => Sum.elim (fun a => l (w,a)) (fun b => r (w,b)) (e w) := by
  have hm := (hl.sumElim hr).comp ((MeasurableEquiv.prodSumDistrib W A B).measurable.comp
    (measurable_id.prodMk he))
  convert hm using 1
  funext w
  simp only [Function.comp_apply,id_eq]
  cases e w <;> rfl

/-- No oracle call. -/
def pure (A : Type*) [MeasurableSpace A] (g : X → Y) (hg : Measurable g) : Program A X Y where
  step p := .inr (0,g p.1)
  measurable_step := measurable_inr.comp (measurable_const.prodMk (hg.comp measurable_fst))

theorem runs_pure (A : Type*) [MeasurableSpace A] [Nonempty A] (f : A → ℝ)
    {g : X → Y} (hg : Measurable g) (x : X) :
    (pure A g hg).Runs f x (g x) 0 := by
  obtain ⟨a⟩ := ‹Nonempty A›
  exact ⟨fun _ => a, fun _ hi => (Nat.not_lt_zero _ hi).elim, fun _ _ _ _ => rfl⟩

/-- Exactly one scalar oracle call. -/
def query (a : X → A) (ha : Measurable a) : Program A X ℝ where
  step p := if p.2.1 = 0 then .inl (a p.1) else .inr (1,p.2.2 0)
  measurable_step := Measurable.ite (measurable_snd.fst (measurableSet_singleton 0))
    (measurable_inl.comp (ha.comp measurable_fst))
    (measurable_inr.comp (measurable_const.prodMk (measurable_snd.snd.eval)))

theorem runs_query (f : A → ℝ) {a : X → A} (ha : Measurable a) (x : X) :
    (query a ha).Runs f x (f (a x)) 1 := by
  refine ⟨fun _ => a x,?_,?_⟩
  · intro i hi h _
    simp [query,call,show i = 0 by omega]
  · intro i hi h hh
    simp [query,call,show i ≠ 0 by omega,hh 0 (by omega)]

/-- Repackage the ordinary input, including random tapes. -/
def pre (p : Program A X Y) (g : W → X) (hg : Measurable g) : Program A W Y where
  step z := p.step (g z.1,z.2)
  measurable_step := p.measurable_step.comp ((hg.comp measurable_fst).prodMk measurable_snd)

theorem Runs.pre {g : W → X} (hg : Measurable g) {w : W}
    (h : p.Runs f (g w) y n) : (p.pre g hg).Runs f w y n := h

/-- Apply a measurable function to the report with no extra queries. -/
def post (p : Program A X Y) (g : Y → Z) (hg : Measurable g) : Program A X Z where
  step z := Sum.map id (fun q : ℕ × Y => (q.1,g q.2)) (p.step z)
  measurable_step := (measurable_id.sumMap (measurable_fst.prodMk
    (hg.comp measurable_snd))).comp p.measurable_step

theorem Runs.post (h : p.Runs f x y n) {g : Y → Z} (hg : Measurable g) :
    (p.post g hg).Runs f x (g y) n := by
  obtain ⟨q,hq,hd⟩ := h
  refine ⟨q,?_,?_⟩
  · intro i hi u hu
    exact congrArg (Sum.map id (fun q : ℕ × Y => (q.1,g q.2))) (hq i hi u hu)
  · intro i hi u hu
    exact congrArg (Sum.map id (fun q : ℕ × Y => (q.1,g q.2))) (hd i hi u hu)

end Program

end GaussianTilts
