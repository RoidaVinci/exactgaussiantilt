module

public import GaussianTilts.ProgramFinite

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts

/-! Run a program for a derived scalar oracle using exactly one original
query for every derived query. The new point and the conversion of the
reply may depend measurably on the ordinary input, including stored pilots. -/

namespace Program
variable {A B X Y : Type*} [MeasurableSpace A] [MeasurableSpace B]
  [MeasurableSpace X] [MeasurableSpace Y]
  (p : Program A X Y) (a : X × A → B) (b : (X × A) × ℝ → ℝ)

def converted (p : Program A X Y) (b : (X × A) × ℝ → ℝ) :
    ℕ → X × Replies → Replies
  | 0, _ => fun _ => 0
  | n+1, t =>
    let h := converted p b n t
    let v := p.call t.1 n h
    Function.update h n (Sum.elim (fun u => b ((t.1,u),t.2 n)) (fun _ => 0) v)

theorem measurable_converted (hb : Measurable b) (n : ℕ) :
    Measurable (converted p b n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have hm : Measurable (fun t : X × Replies => p.call t.1 n (converted p b n t)) :=
      p.measurable_call measurable_fst measurable_const ih
    have hl : Measurable (fun v : (X × Replies) × A => b ((v.1.1,v.2),v.1.2 n)) :=
      hb.comp ((measurable_fst.fst.prodMk measurable_snd).prodMk
        ((measurable_pi_apply n).comp measurable_fst.snd))
    have hv := measurable_cases hm hl (measurable_const (a := (0:ℝ)))
    refine Measurable.of_eval fun i => ?_
    by_cases hi : i = n
    · subst i
      simp only [converted,Function.update_self]
      exact hv
    · simp only [converted,Function.update_of_ne hi]
      exact ih.eval

def convertAll (p : Program A X Y) (b : (X × A) × ℝ → ℝ) (v : X × ℕ × Replies) :=
  converted p b v.2.1 (v.1,v.2.2)

theorem measurable_convertAll (hb : Measurable b) :
    Measurable (convertAll p b) := by
  have h : Measurable (fun u : ℕ × (X × Replies) => converted p b u.1 u.2) :=
    measurable_from_prod_countable_right fun i => measurable_converted p b hb i
  exact h.comp (measurable_snd.fst.prodMk (measurable_fst.prodMk measurable_snd.snd))

def translate (ha : Measurable a) (hb : Measurable b) : Program B X Y where
  step v := Sum.map (fun q => a (v.1,q)) id (p.call v.1 v.2.1 (convertAll p b v))
  measurable_step := by
    have hm := p.measurable_call measurable_fst measurable_snd.fst (measurable_convertAll p b hb)
    have hl : Measurable (fun v : (X × ℕ × Replies) × A => Sum.inl (a (v.1.1,v.2)) : _ → Action B Y) :=
      measurable_inl.comp (ha.comp (measurable_fst.fst.prodMk measurable_snd))
    have hr : Measurable (fun v : (X × ℕ × Replies) × (ℕ × Y) => Sum.inr v.2 : _ → Action B Y) :=
      measurable_inr.comp measurable_snd
    convert measurable_cases hm hl hr using 1
    funext v
    cases (p.call v.1 v.2.1 (convertAll p b v)) <;> rfl

variable {p a b} {x : X} {y : Y} {n : ℕ} {f : B → ℝ} {g : A → ℝ}

omit [MeasurableSpace B] in
theorem converted_agrees (hg : ∀ u, g u = b ((x,u),f (a (x,u))))
    {q : ℕ → A} (hq : ∀ i < n, ∀ h, Agrees g q i h → p.call x i h = .inl (q i))
    (i : ℕ) {h : Replies} (hh : Agrees f (fun j => a (x,q j)) (min i n) h) :
    Agrees g q (min i n) (converted p b i (x,h)) := by
  induction i with
  | zero => exact fun _ hj => (by omega)
  | succ i ih =>
    have hp := ih (fun j hj => hh _ (by omega))
    intro j hj
    rw [converted]
    by_cases he : j = i
    · subst j
      have hq' := hq i (by omega) _ (show Agrees g q i (converted p b i (x,h)) from
        fun j hj => hp j (by omega))
      simp only [Function.update_self,hq', Sum.elim_inl, hh i hj,hg]
    · rw [Function.update_of_ne he]
      exact hp j (by omega)

theorem Runs.translate (hp : p.Runs g x y n) (ha : Measurable a) (hb : Measurable b)
    (hg : ∀ u, g u = b ((x,u),f (a (x,u)))) :
    (p.translate a b ha hb).Runs f x y n := by
  obtain ⟨q,hq,hd⟩ := hp
  refine ⟨fun i => a (x,q i), ?_, ?_⟩
  · intro i hi h hh
    have hm := converted_agrees hg hq i (h := h)
      (fun j hj => hh j (by omega))
    rw [min_eq_left hi.le] at hm
    exact congrArg (Sum.map (fun u => a (x,u)) id)
      (hq i hi (converted p b i (x,h)) hm)
  · intro i hi h hh
    have hm := converted_agrees hg hq i (h := h)
      (fun j hj => hh j (by omega))
    rw [min_eq_right hi] at hm
    exact congrArg (Sum.map (fun u => a (x,u)) id)
      (hd i hi (converted p b i (x,h)) hm)

end Program

end GaussianTilts
