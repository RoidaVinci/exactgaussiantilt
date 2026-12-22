module

public import GaussianTilts.PathMomentSteps
public import GaussianTilts.ScheduleTheorem

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section

namespace GaussianTilts.PathMoment

/-! We retain a witness of the deterministic grid. Its choice is independent
of both signs of the oracle, all step scores and all pilot laws. -/

open GaussianTilts.Path

variable {d N nMin : ℕ} {B ξ c A s t u a b r cu ε C : ℝ} {f : Space d → ℝ}

structure ShortSlot (d N nMin : ℕ) (B ξ c s h : ℝ) (n : ℕ) : Prop where
  segment : Segment B s h n
  large : nMin ≤ n
  lower : 24 ≤ n
  length : h = 1/(n:ℝ)
  rank : 1/(N:ℝ) ≤ s+h
  before : s+h < B
  localTol : ξ ≤ Local.tol d (1/√(n:ℝ))
  small : ξ ≤ 1/(n:ℝ)^2
  latentTol : ξ ≤ tolerance d (B-s-h) c

structure LastSlot (d : ℕ) (B ξ s : ℝ) : Prop where
  segment : Segment B s (B-s) 1
  localTol : ξ ≤ Local.tol d 1
  small : ξ ≤ 1

inductive Plan (d N nMin : ℕ) (B ξ c A : ℝ) : ℝ → ℝ → ℝ → Type where
  | first {s h : ℝ} {n : ℕ} (q : ShortSlot d N nMin B ξ c s h n) :
      Plan d N nMin B ξ c A s (s+h) (A/(n:ℝ)^2)
  | last {s : ℝ} (q : LastSlot d B ξ s) :
      Plan d N nMin B ξ c A s B A
  | join {s u t a b : ℝ} (l : Plan d N nMin B ξ c A s u a)
      (r : Plan d N nMin B ξ c A u t b) :
      Plan d N nMin B ξ c A s t (a+b)
  | mono {s t a b : ℝ} (p : Plan d N nMin B ξ c A s t a) (hab : a ≤ b) :
      Plan d N nMin B ξ c A s t b

theorem rules (hB : 1 < B) (hs : Schedule.Small d B ξ cu) :
    Schedule.Rules (fun s t l _ => Nonempty (Plan d N nMin B ξ c A s t l))
      d N nMin B ξ r A 0 c where
  mono _ _ _ _ _ hab _ h := h.map fun p => .mono p hab
  add _ _ _ _ _ _ _ _ h k := by
    obtain ⟨p⟩ := h
    obtain ⟨q⟩ := k
    exact ⟨.join p q⟩
  terminal h₁ h₂ h₃ :=
    ⟨.last ⟨⟨hB.le,h₁,sub_pos.mpr h₂,by linarith,le_rfl,by simpa using h₃⟩,hs.local_one,hs.le_one⟩⟩
  short H hm hn he hk _ ht h₁ h₂ h₃ :=
    ⟨.first ⟨H,hm,hn,he,hk,ht,h₁,h₂,h₃⟩⟩

theorem plan (G : Schedule.Good A r cu nMin ε N c C)
    (hB : 1 < B) (hξ : 0 ≤ ξ) (htol : ξ ≤ tolerance d B c) :
    Nonempty (Plan d N nMin B ξ c A 0 B (Schedule.loss A)) :=
  G.build hB le_rfl hξ htol (rules hB (G.small (by linarith) hξ htol))

/-- Only individual increments are supplied. Their bound fields follow
from short_local and terminal_local. The step types and measures may vary. -/
structure Leaf (d : ℕ) (f : Space d → ℝ) (B s t a : ℝ) where
  part : Part d
  bound : part.Bound f B s t a

structure Supply (d N nMin : ℕ) (B ξ c : ℝ) (f : Space d → ℝ) where
  short : ∀ {s h : ℝ} {n : ℕ}, ShortSlot d N nMin B ξ c s h n →
    Leaf d f B s (s+h) (coeff/(n:ℝ)^2)
  last : ∀ {s : ℝ}, LastSlot d B ξ s → Leaf d f B s B coeff

def Plan.run (D : Supply d N nMin B ξ c f) :
    {s t a : ℝ} → Plan d N nMin B ξ c A s t a → Part d
  | _,_,_,.first q => (D.short q).part
  | _,_,_,.last q => (D.last q).part
  | _,_,_,.join p q => (p.run D).seq (q.run D)
  | _,_,_,.mono p _ => p.run D

theorem Plan.bound (D : Supply d N nMin B ξ c f) (hf : Measurable f) (hA : 0 < A)
    (p : Plan d N nMin B ξ c A s t a) :
    (p.run D).Bound f B s t (coeff * (a/A)) := by
  induction p with
  | @first s h n q =>
    have hn : 0 < (n:ℝ) := q.segment.npos
    have he : coeff * (A/(n:ℝ)^2/A) = coeff/(n:ℝ)^2 := by field_simp
    rw [he]
    exact (D.short q).bound
  | last q =>
    rw [div_self hA.ne',mul_one]
    exact (D.last q).bound
  | join p q h k =>
    rw [add_div,mul_add]
    exact h.seq k hf
  | mono p hab h =>
    exact h.mono (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hab hA.le)
      coeff_pos.le)

theorem Plan.full (p : Plan d N nMin B ξ c A 0 B (Schedule.loss A))
    (D : Supply d N nMin B ξ c f) (hf : Measurable f) (hA : 0 < A) :
    (p.run D).Bound f B 0 B (3*coeff) := by
  have he : coeff * (Schedule.loss A / A) = 3*coeff := by
    unfold Schedule.loss
    field_simp
  rw [← he]
  exact p.bound D hf hA

theorem scheduled (hA : 1 ≤ A) (hr : 1 ≤ r) (hmin : 24 ≤ nMin)
    (hu : 0 < cu) (he : 0 < ε) :
    ∃ (N : ℕ) (c C : ℝ), Schedule.Good A r cu nMin ε N c C ∧
      ∀ {d : ℕ} {B ξ : ℝ}, 1 < B → 0 ≤ ξ → ξ ≤ tolerance d B c →
        ∃ p : Plan d N nMin B ξ c A 0 B (Schedule.loss A),
          ∀ {f : Space d → ℝ} (D : Supply d N nMin B ξ c f), Measurable f →
            (p.run D).Bound f B 0 B (3*coeff) := by
  obtain ⟨N,c,C,G⟩ := Schedule.schedule hA hr hmin hu he
  refine ⟨N,c,C,G,fun hB hξ ht => ?_⟩
  obtain ⟨p⟩ := plan G hB hξ ht
  exact ⟨p,fun D hf => p.full D hf (zero_lt_one.trans_le hA)⟩

end GaussianTilts.PathMoment
