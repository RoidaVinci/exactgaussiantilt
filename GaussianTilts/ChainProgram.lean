module

public import GaussianTilts.ChainCost

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts

open Allocation
namespace Chain
variable {A X Z F R : Type} [MeasurableSpace A] [MeasurableSpace X]
  [MeasurableSpace Z] [MeasurableSpace F] [MeasurableSpace R]
  {P : Measure Z} {μ : Measure F} {ν : Measure R} {r : ℝ}
variable {Y W G T : Type} [MeasurableSpace Y] [MeasurableSpace W] [MeasurableSpace G] [MeasurableSpace T]
  {Q : Measure W} {μG : Measure G} {νT : Measure T}

theorem branch_yes {x : X} {p q : Program A X Z} {f : A → ℝ}
    {z : Z} {n : ℕ} {B : Set X} (hB : MeasurableSet B)
    (hx : x ∈ B) (h : p.RunsLE f x z n) : (Program.branch B hB p q).RunsLE f x z n := by
  obtain ⟨i,hi,h⟩ := h
  exact ⟨i,hi,h.branch_true hB q hx⟩

theorem branch_no {x : X} {p q : Program A X Z} {f : A → ℝ}
    {z : Z} {n : ℕ} {B : Set X} (hB : MeasurableSet B)
    (hx : x ∉ B) (h : q.RunsLE f x z n) : (Program.branch B hB p q).RunsLE f x z n := by
  obtain ⟨i,hi,h⟩ := h
  exact ⟨i,hi,h.branch_false hB p hx⟩

abbrev FIn (X Z W F G : Type) := X × (Z × W) × F × G
abbrev RIn (X R T : Type) := X × R × T

def f₁ (t : FIn X Z W F G) := (t.1,t.2.1.1,t.2.2.1)
def f₂ (b : X × Z → Y) (t : FIn X Z W F G) := (b (t.1,t.2.1.1),t.2.1.2,t.2.2.2)
def r₁ (t : RIn X R T) := (t.1,t.2.1)
def r₂ [Inhabited Z] (b : X × Z → Y) (t : RIn X R T × Result Z) :=
  (b (t.1.1,fst t.2),t.1.2.2)

theorem f₁_m : Measurable (f₁ (X:=X) (Z:=Z) (W:=W) (F:=F) (G:=G)) :=
  measurable_fst.prodMk (measurable_snd.fst.fst.prodMk measurable_snd.snd.fst)
theorem f₂_m {b : X × Z → Y} (hb : Measurable b) :
    Measurable (f₂ (W:=W) (F:=F) (G:=G) b) :=
  (hb.comp (measurable_fst.prodMk measurable_snd.fst.fst)).prodMk
    (measurable_snd.fst.snd.prodMk measurable_snd.snd.snd)
theorem r₁_m : Measurable (r₁ (X:=X) (R:=R) (T:=T)) :=
  measurable_fst.prodMk measurable_snd.fst
theorem r₂_m [Inhabited Z] {b : X × Z → Y} (hb : Measurable b) :
    Measurable (r₂ (R:=R) (T:=T) b) :=
  (hb.comp (measurable_fst.fst.prodMk (fst_meas.comp measurable_snd))).prodMk
    measurable_fst.snd.snd

namespace Code

variable [Inhabited Z] (D : Code A X Z F R) (E : Code A Y W G T)
    (b : X × Z → Y) (hb : Measurable b)

def after : Program A (RIn X R T × Result Z) (Result (Z × W)) :=
  Program.branch (Prod.snd ⁻¹' success) (success_meas.preimage measurable_snd)
    ((E.reverse.pre (r₂ b) (r₂_m hb)).map (fun t => pair t.1.2 t.2)
      (pair_meas measurable_fst.snd measurable_snd))
    (Program.pure A (fun _ => .inl ()) measurable_const)

/-- The failed branch stops at once. Only a tagged success can call
the suffix, receiving the updated prefix and fresh independent randomness. -/
def seq : Code A X (Z × W) (F × G) (R × T) where
  forward := ((D.forward.pre f₁ f₁_m).pair (E.forward.pre (f₂ b) (f₂_m hb))).post
    (fun t => t.1*t.2) (measurable_fst.mul measurable_snd)
  reverse := (D.reverse.pre r₁ r₁_m).bind (E.after b hb)

variable {b} {D E} {f : A → ℝ} [Nonempty A]

theorem after_runs {x : RIn X R T} {a : Result Z} {c : Result W} {n : ℕ}
    (h : E.reverse.RunsLE f (r₂ b (x,a)) c n) :
    (E.after b hb).RunsLE f (x,a) (pair a c) n := by
  unfold after
  by_cases ha : a ∈ success
  · refine branch_yes _ (show (x,a) ∈ Prod.snd ⁻¹' success from ha) ?_
    have h' : (E.reverse.pre (r₂ b) (r₂_m hb)).RunsLE f (x,a) c n := h
    exact h'.map (g := fun t => pair t.1.2 t.2) (pair_meas measurable_fst.snd measurable_snd)
  · refine branch_no _ (show (x,a) ∉ Prod.snd ⁻¹' success from ha) ?_
    have he : pair a c = .inl () := by cases a <;> simp_all
    rw [he]
    exact ((Program.runs_pure A f (g := fun _ : RIn X R T × Result Z =>
      (Sum.inl () : Result (Z × W))) measurable_const (x,a)).le).mono (Nat.zero_le _)

theorem seqF {x : FIn X Z W F G} {a c : ℝ} {i j : ℕ}
    (h₁ : D.forward.RunsLE f (f₁ x) a i) (h₂ : E.forward.RunsLE f (f₂ b x) c j) :
    (D.seq E b hb).forward.RunsLE f x (a*c) (i+j) := by
  have h₁' : (D.forward.pre f₁ f₁_m).RunsLE f x a i := h₁
  have h₂' : (E.forward.pre (f₂ b) (f₂_m hb)).RunsLE f x c j := h₂
  exact (h₁'.pair h₂').post (g := fun t => t.1*t.2) (measurable_fst.mul measurable_snd)

theorem seqR {x : RIn X R T} {a : Result Z} {c : Result W} {i j : ℕ}
    (h₁ : D.reverse.RunsLE f (r₁ x) a i)
    (h₂ : E.reverse.RunsLE f (r₂ b (x,a)) c j) :
    (D.seq E b hb).reverse.RunsLE f x (pair a c) (i+j) := by
  have h₁' : (D.reverse.pre r₁ r₁_m).RunsLE f x a i := h₁
  exact h₁'.bind (after_runs hb h₂)

end Code
end Chain
end GaussianTilts
