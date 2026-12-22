module

public import GaussianTilts.MissRamAdaptiveTape

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Set Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Paper.RAM.Sites

/-! Lazy generation of a fixed independent random field. At each stage,
the address batch depends only on past answers. A fresh word is taken for
every address, and on a repeat the old word is returned and the new one
is discarded. Thus the draw budget is deterministic even with collisions. -/

open scoped Classical
variable {I H K : Type} {n q : ℕ}

structure Batch (I H K : Type) (n : ℕ) where
  addr : Field I K → Mark n H → I
  distinct : ∀ T i, Function.Injective (fun h => addr T (i,h))
  past : ∀ T U i, (∀ j < i, ∀ h, inspect addr T (j,h) = inspect addr U (j,h)) →
    ∀ h, addr T (i,h) = addr U (i,h)

namespace Batch
variable (A : Batch I H K n)

abbrev Padded (I H K : Type) (n : ℕ) := Field (I ⊕ Mark n H) K

def base (T : Padded I H K n) := T ∘ Sum.inl

def seen (T : Field I K) (b : Mark n H) :=
  ∃ j < b.1, ∃ h, A.addr T (j,h) = A.addr T b

def padded (T : Padded I H K n) (b : Mark n H) :=
  if A.seen (base T) b then Sum.inr b else Sum.inl (A.addr (base T) b)

theorem injective (T : Padded I H K n) : Function.Injective (A.padded T) := by
  rintro ⟨i,h⟩ ⟨j,g⟩ h₀
  unfold padded at h₀
  split_ifs at h₀ with h₁ h₂ h₃
  · exact Sum.inr.inj h₀
  · have he := Sum.inl.inj h₀
    rcases lt_trichotomy i j with hij|hij|hij
    · exact False.elim (h₃ ⟨i,hij,h,he⟩)
    · subst j;exact congrArg _ (A.distinct _ _ he)
    · exact False.elim (h₁ ⟨j,hij,g,he.symm⟩)

theorem seen_iff {T U : Field I K} {b : Mark n H}
    (hb : ∀ j ≤ b.1, ∀ h, A.addr T (j,h) = A.addr U (j,h)) :
    A.seen T b ↔ A.seen U b := by
  rcases b with ⟨i,h⟩
  have h₀ := hb i le_rfl h
  constructor
  · rintro ⟨j,hj,g,he⟩
    exact ⟨j,hj,g,(hb j hj.le g).symm.trans (he.trans h₀)⟩
  · rintro ⟨j,hj,g,he⟩
    exact ⟨j,hj,g,(hb j hj.le g).trans (he.trans h₀.symm)⟩

theorem restore {T U : Padded I H K n}
    (he : inspect A.padded T = inspect A.padded U) :
    ∀ i h, A.addr (base T) (i,h) = A.addr (base U) (i,h) ∧
      inspect A.addr (base T) (i,h) = inspect A.addr (base U) (i,h) := by
  intro i
  have hwf : WellFounded ((·<·) : Fin n → Fin n → Prop) := wellFounded_lt
  induction i using hwf.induction with
  | h i ih =>
    have hx := A.past (base T) (base U) i (fun j hj g => (ih j hj g).2)
    have hl : ∀ j ≤ i, ∀ g, A.addr (base T) (j,g) = A.addr (base U) (j,g) := by
      intro j hj g
      rcases hj.eq_or_lt with h|h
      · subst j;exact hx g
      · exact (ih j h g).1
    intro h
    refine ⟨hx h,?_⟩
    by_cases hs : A.seen (base T) (i,h)
    · obtain ⟨j,hj,g,hg⟩ := hs
      have hz := (ih j hj g).2
      have hw := (ih j hj g).1
      unfold inspect at hz ⊢
      simp only [Function.comp_apply] at hz ⊢
      rw [← hx h,← hg,hw]
      rw [hw] at hz
      exact hz
    · have hn := mt (A.seen_iff (b := (i,h)) hl).mpr hs
      have hz := congrFun he (i,h)
      simp only [inspect,Function.comp_apply,padded,ite_eq_right hs,ite_eq_right hn] at hz
      exact hz

theorem determined {T U : Padded I H K n}
    (he : inspect A.padded T = inspect A.padded U) : A.padded T = A.padded U := by
  have h := A.restore he
  funext b
  have hx := A.seen_iff (T := base T) (U := base U) (b := b)
    (fun j _ g => (h j g).1)
  simp only [padded,hx,(h b.1 b.2).1]

variable [Fintype I] [Fintype H]

theorem stream_law (A : Batch I H (Reg q) n) :
    MeasurePreserving (inspect A.padded) (fieldLaw (I ⊕ Mark n H) q) (fieldLaw (Mark n H) q) :=
  inspect_law A.padded A.injective (fun _ _ => A.determined)

theorem field_law :
    MeasurePreserving (base (I := I) (H := H) (n := n))
      (fieldLaw (I ⊕ Mark n H) q) (fieldLaw I q) :=
  extract_law Sum.inl_injective q

end Batch
end GaussianTilts.Paper.RAM.Sites
