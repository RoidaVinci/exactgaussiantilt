module

public import GaussianTilts.MissRamClock

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Set Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Paper.RAM

/-! Adaptive probes of a fixed random table. For every site the first
encounter is independent of its word. Moreover, increasing its word to
the maximal value has no effect before the first positive contribution.
These two facts suffice for a finite counting argument even with adaptive,
real-valued observations. -/

namespace Sites
variable {I H K X : Type} [DecidableEq I]

abbrev Field (I K : Type) := I → K
abbrev Mark (Q : ℕ) (H : Type) := Fin Q × H

structure Reader (I H K X : Type) [DecidableEq I] where
  site : X → H → I
  probe : Field I K → ℕ → X
  active : Field I K → X → H → Prop
  risk : X → H → K → Prop
  top : K
  unique : ∀ x h k ℓ, risk x h k → risk x h ℓ → k = ℓ
  unseen : ∀ t i k n, (∀ j < n, ∀ h, site (probe t j) h ≠ i) →
    probe (Function.update t i k) n = probe t n
  invisible : ∀ t i n, (∀ j < n, ∀ h, site (probe t j) h = i → ¬active t (probe t j) h) →
    probe (Function.update t i top) n = probe t n

namespace Reader
variable (P : Reader I H K X) {Q : ℕ}

def address (t : Field I K) (a : Mark Q H) := P.site (P.probe t a.1.val) a.2

def bad (Q : ℕ) (t : Field I K) :=
  ∃ b : Mark Q H, P.risk (P.probe t b.1.val) b.2 (t (P.address t b)) ∧
    ∀ j < b.1.val, ∀ h, P.site (P.probe t j) h = P.address t b → ¬P.active t (P.probe t j) h

def Witness (t : Field I K) (a b : Mark Q H) :=
  P.risk (P.probe t b.1.val) b.2 (t (P.address t b)) ∧
  (∀ k, P.address (Function.update t (P.address t b) k) a = P.address t b) ∧
  P.probe (Function.update t (P.address t b) P.top) b.1.val = P.probe t b.1.val

theorem witness {t : Field I K} (ht : P.bad Q t) :
    ∃ a b : Mark Q H, P.Witness t a b := by
  classical
  obtain ⟨b,hb,h⟩ := ht
  let i := P.address t b
  have hex : ∃ j : ℕ, ∃ h, P.site (P.probe t j) h = i := ⟨b.1.val,b.2,rfl⟩
  let j := Nat.find hex
  have hj : j ≤ b.1.val := Nat.find_min' hex ⟨b.2,rfl⟩
  obtain ⟨a,ha⟩ := Nat.find_spec hex
  refine ⟨(⟨j,hj.trans_lt b.1.isLt⟩,a),b,hb,?_,P.invisible t _ _ h⟩
  intro k
  change P.site (P.probe (Function.update t i k) j) a = i
  rw [P.unseen t i k j (fun l hl g he => Nat.find_min hex hl ⟨g,he⟩)]
  exact ha

theorem recover {t u : Field I K} {a b : Mark Q H} {k ℓ : K}
    (ht : P.Witness t a b) (hu : P.Witness u a b)
    (he : Function.update t (P.address t b) k = Function.update u (P.address u b) ℓ) :
    t = u ∧ k = ℓ := by
  have hi : P.address t b = P.address u b :=
    (ht.2.1 k).symm.trans ((congrArg (fun v => P.address v a) he).trans (hu.2.1 ℓ))
  rw [← hi] at he
  have hp : P.probe t b.1.val = P.probe u b.1.val := by
    have hh := congrArg (fun v => Function.update v (P.address t b) P.top) he
    simp only [Function.update_idem] at hh
    rw [← ht.2.2,← hu.2.2,← hi,hh]
  have hk := ht.1
  rw [hp] at hk
  have hval := P.unique _ _ _ _ hk hu.1
  constructor
  · ext i
    by_cases h : i = P.address t b
    · rw [h]
      simpa only [← hi] using hval
    · simpa only [Function.update_of_ne h] using congrFun he i
  · simpa only [Function.update_self] using congrFun he (P.address t b)

theorem embeds (Q : ℕ) :
    Nonempty (({t // P.bad Q t} × K) ↪ (Field I K × Mark Q H × Mark Q H)) := by
  classical
  choose a b hab using fun t : {t // P.bad Q t} => P.witness t.property
  let f : {t // P.bad Q t} × K → Field I K × Mark Q H × Mark Q H :=
    fun z => (Function.update z.1.val (P.address z.1.val (b z.1)) z.2,a z.1,b z.1)
  refine ⟨⟨f,?_⟩⟩
  rintro ⟨t,k⟩ ⟨u,ℓ⟩ he
  change (Function.update t.val (P.address t.val (b t)) k,a t,b t) =
    (Function.update u.val (P.address u.val (b u)) ℓ,a u,b u) at he
  obtain ⟨he,he'⟩ := Prod.mk.inj he
  obtain ⟨ha,hb⟩ := Prod.mk.inj he'
  have ht := hab t
  rw [ha,hb] at ht
  rw [hb] at he
  obtain ⟨h₁,h₂⟩ := P.recover ht (hab u) he
  exact Prod.ext (Subtype.ext h₁) h₂

theorem count [Fintype I] [Fintype H] [Fintype K] (Q : ℕ) [DecidablePred (P.bad Q)] :
    Fintype.card {t // P.bad Q t} * Fintype.card K ≤
      Fintype.card (Field I K) * (Q*Fintype.card H)^2 := by
  obtain ⟨e⟩ := P.embeds Q
  simpa only [Mark,Fintype.card_prod,Fintype.card_fin,sq] using Fintype.card_le_of_embedding e

end Reader
end Sites
end GaussianTilts.Paper.RAM
