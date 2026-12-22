module

public import GaussianTilts.Additional
public import GaussianTilts.JointDecision
public import GaussianTilts.JointBudget

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Joint

open Pilot Transport

open Paper

/-- The complete capped construction uses a unit-scale sampler, uniformly
over the observed posterior, and the amplified normalizer pilot. -/
theorem upper (h : ∃ l > (0:ℝ), ∀ d : ℕ, 0 < d →
    ∃ P : Sampler d, ∀ f, IsInput 1 f → (∀ᵐ t ∂seedLaw, P.Terminates f t) ∧
      seedLaw.map (P.out f) = target f ∧
      (∫⁻ t, ENNReal.ofReal (exp (l * P.count f t)) ∂seedLaw) ≤ 2) :
    JointUpperClaim := by
  obtain ⟨l,hl,h⟩ := h
  obtain ⟨A,hA,hp⟩ := amplified
  refine ⟨coefficient l A + 1,add_pos (coefficient_pos hl hA) zero_lt_one,?_⟩
  intro L ε hL he hu
  have hL' : 0 ≤ L := by linarith
  have hz := one_le_z he hu
  refine ⟨budget l A L ε,?_,?_⟩
  · intro d hd
    obtain ⟨P,hP⟩ := h d hd
    obtain ⟨S⟩ := exists_source hl P hP
    obtain ⟨p,hp⟩ := hp L ε hL he hu d hd
    let alg := decision (S.algorithm p L ε)
    refine ⟨alg.cut (budget l A L ε) 0,alg.cut_capped _ _,?_⟩
    intro f hf
    have hi := (lip_iff hL').mp hf
    obtain ⟨y,N,hy,hN,ht,hb,ha⟩ := hp f hi
    obtain ⟨U,hm,hu'⟩ := pilot_execution hl.le hy hN ht hb ha
    exact S.solves hL (hi.observed le_rfl le_rfl) hl.le hm hu' he hu _ (budget_lower hl hz A L)
  · rw [← scale_sq hL']
    exact budget_upper hl hA hz L

end GaussianTilts.Joint
