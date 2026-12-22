module

public import GaussianTilts.LatencyRate
public import GaussianTilts.LatencyProposition26
public import GaussianTilts.LatencyProposition28

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Latency

open Paper (E Search Lip Corrector Correction)
open Paper.Search (H base seed q)
open Bounded

namespace Assemble
variable {d K : ℕ} {S : Search d} {f : E d → ℝ} {L B a c η C : ℝ}
    {A : Corrector d} {D : S.Law f L B a c K}

local instance tapeStandard (d : ℕ) :
    StandardBorelSpace (Low.Tape d ⊕ High.Tape) :=
  Program.standardBorel_sum (X:=Low.Tape d) (Y:=High.Tape)

def sampler (L B : ℝ) (S : Search d) (A : Corrector d) : Sampler d :=
  Retry.loop (trial L B S A) (law d L B)

theorem full (R : Correction A D η C) (hL : 0 ≤ L) (hf : Lip L f)
    (hB : 0 < B) (hC : 0 < C) (hc : 0 < c) (hη : 0 < η) :
    Retry.Guarantee (sampler L B S A) f (GaussianTilts.target f)
      (Rate.exponent (Rate.coefficient B C c η) L) := by
  obtain ⟨hv,hv',hc',hη'⟩ := Rate.v_valid hc hη L
  let t := record R hL hf
  exact Retry.loop_correct t.mo t.mw t.my (executes R hL hf)
    (exact_law R hL hf) (enough R hL hf)
    (cost R hL hf hC hv.le hv' hc' hη') (reserve_pos B L)
    (by unfold Rate.exponent; positivity) (Rate.smaller hB hC hc hη L) hv
    (Rate.absorb hB hC hc hη L)

end Assemble

/-- One exact sampler for every nonnegative Lipschitz upper bound.
The same policy has an exponential query moment across the input class. -/
theorem uniform_tail : ∃ k > (0:ℝ), ∀ L : ℝ, 0 ≤ L → ∀ d : ℕ, 0 < d →
    ∃ P : Sampler d, ∀ f, IsInput L f →
      Retry.Guarantee P f (GaussianTilts.target f) (Rate.exponent k L) := by
  obtain ⟨K,a,c,B₁,hK,ha,hc,hB₁,hS⟩ := Paper.proposition26
  obtain ⟨B₂,η,C,_,hη,hC,hA⟩ := Paper.proposition28 K a hK ha
  let B := max B₁ B₂
  have hB : 0 < B := hB₁.trans_le (le_max_left _ _)
  refine ⟨Rate.coefficient B C c η,Rate.pos hB hC hc hη,?_⟩
  intro L hL d hd
  obtain ⟨S,hS⟩ := hS B (le_max_left _ _) L hL d hd
  obtain ⟨A,hA⟩ := hA B (le_max_right _ _) L hL d hd S
  refine ⟨Assemble.sampler L B S A,?_⟩
  intro f hf
  have he := (Paper.lip_iff hL).mpr hf
  obtain ⟨D⟩ := hS f he
  obtain ⟨R⟩ := hA f he c D
  exact Assemble.full R hL he hB hC hc hη

theorem unit_tail : ∃ l > (0:ℝ), ∀ d : ℕ, 0 < d →
    ∃ P : Sampler d, ∀ f, IsInput 1 f → (∀ᵐ t ∂seedLaw, P.Terminates f t) ∧
      seedLaw.map (P.out f) = GaussianTilts.target f ∧
      (∫⁻ t, ENNReal.ofReal (exp (l * P.count f t)) ∂seedLaw) ≤ 2 := by
  obtain ⟨k,_,h⟩ := uniform_tail
  exact ⟨Rate.exponent k 1,by unfold Rate.exponent; positivity,h 1 zero_le_one⟩

end GaussianTilts.Latency
