module

public import GaussianTilts.PaperResultsProof

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts

namespace Paper
open Set

variable {d : ℕ} {Y : Type} [MeasurableSpace Y] {ρ : E d → Y}
  {a η L ε r D D' : ℝ}

/-- No real-valued query is exposed to the table. All calls present an
integer tuple and every run has exactly the charged transcript length. -/
theorem grid_algorithm (h : Grid.Rounded d a η L ε r D ρ)
    (hL : 0 ≤ L) (hD : D ≤ D') : OnGrid a η L ε r D' ρ := by
  obtain ⟨p,hp⟩ := h
  refine ⟨readProgram p,fun f hf reply he => ?_⟩
  obtain ⟨g,N,hg,hN,hend,ht,hc⟩ := hp f ((lip_iff hL).mp hf) reply he
  refine ⟨g,N,hg,hN,hend.mono (fun _ hv => readProgram_ends hv),ht,?_⟩
  exact hc.trans (ENNReal.ofReal_mono hD)

/-- Corollary 15 with the common rounding map, and its dyadic consequence
uniform over L ≥ 0 and all requested TV errors in (0,1]. -/
theorem corollary10 : RoundingClaim := by
  intro r hr
  constructor
  · obtain ⟨c,D,hc,hD,h⟩ := GaussianTilts.corollary10 hr
    refine ⟨c,D,hc,hD,?_⟩
    intro d a η L B ha hη hL hB b ht Y _ ρ hρ
    refine grid_algorithm (h ha hη hL hB ht hρ) hL ?_
    rw [scale,mul_assoc]
  · obtain ⟨K,D,hK,hD,h⟩ := GaussianTilts.fractional_bits hr
    refine ⟨K,D * (2 * Real.exp (1/8)),hK,by positivity,?_⟩
    intro d L ε hd hL hε hε'
    obtain ⟨n,hn,hp⟩ := h hd hL hε hε'
    refine ⟨n,hn,?_⟩
    intro Y _ ρ hρ
    refine grid_algorithm (hp hρ) hL ?_
    rw [mul_assoc _ (1+L),← scale_sq hL,mul_assoc D]
    exact mul_le_mul_of_nonneg_left (Grid.publicBudget_scale hL) hD.le

end Paper
end GaussianTilts
