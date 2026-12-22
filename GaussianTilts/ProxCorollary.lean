module

public import GaussianTilts.ProxRates
public import GaussianTilts.ProxFinite
public import GaussianTilts.Additional
public import GaussianTilts.BalancedExplicit

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Paper.Prox

open Pilot
open scoped MeasureTheory

open GaussianTilts.Paper.Balanced

theorem relaxation : Relaxation := by
  intro d hd G hG V h K hM hK α ha
  obtain ⟨_,_,_,_,hb⟩ := spectral_gap d hd G hG V h K hM hK
  obtain ⟨_,hl,hu,hα⟩ := hb α ha
  have ht := ha.1
  have hp := lt_of_lt_of_le (by positivity : (0:ℝ) < α/(G^2+α)) hl
  have hs : α ≤ G^2 := hα.trans (div_le_self (sq_nonneg _) (by exact_mod_cast hd))
  refine ⟨max_le ?_ ?_,?_⟩
  · have he := one_div_le_one_div_of_le hp (hu.trans (min_le_left _ _))
    rw [one_div,one_div,inv_div] at he
    exact he
  · have he := one_div_le_one_div_of_le hp (hu.trans (min_le_right _ _))
    rw [one_div,one_div,one_div,inv_inv] at he
    exact he
  · have he := one_div_le_one_div_of_le (by positivity) hl
    rw [one_div,one_div,inv_div] at he
    exact he.trans (div_le_div_of_nonneg_right (by linarith) ht.le)

theorem explicit_simulation (rearrange : Ehrhard) (comparison : Pinelis)
    (contract : Caffarelli) (ls : Gross) : Simulation :=
  simulation (Wrapper.theorem2 rearrange comparison contract ls)

theorem corollary (rearrange : Ehrhard) (comparison : Pinelis)
    (contract : Caffarelli) (ls : Gross) (hc : ConvexStep) (hr : RenyiDecay) : Corollary := by
  have hs := explicit_simulation rearrange comparison contract ls
  exact ⟨hs,kernel,kl hc,chi_contraction,spectral_gap,relaxation,kl_work hc hs,renyi_work hr hs⟩

end GaussianTilts.Paper.Prox
