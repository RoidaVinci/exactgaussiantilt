module

public import GaussianTilts.FixedRadiusCap
public import GaussianTilts.PaperMinimax

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Fixed

/-- Appendix B, p. 11. The lower bound holds in the dimension of the
input, with a common threshold on L valid for all positive dimensions. -/
theorem finite_bound : ∀ᶠ L : ℝ in atTop, ∀ d : ℕ, 0 < d → ∀ h t ε : ℝ,
    0 < h → 0 < t → t*(√d+15*L) ≤ h*(√d-12*L) → 0 < mass L h →
    ENNReal.ofReal ((1 - (Phi h + err L)/mass L h - ε)/(tail t + err L)) ≤
      Paper.best (d:=d) L 1 (fun f => Paper.TV f ε) + 1 := by
  filter_upwards [eventually_ge_atTop (1:ℝ)] with L hL
  intro d hd h t ε hh ht he hz
  have hL₀ : 0 ≤ L := zero_le_one.trans hL
  have hpos := add_pos (tail_pos t) (err_pos L)
  rw [Paper.best_eq hL₀ zero_lt_one _ (fun P : Sampler d => Accurate P L ε)
    (fun _ => Paper.accuracy_iff), ← tsub_le_iff_right]
  refine le_iInf fun P => le_iInf fun hP => ?_
  rw [tsub_le_iff_right, ENNReal.ofReal_div_of_pos hpos,
    ENNReal.div_le_iff (by positivity) ENNReal.ofReal_ne_top]
  refine le_trans (hidden_sampler (ν := gaussian d) P hP
    (hiddenCap_measurable d h (√d+15*L)) (hit_bound hL hh ht he) ?_)
    (mul_le_mul_left (add_le_add (cost_le_worst P (input_zero d L)) le_rfl) _)
  filter_upwards [norm_unitDir_ae hd] with g hg
  exact ⟨capPotential L h (√d+15*L) (unitDir g),cap_lipschitz hL₀ hg,
    fun _ hm => cap_vanishes hm,probability_lower hL hg hz⟩

end GaussianTilts.Fixed
