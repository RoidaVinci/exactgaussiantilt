module

public import GaussianTilts.ShortNumbers

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts

namespace ShortStep
open Step

open scoped GaussianTilts.Program

/- The short interval is produced by a *single* pair of programs before
the observed potential is selected. Its constants do not depend on the
dimension, budget, grid size, or cost coefficient of the residual sampler. -/
set_option synthInstance.maxSize 5000 in
set_option maxHeartbeats 1800000 in
theorem short : Path.Short := by
  intro r D₀ hr hD₀
  refine ⟨allowance r D₀, minimum, allowance_ge r D₀, minimum_ge, ?_⟩
  intro d B s h ξ D n U P hd S hn _hξ0 hξ ht ht2 hD hU hP
  have hn24N : 24 ≤ n := minimum_ge.trans hn
  have hn24 : (24:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn24N
  have hm := count_eq hn24N
  obtain ⟨codeLocal,ok⟩ := compiled_latent hd (1/√(n:ℝ)) (Path.potentialProgram d B s h)
    (Path.latentProgram P B s h)
  let : StandardBorelSpace (Local.ForwardTape d ℝ) := Local.forward_standard
  let : StandardBorelSpace (Local.ReverseTape d ℝ) := Local.reverse_standard
  refine S.available (tapeLaw d seedLaw (count n) (Local.forwardLaw d seedLaw))
    (backLaw d seedLaw (count n) (Local.forwardLaw d seedLaw) (Local.reverseLaw d seedLaw) n)
    (code (Path.pairProgram U B s h n) codeLocal (count n) n) ?_
  intro f hf
  let H := Path.pairExecution S hn24 hf hξ hr hD₀ hU
  obtain ⟨T⟩ := ok (Path.latentRequest S hf ht hr hD hP)
  have hx : Hypotheses T.M H (Local.forwardLaw d seedLaw) (Local.reverseLaw d seedLaw)
      (fun x => Local.normalizedLog (gaussian d) (Path.l f B s h x) (1/√(n:ℝ)))
      (Path.g f B s h) (count n) n (D*scale (B-s-h)) :=
    ⟨hr,hm,minimum_le hn,mul_nonneg hD (scale_pos _).le,T.estimate,T.mass_eq,
      S.latent_G hf,S.small hf ht2,Path.sensor_accurate S hn24 hf hξ hr hD₀ hU⟩
  refine ⟨model H T.execution (count n) n,⟨execute H T.execution _ _⟩,hx.joint T.execution,
    exp_le r D₀ d (by linarith : 0 < (n:ℝ)),?_,(hx.cost T.execution).mono ?_⟩
  · exact (hx.log T.execution).mono fun x w => sub_le_sub_left (log_le r D₀ n) _
  · exact price_le r D₀ hm hD (by linarith [S.start,S.pos])

end ShortStep
end GaussianTilts
