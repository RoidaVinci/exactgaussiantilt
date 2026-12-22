module

public import GaussianTilts.PathSource
public import GaussianTilts.LocalContract

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section

namespace GaussianTilts.Path

/-! Full local-compiler requests for the short and terminal steps. -/

variable {d : ℕ} {B s h n ξ r D : ℝ} {f : Space d → ℝ} {P : Sampler d}

def latentRequest (H : Segment B s h n) (hf : IsObserved B ξ f)
    (htol : ξ ≤ Local.tol d (1/√n)) (hr : 1 ≤ r)
    (hD : 0 ≤ D) (hP : ExactOn P (B-s-h) ξ r D) :
    Local.Request (potentialProgram d B s h) (latentProgram P B s h) f (gaussian d) seedLaw
      (l f B s h) (1/√n) ξ r (D * scale (B-s-h)) where
  ideal x := Classical.choose (H.regular hf x)
  source := latentSource P hf.1 B s h
  regular x := Classical.choose_spec (H.regular hf x)
  tolerance := htol
  order := hr
  nonneg := mul_nonneg hD (scale_pos _).le
  exact := H.latent_exact hf hP
  cost := H.latent_cost hf hP hr
  measurableL := l_joint hf.1 B s h
  measurableDraw := latentDraw_m P hf.1 B s h
  measurableWork := latentWork_m P hf.1 B s h
  ready := latentReady P f B s h
  measurableReady := latentReady_m P hf.1 B s h
  full := H.latent_full hf hP
  runsOracle := potential_runs f B s h
  runsDraw := latent_runs hf.1

def terminalRequest (H : Segment B s h n) (hf : IsObserved B ξ f)
    (htol : ξ ≤ Local.tol d 1) (hr : 1 ≤ r) :
    Local.Request (terminalProgram d B h) (noProgram (Space d) (Space d) d) f
      (Measure.dirac ()) (Measure.dirac ()) (terminal f B h) 1 ξ r 0 where
  ideal x := Classical.choose (H.terminal_regular hf x)
  source _ := noSource d
  regular x := Classical.choose_spec (H.terminal_regular hf x)
  tolerance := htol
  order := hr
  nonneg := le_rfl
  exact _ := noSource_exact _
  cost _ := noSource_cost hr
  measurableL := hf.1.comp (move_m B h measurable_fst measurable_snd.fst)
  measurableDraw := measurable_const
  measurableWork := measurable_const
  ready := univ
  measurableReady := MeasurableSet.univ
  full _ _ := Eventually.of_forall fun _ => mem_univ _
  runsOracle := terminal_runs f B h
  runsDraw x w t _ := no_runs f x w t

end GaussianTilts.Path
