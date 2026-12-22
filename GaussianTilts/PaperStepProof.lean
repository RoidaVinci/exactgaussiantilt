module

public import GaussianTilts.PaperStepProofPlan
public import GaussianTilts.PaperMinimax
public import GaussianTilts.Complete

@[expose] public section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal
noncomputable section
namespace GaussianTilts.Paper
open Increment

set_option synthInstance.maxSize 5000 in
set_option maxHeartbeats 1200000 in
/-- Simultaneous specialization to every admissible prefix and oracle.
The constants in the score estimates do not depend on the moment order,
pilot cost, dimension, grid size or precision. -/
theorem lemma9 : StepClaim := by
  refine ⟨ShortStep.minimum,scoreConstant,ShortStep.minimum_ge,scoreConstant_pos,?_⟩
  intro r hr
  obtain ⟨cu,D,hu,hD,hrob⟩ := GaussianTilts.theorem2 r hr
  refine ⟨workConstant r D,workConstant_pos r hD.le,?_⟩
  intro N hN
  have hN24 := ShortStep.minimum_ge.trans hN
  have hN1 : 1 ≤ N := by omega
  have hc := Schedule.precision_pos hN1 hu
  refine ⟨Schedule.precision N cu,hc,?_⟩
  intro d n B s h ξ hd hB hs hh hend hstep hn hmax hξ htol
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  have hn24 := hN24.trans hn
  have hn1 : 1 ≤ n := hN1.trans hn
  have hn24' : (24:ℝ) ≤ n := by exact_mod_cast hn24
  have H : Path.Segment B s h n :=
    ⟨hB,hs,hh,hend,by exact_mod_cast hn1,hstep⟩
  have small := Schedule.precision_small (d := d) hN1 hu hB0 htol
  obtain ⟨ht,ht₂⟩ := Schedule.precision_step (d := d) hN1 hB0 htol hn1 hmax
  have hb : 0 ≤ B-s-h := by linarith
  have hrec : ξ ≤ tolerance d (B-s-h) cu := by
    refine htol.trans ((Schedule.tolerance_mono d hc.le hb (by linarith : B-s-h ≤ B)).trans ?_)
    exact div_le_div_of_nonneg_right
      ((Schedule.precision_le_unit N cu).trans (by linarith)) (by positivity)
  obtain ⟨U,hU⟩ := hrob d 1 ξ zero_le_one hξ small.unit
  obtain ⟨P,hP⟩ := hrob d (B-s-h) ξ hb hξ hrec
  obtain ⟨C,ok⟩ := compiled_latent hd (1/√(n:ℝ)) (Path.potentialProgram d B s h)
    (Path.latentProgram P B s h)
  refine ⟨plan U B s h n C,?_⟩
  intro f hf
  have hobs := observed_iff.mp hf
  obtain ⟨T⟩ := ok (Path.latentRequest H hobs ht hr hD.le hP)
  let p := record U hobs.1 T
  refine ⟨p,implemented H hn24' hobs small.le_one hr hD.le hU T,?_⟩
  intro x
  have hp := pilots H hn24' hobs small.le_one hr hD.le hU T x
  have hv : Step.Extra (plan U B s h n C).ν Path.extraBound n (g f B s h x)
      (fun w u => p.star (x,w,u)) :=
    Path.as_extra (T.estimate x) (H.latent_G hobs x)
  exact ⟨hp,extra (p := p) (x := x) hv,
    step_bounds (p := p) (x := x) (ShortStep.minimum_le (hN.trans hn))
      (ShortStep.count_eq hn24) (H.small hobs ht₂ x) (fun w => (hp.2 w).2) hv⟩

end GaussianTilts.Paper
