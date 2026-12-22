module

public import GaussianTilts.ShortCostPilot
public import GaussianTilts.StepMixCost
public import GaussianTilts.StepLoad

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.ShortStep

/-! One common coefficient charges both the weighted forward work and
all reverse branches. Only the latent cost carries a recursive factor. -/

open Step Pilot
open Allocation (queryCost Operations)
open GaussianTilts.Path (sensor)

def fee (r : ℝ) := max (stepFactor r) (mixCost (branchFactor r))

theorem fee_ge (r : ℝ) : 1 ≤ fee r := (stepFactor_ge r).trans (le_max_left _ _)

variable {d m : ℕ} {r C B n : ℝ} {f : Space d → ℝ}
  {p : Randomized d (Space d × Space d) ℝ}
  {U V : Type} [MeasurableSpace U] [MeasurableSpace V]
  {M : Space d → Operations (Space d) U V}
  {N : Operations (Space d) (Tape d ℝ U m) (BackTape d ℝ m U V)}
  {D : Local.Code (Space d) (Space d) d U V}
  {η : Measure U} [IsProbabilityMeasure η] {ν : Measure V} {G : Space d → ℝ}
  (H : Execution p f r C)

private theorem fee_bound {a : ℝ} (ha : a ≤ fee r) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (m : ℕ) (n : ℝ) :
    ENNReal.ofReal (a * (((m:ℝ)+1)*C) + a * Real.exp (-√n/(256*r)) * (1+B)) ≤
      ENNReal.ofReal (fee r * (((m:ℝ)+1)*C) + fee r * Real.exp (-√n/(256*r)) * (1+B)) := by
  apply ENNReal.ofReal_mono
  gcongr

theorem costs (_E : Local.Execution D f M η ν) (x : Space d) (hr : 1 ≤ r) (hn : 24 ≤ n)
    (hflag : (∫ z, (sensor H x).flag z ∂law d seedLaw) ≤ lossRate*Real.exp (-n/64))
    (hB : 0 ≤ B) (he : Local.Estimate (M x) η ν G r B)
    (hs : N.S = (sensor H x).forward n (M x).S)
    (hw : N.forwardWork = forwardWork H M x)
    (hcen : (fun t => N.reverseWork (.inl t)) = centralWork H M x)
    (hloc : queryCost (localLaw d seedLaw m ν) (fun t => N.reverseWork (.inr t)) r ≤
      ENNReal.ofReal (((m:ℝ)+1)*C + (2*B + Local.reverseFactor r))) :
    N.weightedForward (gaussian d) (tapeLaw d seedLaw m η) r ≤
      ENNReal.ofReal (fee r * (((m:ℝ)+1)*C) + fee r * Real.exp (-√n/(256*r)) * (1+B)) ∧
    queryCost (backLaw d seedLaw m η ν n) N.reverseWork r ≤
      ENNReal.ofReal (fee r * (((m:ℝ)+1)*C) + fee r * Real.exp (-√n/(256*r)) * (1+B)) := by
  have hC := H.nonneg
  have hp : 0 ≤ ((m:ℝ)+1)*C := by positivity
  constructor
  · have hf := (sensor H x).weighted_forward hr hn hflag hB he hp
      (pilotWork_at (U:=U) H m x) (fun w => pilotWork_cost H η m x w hr) hs hw
    exact hf.trans (fee_bound (le_max_left _ _) hC hB m n)
  · have hc := centralWork_cost H (M:=M) m x hr hn hflag hB he
    rw [← hcen] at hc
    have hl := hloc.trans (ENNReal.ofReal_mono
      (add_le_add (le_refl _) (branchFactor_local r hB)))
    exact (back_cost N.measurableReverseWork hr hn (branchFactor_ge r) hB hp hc hl).trans
      (fee_bound (le_max_right _ _) hC hB m n)

end GaussianTilts.ShortStep
