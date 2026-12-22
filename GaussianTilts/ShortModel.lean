module

public import GaussianTilts.ShortReverse
public import GaussianTilts.StepJointLaw
public import GaussianTilts.ChainExecution

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts

namespace ShortStep
open Step
open Allocation (Operations Result queryCost)
variable {d m : ℕ} {n r C : ℝ} {f : Space d → ℝ}
  {U V : Type} [MeasurableSpace U] [MeasurableSpace V]
  {η : Measure U} {ν : Measure V}
  {p : Pilot.Randomized d (Space d × Space d) ℝ}
  {D : Local.Code (Space d) (Space d) d U V}
  {M : Space d → Operations (Space d) U V}

/-- This program includes all pilots, both reverse alternatives, and the
thresholded call to the local sampler. The oracle occurs only when it runs. -/
def code (p : Pilot.Randomized d (Space d × Space d) ℝ)
    (D : Local.Code (Space d) (Space d) d U V) (m : ℕ) (n : ℝ) :
    Chain.Code (Space d) (Space d) (Space d) (Tape d ℝ U m) (BackTape d ℝ m U V) :=
  ⟨forward p D m n,reverse p D m n⟩

variable [IsProbabilityMeasure η] (H : Pilot.Execution p f r C) (E : Local.Execution D f M η ν)

def model (m : ℕ) (n : ℝ) :
    Chain.Model (Space d) (Space d) (Tape d ℝ U m) (BackTape d ℝ m U V) where
  K := mass d n
  score z := (Path.sensor H z.1).forward n (M z.1).S z.2.1 z.2.2
  result z := (Path.sensor H z.1).reverse n (M z.1) z.2
  fw z := forwardWork H M z.1 z.2.1 z.2.2
  rw z := reverseWork H M z.1 z.2
  kLower := mass_ge _ _
  pos z := (Path.sensor H z.1).raw_score_pos (M z.1).sPos n _ _
  good z := (Path.sensor H z.1).reverse_pos n (M z.1) z.2
  ms := forward_meas H E m n
  mr := (reverseRun H E m n).ms
  mf := forwardWork_m H E
  mw := (reverseRun H E m n).mw

def execute (m : ℕ) (n : ℝ) :
    Chain.Execution (code p D m n) f (model H E m n)
      (tapeLaw d seedLaw m η) (backLaw d seedLaw m η ν n) where
  fr := fwdReady H E m
  rr := (reverseRun H E m n).ready
  mfr := fwdReady_m H E m
  mrr := (reverseRun H E m n).mr
  aeF := fwdFull H E m
  aeR := (reverseRun H E m n).full
  runF _ hz := forwardRuns H E n _ _ _ hz
  runR _ hz := (reverseRun H E m n).runs _ _ hz

theorem law (m : ℕ) (n : ℝ) {c : ℝ} {g : Space d → Space d → ℝ}
    (hR : ∀ x, (M x).ReverseLaw (gaussian d) η ν) (hK : ∀ x, (M x).K = Local.mass d)
    (hv : ∀ x, Extra η c n (g x) (M x).S) :
    (model H E m n).Law (gaussian d) (tapeLaw d seedLaw m η)
      (backLaw d seedLaw m η ν n) := by
  intro x ψ hψ
  exact (Path.sensor H x).reverse_law (hR x) (hK x) (hv x) seedLaw hψ

/-- No path parameters enter the universal coefficient for the log of the
reverse mass. The product over a block will therefore stay bounded. -/
theorem mass_bound (d : ℕ) (hn : 0 < n) :
    mass d n ≤ Real.exp ((kappaConst*Local.reverseCap)/n^2) := by
  have ha := mul_le_mul (kappa_rate hn) (Local.mass_le d)
    (Local.mass_pos _).le (div_nonneg kappaConst_pos.le (sq_nonneg _))
  have hb := Real.add_one_le_exp ((kappaConst*Local.reverseCap)/n^2)
  rw [div_mul_eq_mul_div] at ha
  unfold mass weight
  linarith only [ha,hb]

end ShortStep
end GaussianTilts
