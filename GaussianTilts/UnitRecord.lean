module

public import GaussianTilts.PathRequest
public import GaussianTilts.PathSigned

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section

namespace GaussianTilts.UnitSampler

/-! The unit-Lipschitz case is a single increment without a latent
variable. All tape laws and the code below are independent of the oracle. -/

open Allocation GaussianTilts.Path

variable {d : ℕ} {B ξ r : ℝ} {f : Space d → ℝ}

def point (d : ℕ) : Program (Space d) (Unit × Space d × Unit) ℝ :=
  Program.query (fun z => z.2.1) measurable_snd.fst

def potential (f : Space d → ℝ) (_ : Unit) (w : Space d) (_ : Unit) := f w

theorem potential_log (f : Space d → ℝ) (w : Space d) :
    Local.normalizedLog (Measure.dirac ()) (potential f ()) 1 w = f w - logZ f := by
  simp [Local.normalizedLog,Local.energy,Local.partition,potential,logZ]

theorem regular (hf : IsObserved B ξ f) (hB : B ≤ 1) (hξ : 0 ≤ ξ) :
    ∃ g, Local.Regular (Measure.dirac ()) (potential f ()) g 1 ξ := by
  obtain ⟨hm,g,hg,hc⟩ := hf
  have hg' := hg.mono (show √B ≤ 1 by exact Real.sqrt_le_one.mpr hB)
  exact ⟨potential g (),zero_lt_one,le_rfl,hξ,hm.comp measurable_fst,
    hg.measurable.comp measurable_fst,fun _ => hg',fun x _ => hc x,fun w => integrable_const (Real.exp (f w))⟩

def request (hf : IsObserved B ξ f) (hB : B ≤ 1) (hξ : 0 ≤ ξ)
    (ht : ξ ≤ Local.tol d 1) (hr : 1 ≤ r) :
    Local.Request (point d) (noProgram (Space d) Unit d) f
      (Measure.dirac ()) (Measure.dirac ()) (potential f) 1 ξ r 0 where
  ideal _ := Classical.choose (regular hf hB hξ)
  source _ := noSource d
  regular _ := Classical.choose_spec (regular hf hB hξ)
  tolerance := ht
  order := hr
  nonneg := le_rfl
  exact _ := noSource_exact _
  cost _ := noSource_cost hr
  measurableL := hf.1.comp measurable_snd.fst
  measurableDraw := measurable_const
  measurableWork := measurable_const
  ready := univ
  measurableReady := MeasurableSet.univ
  full _ _ := Eventually.of_forall fun _ => mem_univ _
  runsOracle x w v := (Program.runs_query f measurable_snd.fst (x,w,v)).le
  runsDraw x w t _ := no_runs f x w t

section Fix
variable {F R : Type*} [MeasurableSpace F] [MeasurableSpace R]
  {C : Local.Code (Space d) Unit d F R} {M : Unit → Operations (Space d) F R}
  {μ : Measure F} {ν : Measure R}

def routines (C : Local.Code (Space d) Unit d F R) :
    ScoreRoutines (Space d) (Space d) F R where
  forward := C.forward.pre (fun z => ((),z)) (measurable_const.prodMk measurable_id)
  reverse := C.reverse.pre (fun t => ((),t)) (measurable_const.prodMk measurable_id)

theorem implements (hC : Local.Execution C f M μ ν) :
    (routines C).Exec f (M ()) (gaussian d) μ ν := by
  constructor
  · refine Eventually.of_forall fun w => ?_
    filter_upwards [hC.forwardFull () w] with t ht
    exact Program.RunsLE.pre (measurable_const.prodMk measurable_id) (hC.forward () w t ht)
  · filter_upwards [hC.reverseFull ()] with t ht
    exact Program.RunsLE.pre (measurable_const.prodMk measurable_id) (hC.reverse () t ht)

end Fix

def loss := max 1 (max Local.logCost Local.reverseCap)
def budget (r : ℝ) := Local.reverseFactor r + (1+Local.momentCap) * Local.forwardFactor r (2*r)

theorem loss_ge : 1 ≤ loss := le_max_left _ _
theorem budget_nonneg (r : ℝ) : 0 ≤ budget r :=
  add_nonneg (Local.reverseFactor_nonneg _)
    (mul_nonneg (add_nonneg zero_le_one (zero_le_one.trans Local.momentCap_ge))
      (Local.forwardFactor_nonneg _ _))

theorem full (compiler : Local.Compiler (Space d) Unit d Unit Unit)
    (hB : B ≤ 1) (hξ : 0 ≤ ξ) (ht : ξ ≤ Local.tol d 1) (hr : 1 ≤ r) :
    Full d B ξ r loss (budget r) := by
  obtain ⟨C,hC⟩ := compiler 1 (point d) (noProgram (Space d) Unit d)
  refine ⟨Space d,Local.ForwardTape d Unit,Local.ReverseTape d Unit,inferInstance,
    inferInstance,inferInstance,inferInstance,inferInstance,Local.forward_standard,
    Local.reverse_standard,gaussian d,Local.forwardLaw d (Measure.dirac ()),
    Local.reverseLaw d (Measure.dirac ()),inferInstance,inferInstance,inferInstance,
    id,routines C,MeasurePreserving.id _,?_⟩
  intro f hf
  obtain ⟨U⟩ := hC (request hf hB hξ ht hr)
  have h := U.estimate ()
  have hL : 1 ≤ Real.exp loss := Real.one_le_exp (zero_le_one.trans loss_ge)
  refine ⟨U.M (),implements U.execution,h.law,?_,?_,?_,?_⟩
  · have h₀ : Local.reverseCap ≤ loss := le_max_of_le_right (le_max_right _ _)
    exact h.k.trans (h₀.trans (by linarith [Real.add_one_le_exp loss]))
  · intro z
    obtain ⟨hi,hg⟩ := h.log z
    rw [potential_log] at hg
    have h₀ : Local.logCost ≤ loss := le_max_of_le_right (le_max_left _ _)
    exact ⟨hi,(sub_le_sub_left h₀ _).trans hg⟩
  · refine h.reverse.trans (ENNReal.ofReal_mono ?_)
    simp only [budget,mul_zero,zero_add]
    exact le_add_of_nonneg_right
      (mul_nonneg (add_nonneg zero_le_one (zero_le_one.trans Local.momentCap_ge))
        (Local.forwardFactor_nonneg _ _))
  · refine (Operations.weighted_moment_bound (by norm_num : (2:ℝ) ≤ 9/4) h.integrable
      h.moment (zero_le_one.trans Local.momentCap_ge) hr
      (h.forward _ (by linarith))).trans (ENNReal.ofReal_mono ?_)
    rw [zero_add]
    exact (le_add_of_nonneg_left (Local.reverseFactor_nonneg r)).trans
      (le_mul_of_one_le_left (budget_nonneg r) hL)

end GaussianTilts.UnitSampler
