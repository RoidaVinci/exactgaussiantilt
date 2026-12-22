module

public import GaussianTilts.PathComplete
public import GaussianTilts.PathRequest
public import GaussianTilts.RecordLoad
public import GaussianTilts.StepBounds

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts

open Allocation
namespace Path
variable {d : ℕ} {B ξ r s t a L C : ℝ}

variable {X U V : Type} [MeasurableSpace X] [MeasurableSpace U] [MeasurableSpace V]
  {D : Local.Code (Space d) X d U V} {M : X → Operations (Space d) U V}
  {μ : Measure U} {ν : Measure V} {f : Space d → ℝ}

def adapt (D : Local.Code (Space d) X d U V) :
    Chain.Code (Space d) X (Space d) U V := ⟨D.forward,D.reverse⟩

def model (E : Local.Execution D f M μ ν) :
    Chain.Model X (Space d) U V where
  K := Local.mass d
  score p := (M p.1).S p.2.1 p.2.2
  result p := (M p.1).result p.2
  fw p := (M p.1).forwardWork p.2.1 p.2.2
  rw p := (M p.1).reverseWork p.2
  kLower := Local.mass_ge d
  pos p := (M _).sPos _ _
  good p z v h := by
    by_cases hp : p.2 ∈ (M p.1).ok
    · rw [Operations.result, ite_eq_left hp] at h
      have he := congrArg Prod.snd (Sum.inr.inj h)
      exact (M _).scorePos _ hp |>.trans_eq he
    · simp [Operations.result,hp] at h
  ms := E.measurableS
  mr := E.measurableResult
  mf := E.measurableForwardWork
  mw := E.measurableReverseWork

def execution (E : Local.Execution D f M μ ν) :
    Chain.Execution (adapt D) f (model E) μ ν where
  fr := E.forwardReady
  rr := E.reverseReady
  mfr := E.measurableForwardReady
  mrr := E.measurableReverseReady
  aeF := E.forwardFull
  aeR := E.reverseFull
  runF _ := E.forward _ _ _
  runR _ := E.reverse _ _

theorem model_law [IsProbabilityMeasure μ] (E : Local.Execution D f M μ ν)
    (hm : ∀ x, (M x).K = Local.mass d)
    (hR : ∀ x, (M x).ReverseLaw (gaussian d) μ ν) :
    (model E).Law (gaussian d) μ ν := by
  intro x ψ hψ
  have h := (Chain.law_iff (M x)).mp (hR x) ψ hψ
  rw [hm] at h
  exact h

theorem replay_same (E : Local.Execution D f M μ ν) (x : X) :
    (model E).replay x = (M x).replayWork := by
  funext t
  obtain ⟨w,v⟩ := t
  have he : (model E).output x w = (M x).result w := rfl
  by_cases h : w ∈ (M x).ok
  · rw [Operations.result,ite_eq_left h] at he
    have ho : (model E).output x w ∈ Chain.success := by rw [he]; exact Chain.success_right _
    rw [Chain.Model.replay_ok _ ho,he, Operations.replayWork_ok _ h]
    rfl
  · rw [Operations.result,ite_eq_right h] at he
    have ho : (model E).output x w ∉ Chain.success := by rw [he]; exact Chain.success_left _
    rw [Chain.Model.replay_fail _ ho, Operations.replayWork_fail _ h]

def terminalCost (r : ℝ) :=
  Local.reverseFactor r + (1 + Local.momentCap)*Local.forwardFactor r (2*r)

theorem terminal_cost [IsProbabilityMeasure μ] (E : Local.Execution D f M μ ν)
    {G : X → Space d → ℝ} (he : ∀ x, Local.Estimate (M x) μ ν (G x) r 0) (hr : 1 ≤ r) :
    (model E).Cost μ ν r (terminalCost r) := by
  have hm : 0 ≤ Local.momentCap := zero_le_one.trans Local.momentCap_ge
  have h₁ := Local.reverseFactor_nonneg r
  have h₂ := Local.forwardFactor_nonneg r (2*r)
  unfold terminalCost
  refine ⟨by positivity,fun x => ?_,fun x => ?_⟩
  · refine (he x).reverse.trans (ENNReal.ofReal_mono ?_)
    rw [mul_zero,zero_add]
    exact le_add_of_nonneg_right (by positivity)
  · rw [replay_same]
    have hb := (he x).forward (2*r) (by linarith)
    rw [zero_add] at hb
    refine ((he x).law.replay_le hr).trans ?_
    exact (Operations.weighted_moment_bound (by norm_num : (2:ℝ) ≤ 9/4) (he x).integrable
      (he x).moment hm hr hb).trans (ENNReal.ofReal_mono (le_add_of_nonneg_left h₁))

def extraBound := max Local.logCost Local.momentCap

theorem extraBound_pos : 0 < extraBound :=
  Local.logCost_pos.trans_le (le_max_left _ _)

theorem as_extra {n : ℝ} {g : Space d → ℝ} {W : Operations (Space d) U V}
    {G : Space d → ℝ} (he : Local.Estimate W μ ν G r C)
    (hG : ∀ x, G x = Real.sqrt n * g x) :
    Step.Extra μ extraBound n g W.S where
  pos := W.sPos
  meas := W.measurableS
  log_int x := (he.log x).1
  log_lower x := by
    rw [← hG]
    exact le_trans (sub_le_sub_left (le_max_left _ _) _) (he.log x).2
  power_int := he.integrable
  power_bound := he.moment.trans (le_max_right _ _)

end Path
end GaussianTilts
