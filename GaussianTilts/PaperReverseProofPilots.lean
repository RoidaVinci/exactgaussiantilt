module

public import GaussianTilts.Statements
public import GaussianTilts.PaperRoutineProof
public import GaussianTilts.PaperMinimax
public import GaussianTilts.Complete

@[expose] public section

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal
noncomputable section
namespace GaussianTilts.Paper.Reverse

open Pilot Allocation

variable {d : ℕ} {X : Type} [MeasurableSpace X]
  {A B : Randomized d X ℝ} {f : E d → ℝ} {r C : ℝ}

/-- The two subroutines have separate random tapes and a common ordinary
input. The pair of reports is retained, including inaccurate reports. -/
def both (A B : Randomized d X ℝ) : Routine (E d) (X × ℝ × ℝ) (ℝ × ℝ) :=
  Routine.ofProgram ((A.pre (fun z => (z.1,z.2.1)) (measurable_fst.prodMk measurable_snd.fst)).pair
    (B.pre (fun z => (z.1,z.2.2)) (measurable_fst.prodMk measurable_snd.snd)))

def total (a : Execution A f r C) (b : Execution B f r C) (z : X × ℝ × ℝ) :=
  a.cost (z.1,z.2.1) + b.cost (z.1,z.2.2)

theorem total_m (a : Execution A f r C) (b : Execution B f r C) : Measurable (total a b) :=
  (a.cost_m.comp (measurable_fst.prodMk measurable_snd.fst)).add
    (b.cost_m.comp (measurable_fst.prodMk measurable_snd.snd))

theorem both_ends (a : Execution A f r C) (b : Execution B f r C) (x : X) :
    ∀ᵐ t ∂seeds, (both A B).EndsAt f (x,t) (a.value x t.1,b.value x t.2) (total a b (x,t)) := by
  have h₁ : MeasurePreserving Prod.fst seeds seedLaw := measurePreserving_fst
  have h₂ : MeasurePreserving Prod.snd seeds seedLaw := measurePreserving_snd
  filter_upwards [h₁.quasiMeasurePreserving.ae (a.ae_runs x),
    h₂.quasiMeasurePreserving.ae (b.ae_runs x)] with t ha hb
  exact Routine.ofProgram_runs ((Program.Runs.pre (w := (x,t))
    (g := fun z => (z.1,z.2.1)) (measurable_fst.prodMk measurable_snd.fst) ha).pair
      (Program.Runs.pre (g := fun z => (z.1,z.2.2))
        (measurable_fst.prodMk measurable_snd.snd) hb))

theorem total_cost (a : Execution A f r C) (b : Execution B f r C) (x : X) (hr : 1 ≤ r) :
    work seeds (fun t => total a b (x,t)) r ≤ ENNReal.ofReal (2*C) := by
  have h₁ : MeasurePreserving Prod.fst seeds seedLaw := measurePreserving_fst
  have h₂ : MeasurePreserving Prod.snd seeds seedLaw := measurePreserving_snd
  rw [two_mul,ENNReal.ofReal_add a.nonneg a.nonneg]
  exact (queryCost_add seeds ((a.charge_m x).comp h₁.measurable)
    ((b.charge_m x).comp h₂.measurable) hr).trans
      (add_le_add ((queryCost_comp h₁ (a.charge_m x) r).trans_le (a.bound x))
        ((queryCost_comp h₂ (b.charge_m x) r).trans_le (b.bound x)))

open _root_.GaussianTilts.Path

set_option maxHeartbeats 800000 in
theorem pilots : PilotPair := by
  intro r hr
  obtain ⟨c,D,hc,hD,hrob⟩ := GaussianTilts.theorem2 r hr
  refine ⟨min (c/64) 1,pairConstant D,by positivity,pairConstant_pos hD.le,?_⟩
  intro d B s h n ξ hB hs hh he hn hl hξ ht
  have ht' : ξ ≤ tolerance d 1 c := by
    refine (ht.trans (div_le_div_of_nonneg_right (min_le_left _ _) (by positivity))).trans_eq ?_
    unfold tolerance
    norm_num
    field_simp
  have hξ' : ξ ≤ 1 := by
    refine ht.trans ?_
    exact div_le_self (by positivity) (one_le_pow₀ (by simp)) |>.trans (min_le_right _ _)
  obtain ⟨P,hP⟩ := hrob d 1 ξ zero_le_one hξ ht'
  have H : Segment B s h n := ⟨hB,hs,hh,he,by linarith,hl⟩
  let Q := stepPilot P B s n
  refine ⟨both (derivedProgram Q (suffixPoint B s h) (suffixPoint_m d B s h))
    (derivedProgram Q (prefixPoint B s) (prefixPoint_m d B s)),?_⟩
  intro f hf
  have ho := observed_iff.mp hf
  let a := derivedExecution ho.1 (suffixPoint_m d B s h)
    (H.feasible hn hξ' hr hD.le hP (H.suffix_observed ho))
  let b := derivedExecution ho.1 (prefixPoint_m d B s)
    (H.feasible hn hξ' hr hD.le hP (H.prefix_observed ho))
  refine ⟨a.out,fun z => b.out ((z.1,0),z.2),total a b,a.out_m,
    b.out_m.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd),
    total_m a b,?_⟩
  intro x w
  have hq := H.stage_pilot hn hξ' hr hD.le hP
  exact ⟨both_ends a b (x,w),
    (total_cost a b (x,w) hr).trans (ENNReal.ofReal_mono (pair_price B s hn hD.le)),
    pilot_tail hq (H.suffix_observed ho (x,w)) (MeasurePreserving.id seedLaw),
    pilot_tail hq (H.prefix_observed ho (x,w)) (MeasurePreserving.id seedLaw)⟩

end GaussianTilts.Paper.Reverse
