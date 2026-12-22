module

public import GaussianTilts.PilotExperiment

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section

namespace GaussianTilts.Pilot

/-! Search as an actual adaptive oracle algorithm. At depth i, the next
test uses only the reported midpoint and fresh independent randomness. -/

variable {d : ℕ} {L ξ r D : ℝ} {f : Space d → ℝ} {P : Sampler d}

def miss (f : Space d → ℝ) (w : ℝ) := {a | w/2 < |logZ f-a|}

theorem miss_m (f : Space d → ℝ) (w : ℝ) : MeasurableSet (miss f w) :=
  measurableSet_lt measurable_const (measurable_const.sub measurable_id).abs

def initPoint (d : ℕ) (z : Unit × ℝ) := gaussianDraw d z.2
def initAnswer (L : ℝ) (z : (Unit × ℝ) × ℝ) := initialCenter L z.2

theorem initPoint_m (d : ℕ) : Measurable (initPoint d) := (gaussianDraw_m d).comp measurable_snd
theorem initAnswer_m (L : ℝ) : Measurable (initAnswer L) := measurable_snd.add_const _

def initProgram (d : ℕ) (L : ℝ) : Randomized d Unit ℝ :=
  (Program.query (initPoint d) (initPoint_m d)).map (initAnswer L) (initAnswer_m L)

def initExecution (hf : Measurable f) (hr : 1 ≤ r) (L : ℝ) :
    Execution (initProgram d L) f r 1 := (Execution.query hf hr (initPoint_m d)).map (initAnswer_m L)

theorem init_bound (hL : 1 ≤ L) (hξ : ξ ≤ 1) (hf : IsObserved (L^2) ξ f) (hr : 1 ≤ r) :
    seedLaw.real {t | (initExecution hf.1 hr L).value () t ∈ miss f (width L 0)} ≤ 1/100 := by
  have hm : Measurable (fun x => initialCenter L (f x)) := hf.1.add_const _
  rw [width_zero]
  exact ((gaussianDraw_law d).measureReal_preimage
    ((miss_m f (initialWidth L)).preimage hm).nullMeasurableSet).trans_le
      (initial_bracket hL hξ hf)

def adjust (w : ℝ) (z : ((Unit × ℝ) × ℝ) × Bool) := retained w z.1.1.2 z.2

theorem adjust_m (w : ℝ) : Measurable (adjust w) := by
  unfold adjust retained
  apply Measurable.ite (measurableSet_eq_fun measurable_snd measurable_const) <;> fun_prop

def updateProgram (P : Sampler d) (L w : ℝ) : Randomized d (Unit × ℝ) ℝ :=
  (adapt (experimentProgram P L (searchSteps L w)) Prod.snd measurable_snd).map
    (adjust w) (adjust_m w)

def updateExecution (hL : 1 ≤ L) (hf : IsObserved (L^2) ξ f) (hr : 1 ≤ r)
    (hD : 0 ≤ D) (hP : ExactOn P 1 ξ r D) (w : ℝ) :
    Execution (updateProgram P L w) f r (experimentCost (unitCost D) (searchSteps L w)) :=
  ((experimentExecution hL hf hr hD hP (searchSteps_pos L w)).pre
    (measurable_snd (α := Unit))).map (adjust_m _)

theorem update_bound (hL : 1 ≤ L) (hξ : ξ ≤ 1) (hf : IsObserved (L^2) ξ f)
    (hr : 1 ≤ r) (hD : 0 ≤ D) (hP : ExactOn P 1 ξ r D) (i : ℕ)
    {a : ℝ} (ha : a ∉ miss f (width L i)) :
    seedLaw.real {t | (updateExecution hL hf hr hD hP (width L i)).value ((),a) t ∈
      miss f (width L (i+1))} ≤ searchConstant / width L i := by
  rw [width_succ]
  exact search_one hL hξ hf (width_pos hL i) (width_le hL i) (not_lt.mp ha)
    ((experimentExecution hL hf hr hD hP (searchSteps_pos L (width L i))).value_m a)
    (experiment_law hL hf hr hD hP (searchSteps_pos L (width L i)) a)

def searchProgram (P : Sampler d) (L : ℝ) : ℕ → Randomized d Unit ℝ
  | 0 => initProgram d L
  | i+1 => link (searchProgram P L i) (updateProgram P L (width L i))

def searchExecution (hL : 1 ≤ L) (hf : IsObserved (L^2) ξ f) (hr : 1 ≤ r)
    (hD : 0 ≤ D) (hP : ExactOn P 1 ξ r D) (n : ℕ) :
    Execution (searchProgram P L n) f r (searchCost (unitCost D) L n) :=
  Nat.rec (motive := fun i =>
      Execution (searchProgram P L i) f r (searchCost (unitCost D) L i))
    ((initExecution hf.1 hr L).relax (by simp [searchCost]))
    (fun i U => (U.link (updateExecution hL hf hr hD hP (width L i)) hr).relax
      (by simp [searchCost, Finset.sum_range_succ, add_assoc])) n

theorem search_bound (hL : 1 ≤ L) (hξ : ξ ≤ 1) (hf : IsObserved (L^2) ξ f)
    (hr : 1 ≤ r) (hD : 0 ≤ D) (hP : ExactOn P 1 ξ r D) (n : ℕ) :
    seedLaw.real {t | (searchExecution hL hf hr hD hP n).value () t ∈ miss f (width L n)} ≤
      1/100 + ∑ i ∈ Finset.range n, searchConstant / width L i := by
  induction n with
  | zero =>
    rw [Finset.range_zero,Finset.sum_empty,add_zero]
    exact init_bound hL hξ hf hr
  | succ n ih =>
    rw [Finset.sum_range_succ,← add_assoc]
    exact ((searchExecution hL hf hr hD hP n).link_failure
      (updateExecution hL hf hr hD hP (width L n)) hr ()
      (miss_m _ _) (miss_m _ _)
      (div_nonneg (by linarith [searchConstant_ge]) (width_pos hL n).le)
      (fun _ ha => update_bound hL hξ hf hr hD hP n ha)).trans
        (add_le_add_left ih _)

theorem search_complete (hL : 1 ≤ L) (hξ : ξ ≤ 1) (hf : IsObserved (L^2) ξ f)
    (hr : 1 ≤ r) (hD : 0 ≤ D) (hP : ExactOn P 1 ξ r D) :
    seedLaw.real {t | (searchExecution hL hf hr hD hP (depth L)).value () t ∈
      miss f (width L (depth L))} ≤ 2/100 := by
  linarith [search_bound hL hξ hf hr hD hP (depth L), search_error_total hL]

end GaussianTilts.Pilot
