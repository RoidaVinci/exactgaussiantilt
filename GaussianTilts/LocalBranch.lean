module

public import GaussianTilts.LocalReverseTail

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Local

/-! Deterministic decoding of one interior reverse branch. Randomness in
the exchange, stopping tests and mixing bit is private. -/

variable {d i : ℕ} {β T : Type*} [MeasurableSpace β] [MeasurableSpace T]
  {l : Space d → β → ℝ} {δ : ℝ} {g : Pair d × ℝ → ℝ≥0∞}
  {Ω : Type*} [MeasurableSpace Ω]

def rawSignal (l : Space d → β → ℝ) (δ : ℝ) (i : ℕ) (z : Space d) (v : β)
    (V : MatrixSample d (rows i)) :=
  signal l δ (halfWidth d i) (bias i) (proposalCenter z i) v V

def rawJoint (l : Space d → β → ℝ) (δ : ℝ) (i j : ℕ) (z : Space d) (v : β)
    (V : MatrixSample d (rows i)) (b : SignTape (rows i)) : Joint d (rows i) β :=
  let ε := drawSigns (rawSignal l δ i z v V) b
  (recover (angle d i j) z ε V,v,ε,V)

theorem rawJoint_measurable (hl : Measurable (Function.uncurry l)) (δ : ℝ) (i j : ℕ)
    {z : Ω → Space d} {v : Ω → β} {V : Ω → MatrixSample d (rows i)}
    {b : Ω → SignTape (rows i)} (hz : Measurable z) (hv : Measurable v)
    (hV : Measurable V) (hb : Measurable b) :
    Measurable (fun x => rawJoint l δ i j (z x) (v x) (V x) (b x)) := by
  have hε := drawSigns_measurable (signal_measurable hl δ (halfWidth d i) (bias i)
    ((proposalCenter_cont i).measurable.comp hz) hv hV) hb
  have hp := (recover_measurable (angle d i j)).comp (hz.prodMk (hε.prodMk hV))
  exact hp.prodMk (hv.prodMk (hε.prodMk hV))

omit [MeasurableSpace β] in
theorem jointScore_raw (l : Space d → β → ℝ) (δ : ℝ) (i j : ℕ)
    (z : Space d) (v : β) (V : MatrixSample d (rows i)) (b : SignTape (rows i)) :
    jointScore l δ i j (rawJoint l δ i j z v V b) =
      score (coeff i) (rawSignal l δ i z v V) (drawSigns (rawSignal l δ i z v V) b) := by
  simp only [rawJoint, jointScore, center, recover_position]
  rfl

abbrev colsOf (x : BranchTape d i T) := x.2.2.2.1
abbrev signsOf (x : BranchTape d i T) := x.2.2.2.2.1
abbrev tailOf (x : BranchTape d i T) := x.2.2.2.2.2

namespace Source
variable (D : Source d β T)

def initialDraw (i : ℕ) (x : BranchTape d i T) := D.draw (proposalCenter x.2.1 i) x.2.2.1
def branchJoint (l : Space d → β → ℝ) (δ : ℝ) (i : ℕ) (x : BranchTape d i T) :=
  rawJoint l δ i x.1 x.2.1 (D.initialDraw i x) (colsOf x) (signsOf x)
def branchOK (l : Space d → β → ℝ) (δ : ℝ) (i : ℕ) : Set (BranchTape d i T) :=
  {x | tailOf x ∈ D.tailEvent l δ i x.1 (D.branchJoint l δ i x).1 (D.initialDraw i x)}
def branchScore (l : Space d → β → ℝ) (δ : ℝ) (i : ℕ) (x : BranchTape d i T) :=
  jointScore l δ i x.1 (D.branchJoint l δ i x)
def branchFirst (i : ℕ) (x : BranchTape d i T) :=
  D.work (proposalCenter x.2.1 i) x.2.2.1
def branchSecond (l : Space d → β → ℝ) (δ : ℝ) (i : ℕ) (x : BranchTape d i T) :=
  D.work (initialCenter (D.branchJoint l δ i x).1 i x.1) (tailOf x).1
def branchWork (l : Space d → β → ℝ) (δ : ℝ) (i : ℕ) (x : BranchTape d i T) :=
  D.branchFirst i x + D.branchSecond l δ i x + workCap i

theorem branchScore_pos (l : Space d → β → ℝ) (δ : ℝ) (i : ℕ) (x : BranchTape d i T) :
    0 < D.branchScore l δ i x := score_pos (coeff_pos i) _ _

theorem initialDraw_measurable (i : ℕ) : Measurable (D.initialDraw i) :=
  D.draw_measurable ((proposalCenter_cont i).measurable.comp measurable_snd.fst)
    measurable_snd.snd.fst

theorem branchJoint_measurable (hl : Measurable (Function.uncurry l)) (δ : ℝ) (i : ℕ) :
    Measurable (D.branchJoint l δ i) := by
  refine indexed (f := fun j x => rawJoint l δ i j x.2.1 (D.initialDraw i x)
    (colsOf x) (signsOf x)) measurable_fst (fun j => ?_)
  exact rawJoint_measurable hl δ i j measurable_snd.fst (D.initialDraw_measurable i)
    measurable_snd.snd.snd.fst measurable_snd.snd.snd.snd.fst

theorem branchOK_measurable (hl : Measurable (Function.uncurry l)) (δ : ℝ) (i : ℕ) :
    MeasurableSet (D.branchOK l δ i) := by
  refine indexedSet (f := fun j x => tailOf x ∈ D.tailEvent l δ i j (D.branchJoint l δ i x).1
    (D.initialDraw i x)) measurable_fst (fun j => ?_)
  exact D.tailEvent_measurable hl δ i j (D.branchJoint_measurable hl δ i).fst
    (D.initialDraw_measurable i) measurable_snd.snd.snd.snd.snd

theorem branchScore_measurable (hl : Measurable (Function.uncurry l)) (δ : ℝ) (i : ℕ) :
    Measurable (D.branchScore l δ i) :=
  indexed (f := fun j x => jointScore l δ i j (D.branchJoint l δ i x)) measurable_fst
    (fun j => (jointScore_measurable hl δ i j).comp (D.branchJoint_measurable hl δ i))

theorem branchFirst_measurable (i : ℕ) : Measurable (D.branchFirst i) :=
  D.work_measurable ((proposalCenter_cont i).measurable.comp measurable_snd.fst)
    measurable_snd.snd.fst

theorem branchSecond_measurable (hl : Measurable (Function.uncurry l)) (δ : ℝ) (i : ℕ) :
    Measurable (D.branchSecond l δ i) :=
  D.work_measurable (initialCenter_measurable i (D.branchJoint_measurable hl δ i).fst
    measurable_fst) measurable_snd.snd.snd.snd.snd.fst

theorem branchWork_measurable (hl : Measurable (Function.uncurry l)) (δ : ℝ) (i : ℕ) :
    Measurable (D.branchWork l δ i) :=
  ((D.branchFirst_measurable i).add (D.branchSecond_measurable hl δ i)).add measurable_const

def branchReport (l : Space d → β → ℝ) (δ : ℝ) (i : ℕ) (g : Pair d × ℝ → ℝ≥0∞)
    (x : BranchTape d i T) :=
  D.tailReport l δ i x.1 g (D.branchJoint l δ i x) (tailOf x)

theorem branchReport_eq (l : Space d → β → ℝ) (δ : ℝ) (i : ℕ) (g : Pair d × ℝ → ℝ≥0∞) :
    D.branchReport l δ i g =
      (D.branchOK l δ i).indicator (fun x => g ((D.branchJoint l δ i x).1,D.branchScore l δ i x)) := by
  ext1 x
  by_cases hx : x ∈ D.branchOK l δ i
  · rw [Set.indicator_of_mem hx, branchReport, tailReport, Set.indicator_of_mem
      (show tailOf x ∈ D.tailEvent l δ i x.1 (D.branchJoint l δ i x).1
        (D.branchJoint l δ i x).2.1 from hx)]
    rfl
  · rw [Set.indicator_of_notMem hx, branchReport, tailReport, Set.indicator_of_notMem
      (show tailOf x ∉ D.tailEvent l δ i x.1 (D.branchJoint l δ i x).1
        (D.branchJoint l δ i x).2.1 from hx)]

theorem branchReport_measurable (hl : Measurable (Function.uncurry l)) (δ : ℝ) (i : ℕ)
    (hg : Measurable g) : Measurable (D.branchReport l δ i g) := by
  rw [branchReport_eq]
  exact (hg.comp ((D.branchJoint_measurable hl δ i).fst.prodMk
    (D.branchScore_measurable hl δ i))).indicator (D.branchOK_measurable hl δ i)

end Source
end GaussianTilts.Local
