module

public import GaussianTilts.LocalTapes

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Local

/-! Parameterized interface for composing the compiled local sampler.
The input programs and output code are independent of the unknown oracle.
The hypotheses require only a one-query point evaluation and the supplied
latent sampling routine. -/

open Allocation
variable {d : ℕ} {A X β T : Type*} [MeasurableSpace A] [MeasurableSpace X]
  [MeasurableSpace β] [MeasurableSpace T]

abbrev LocalCode (A X : Type*) (d : ℕ) (T : Type*) [MeasurableSpace A]
    [MeasurableSpace X] [MeasurableSpace T] :=
  Code A X d (ForwardTape d T) (ReverseTape d T)

structure Request (oracle : Program A (X × Space d × β) ℝ)
    (draw : Program A (X × Space d × T) β) (f : A → ℝ)
    (ν : Measure β) (μ : Measure T) (l : X → Space d → β → ℝ) (δ ξ r B : ℝ) where
  ideal : X → Space d → β → ℝ
  source : X → Source d β T
  regular : ∀ x, Regular ν (l x) (ideal x) δ ξ
  tolerance : ξ ≤ tol d δ
  order : 1 ≤ r
  nonneg : 0 ≤ B
  exact : ∀ x, (source x).Exact ν μ (l x)
  cost : ∀ x u, queryCost μ ((source x).work u) r ≤ ENNReal.ofReal B
  measurableL : Measurable (fun z : X × Space d × β => l z.1 z.2.1 z.2.2)
  measurableDraw : Measurable (fun z : X × Space d × T => (source z.1).draw z.2.1 z.2.2)
  measurableWork : Measurable (fun z : X × Space d × T => (source z.1).work z.2.1 z.2.2)
  ready : Set (X × Space d × T)
  measurableReady : MeasurableSet ready
  full : ∀ x u, ∀ᵐ t ∂μ, (x,u,t) ∈ ready
  runsOracle : ∀ x u v, oracle.RunsLE f (x,u,v) (l x u v) 1
  runsDraw : ∀ x u t, (x,u,t) ∈ ready →
    draw.RunsLE f (x,u,t) ((source x).draw u t) ((source x).work u t)

structure Outcome (C : LocalCode A X d T) (f : A → ℝ)
    (ν : Measure β) (μ : Measure T) (l : X → Space d → β → ℝ) (δ r B : ℝ) where
  M : X → Operations (Space d) (ForwardTape d T) (ReverseTape d T)
  execution : Execution C f M (forwardLaw d μ) (reverseLaw d μ)
  estimate : ∀ x, Estimate (M x) (forwardLaw d μ) (reverseLaw d μ)
    (normalizedLog ν (l x) δ) r B
  mass_eq : ∀ x, (M x).K = mass d
  target_eq : ∀ x w, (M x).T w = Real.exp (normalizedLog ν (l x) δ w - logCost)
  measurableState : Measurable (fun x : X × ReverseTape d T => (M x.1).state x.2)
  measurableScore : Measurable (fun x : X × ReverseTape d T => (M x.1).score x.2)
  measurableOK : MeasurableSet {x : X × ReverseTape d T | x.2 ∈ (M x.1).ok}
  extra : X → Space d → ℝ≥0∞
  measurableExtra : Measurable (Function.uncurry extra)
  forward_bound : ∀ x w, (M x).forwardCost (forwardLaw d μ) r w ≤
    ENNReal.ofReal B + extra x w
  extra_bound : ∀ x q, 1 ≤ q → eLpNorm (extra x) (ENNReal.ofReal q) (gaussian d) ≤
    ENNReal.ofReal (forwardFactor r q)

def Supports (C : LocalCode A X d T) (oracle : Program A (X × Space d × β) ℝ)
    (draw : Program A (X × Space d × T) β) (δ : ℝ) : Prop :=
  ∀ {ν : Measure β} {μ : Measure T} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    {f : A → ℝ} {l : X → Space d → β → ℝ} {ξ r B : ℝ},
    Request oracle draw f ν μ l δ ξ r B →
      Nonempty (Outcome C f ν μ l δ r B)

def Compiler (A X : Type*) (d : ℕ) (β T : Type*) [MeasurableSpace A]
    [MeasurableSpace X] [MeasurableSpace β] [MeasurableSpace T] : Prop :=
  ∀ (δ : ℝ) (oracle : Program A (X × Space d × β) ℝ)
    (draw : Program A (X × Space d × T) β), ∃ C, Supports C oracle draw δ

end GaussianTilts.Local
