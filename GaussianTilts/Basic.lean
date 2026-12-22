module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Mathlib.Probability.Moments.Tilted
public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Probability.Kernel.Representation
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Tactic
public import Mathlib.MeasureTheory.Order.Group.Lattice

@[expose] public section

/-! Gaussian measures, total variation, costs and the two input classes. -/

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts

/-- Ambient Euclidean space, with its Hilbert norm. -/
abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

abbrev gaussian (d : ℕ) := stdGaussian (Space d)

def target {d : ℕ} (f : Space d → ℝ) : Measure (Space d) :=
  (gaussian d).tilted f

def logZ {d : ℕ} (f : Space d → ℝ) := Real.log (∫ x, Real.exp (f x) ∂gaussian d)

/-- We use the supremum-over-events convention, so TV is at most one. -/
def TVLe {X : Type*} [MeasurableSpace X] (μ ν : Measure X) (ε : ℝ) : Prop :=
  ∀ s : Set X, MeasurableSet s → |μ.real s - ν.real s| ≤ ε

def IsInput {d : ℕ} (L : ℝ) (f : Space d → ℝ) := LipschitzWith L.toNNReal f

/-- The perturbed potential is a single fixed measurable function. -/
def IsObserved {d : ℕ} (B ξ : ℝ) (f : Space d → ℝ) : Prop :=
  Measurable f ∧ ∃ f₀ : Space d → ℝ, IsInput (Real.sqrt B) f₀ ∧ ∀ x, |f x - f₀ x| ≤ ξ

def rate (L : ℝ) := L * Real.exp (L ^ 2 / 8)
def scale (B : ℝ) := (1 + Real.sqrt B) * Real.exp (B / 8)
def tolerance (d : ℕ) (B c : ℝ) := c / ((1 + (d : ℝ)) ^ 3 * (1 + B) ^ 6)

/-- A single standard-normal seed independent of the queried function. -/
abbrev seedLaw := gaussianReal 0 1

theorem TVLe.refl {X : Type*} [MeasurableSpace X] (μ : Measure X) :
    TVLe μ μ 0 := by intro s _; simp

theorem TVLe.symm {X : Type*} [MeasurableSpace X] {μ ν : Measure X}
    {ε : ℝ} (h : TVLe μ ν ε) : TVLe ν μ ε := by
  intro s hs
  rw [abs_sub_comm]
  exact h s hs

theorem TVLe.mono {X : Type*} [MeasurableSpace X] {μ ν : Measure X}
    {ε δ : ℝ} (h : TVLe μ ν ε) (h' : ε ≤ δ) : TVLe μ ν δ :=
  fun s hs => (h s hs).trans h'

theorem TVLe.map {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ ν : Measure X} {ε : ℝ} (h : TVLe μ ν ε) {g : X → Y} (hg : Measurable g) :
    TVLe (μ.map g) (ν.map g) ε := by
  intro s hs
  simp only [Measure.real, Measure.map_apply hg hs]
  exact h _ (hg hs)

theorem input_zero (d : ℕ) (L : ℝ) : IsInput L (fun _ : Space d => (0 : ℝ)) := by
  exact LipschitzWith.of_dist_le_mul fun x y => by simp; positivity

theorem rate_pos {L : ℝ} (h : 0 < L) : 0 < rate L := mul_pos h (Real.exp_pos _)

theorem scale_pos (B : ℝ) : 0 < scale B := by unfold scale; positivity

theorem scale_sq {L : ℝ} (h : 0 ≤ L) :
    scale (L ^ 2) = (1 + L) * Real.exp (L ^ 2 / 8) := by
  simp [scale, Real.sqrt_sq h]

theorem scale_sq_le {L : ℝ} (h : 1 ≤ L) : scale (L ^ 2) ≤ 2 * rate L := by
  rw [scale_sq (by linarith), rate, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le

end GaussianTilts
