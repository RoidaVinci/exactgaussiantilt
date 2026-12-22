module

public import GaussianTilts.ProgramRoutines
public import GaussianTilts.LocalSource

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Local

/-! Public interface for the local record. G is the normalized log-tilt
divided by δ. B is the uniform conditional cost bound on the latent draw. -/

open Allocation

def momentCap := 1 + interiorCost

def forwardFactor (r q : ℝ) :=
  ((workCap 0:ℝ)^(r*q) + Real.exp 2 *
    ∑' i, (workCap i:ℝ)^(r*q) * Real.exp (-0.07*(amp i)^2))^(1/(r*q))

def reverseFactor (r : ℝ) :=
  (2*Real.exp 2 * ∑' i, coeff i * (workCap i:ℝ)^r)^(1/r)

theorem forwardFactor_nonneg (r q : ℝ) : 0 ≤ forwardFactor r q := by
  unfold forwardFactor
  exact Real.rpow_nonneg (add_nonneg (by positivity)
    (mul_nonneg (Real.exp_pos _).le (tsum_nonneg fun _ => by positivity))) _

theorem reverseFactor_nonneg (r : ℝ) : 0 ≤ reverseFactor r := by
  unfold reverseFactor
  exact Real.rpow_nonneg (mul_nonneg (by positivity) (tsum_nonneg fun i =>
    mul_nonneg (coeff_pos i).le (by positivity))) _

theorem momentCap_ge : 1 ≤ momentCap := by
  exact le_add_of_nonneg_right (mul_nonneg (Real.exp_pos _).le
    (tsum_nonneg fun i => (scoreEnvelope_pos i).le))

theorem reverseCap_ge : 1 ≤ reverseCap := by
  exact le_add_of_nonneg_right (mul_nonneg (by positivity) (tsum_nonneg fun i => (coeff_pos i).le))

def normalizedLog {d : ℕ} {β : Type*} [MeasurableSpace β]
    (ν : Measure β) (l : Space d → β → ℝ) (δ : ℝ) (x : Space d) :=
  (energy ν (l x) - energy (gaussian d) (fun u => energy ν (l u))) / δ

variable {d : ℕ} {A X F R : Type*}
  [MeasurableSpace A] [MeasurableSpace X] [MeasurableSpace F] [MeasurableSpace R]

structure Estimate (M : Operations (Space d) F R) (μF : Measure F) (μR : Measure R)
    (G : Space d → ℝ) (r B : ℝ) : Prop where
  law : M.ReverseLaw (gaussian d) μF μR
  k : M.K ≤ reverseCap
  log : ∀ x, Integrable (fun t => Real.log (M.S x t)) μF ∧
    G x - logCost ≤ ∫ t, Real.log (M.S x t) ∂μF
  integrable : Integrable (fun x : Space d × F => M.S x.1 x.2 ^ (9/4:ℝ))
    ((gaussian d).prod μF)
  moment : (∫ x, M.S x.1 x.2 ^ (9/4:ℝ) ∂(gaussian d).prod μF) ≤ momentCap
  reverse : queryCost μR M.reverseWork r ≤ ENNReal.ofReal (2*B + reverseFactor r)
  forward : ∀ q : ℝ, 1 ≤ q → eLpNorm (M.forwardCost μF r) (ENNReal.ofReal q) (gaussian d) ≤
    ENNReal.ofReal (B + forwardFactor r q)

structure Code (A X : Type*) (d : ℕ) (F R : Type*) [MeasurableSpace A]
    [MeasurableSpace X] [MeasurableSpace F] [MeasurableSpace R] where
  forward : Program A (X × Space d × F) ℝ
  reverse : Program A (X × R) (Allocation.Result (Space d))

/-- Ready sets must be jointly measurable even when the prefix is itself random. -/
structure Execution (C : Code A X d F R) (f : A → ℝ)
    (M : X → Operations (Space d) F R) (μF : Measure F) (μR : Measure R) where
  measurableS : Measurable (fun x : X × Space d × F => (M x.1).S x.2.1 x.2.2)
  measurableForwardWork : Measurable
    (fun x : X × Space d × F => (M x.1).forwardWork x.2.1 x.2.2)
  measurableResult : Measurable (fun x : X × R => (M x.1).result x.2)
  measurableReverseWork : Measurable (fun x : X × R => (M x.1).reverseWork x.2)
  forwardReady : Set (X × Space d × F)
  reverseReady : Set (X × R)
  measurableForwardReady : MeasurableSet forwardReady
  measurableReverseReady : MeasurableSet reverseReady
  forwardFull : ∀ x w, ∀ᵐ t ∂μF, (x,w,t) ∈ forwardReady
  reverseFull : ∀ x, ∀ᵐ t ∂μR, (x,t) ∈ reverseReady
  forward : ∀ x w t, (x,w,t) ∈ forwardReady →
    C.forward.RunsLE f (x,w,t) ((M x).S w t) ((M x).forwardWork w t)
  reverse : ∀ x t, (x,t) ∈ reverseReady →
    C.reverse.RunsLE f (x,t) ((M x).result t) ((M x).reverseWork t)

end GaussianTilts.Local
