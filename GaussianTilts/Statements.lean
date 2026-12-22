module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Function.ConditionalLExpectation
public import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Moments.Variance

@[expose] public section

/-! Reader-facing specifications. Only Mathlib is imported here.
A run with n paid replies has a finite transcript witnessed by the
n actual queries. There is no access to a function as a data object. -/

open MeasureTheory ProbabilityTheory Real Filter Set
open scoped ENNReal
noncomputable section
namespace GaussianTilts.Paper

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

structure Algorithm (Q Y : Type) [MeasurableSpace Q] [MeasurableSpace Y] where
  Ω : Type
  [measurable : MeasurableSpace Ω]
  [standard : StandardBorelSpace Ω]
  μ : Measure Ω
  [probability : IsProbabilityMeasure μ]
  action : (n : ℕ) → Ω × (Fin n → ℝ) → Q ⊕ Y
  valid : ∀ n, Measurable (action n)

attribute [instance] Algorithm.measurable Algorithm.standard Algorithm.probability

variable {Q Y : Type} [MeasurableSpace Q] [MeasurableSpace Y]

/-- Each earlier action asks a query. The next one reports y. -/
def Algorithm.EndsAt (A : Algorithm Q Y) (f : Q → ℝ) (t : A.Ω) (y : Y) (n : ℕ) : Prop :=
  ∃ x : Fin n → Q,
    (∀ i : Fin n, A.action i.val
      (t,fun j => f (x ⟨j.val,j.isLt.trans i.isLt⟩)) = .inl (x i)) ∧
    A.action n (t,f ∘ x) = .inr y

/-- The r-th absolute moment to the power 1/r, with divergent moments
valued at infinity. In particular r = 1 measures the expected query count. -/
def work {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (N : Ω → ℕ) (r : ℝ) : ℝ≥0∞ :=
  (∫⁻ t, (N t : ℝ≥0∞) ^ r ∂μ) ^ (1/r)

/-- The reported output and paid count must be measurable and agree with
the finite transcript almost surely, including every failed internal trial. -/
def Algorithm.Solves (A : Algorithm Q Y) (f : Q → ℝ) (r : ℝ) (b : ℝ≥0∞)
    (good : Measure Y → Prop) : Prop :=
  ∃ (y : A.Ω → Y) (N : A.Ω → ℕ), Measurable y ∧ Measurable N ∧
    (∀ᵐ t ∂A.μ, A.EndsAt f t (y t) (N t)) ∧ good (A.μ.map y) ∧ work A.μ N r ≤ b

variable {d : ℕ}

def Lip (L : ℝ) (f : E d → ℝ) : Prop :=
  ∀ x y, |f x - f y| ≤ L * ‖x-y‖

def Observed (B ξ : ℝ) (f : E d → ℝ) : Prop :=
  Measurable f ∧ ∃ g, Lip (√B) g ∧ ∀ x, |f x - g x| ≤ ξ

def Z (f : E d → ℝ) := ∫ x, Real.exp (f x) ∂stdGaussian (E d)

def mass (f : E d → ℝ) (s : Set (E d)) :=
  (∫ x in s, Real.exp (f x) ∂stdGaussian (E d)) / Z f

def TV (f : E d → ℝ) (ε : ℝ) (ν : Measure (E d)) : Prop :=
  ∀ s, MeasurableSet s → |ν.real s - mass f s| ≤ ε

def Exact (f : E d → ℝ) (ν : Measure (E d)) : Prop :=
  ∀ s, MeasurableSet s → ν.real s = mass f s

def estimate (τ α : ℝ) (f : E d → ℝ) (ν : Measure ℝ) : Prop :=
  1 - α ≤ ν.real {x | |x - Real.log (Z f)| ≤ τ}

/-- The infimum is over budgets attained by a single policy valid on the
whole input class. The infimum of the empty set is infinity. -/
def best (L r : ℝ) (good : (E d → ℝ) → Measure Y → Prop) :=
  sInf {b : ℝ≥0∞ | ∃ A : Algorithm (E d) Y,
    ∀ f, Lip L f → A.Solves f r b (good f)}

def sampling (ε r L : ℝ) : ℝ≥0∞ :=
  ⨆ d : ℕ, ⨆ _ : 0 < d, best (d := d) L r (fun f => TV f ε)

def estimating (τ α L : ℝ) : ℝ≥0∞ :=
  ⨆ d : ℕ, ⨆ _ : 0 < d, best (d := d) L 1 (estimate τ α)

def Sharp : Prop :=
  (∀ ε : ℝ, 0 ≤ ε → ε < 1 → ∃ c > 0, ∀ᶠ L : ℝ in atTop,
    ENNReal.ofReal (c * L * Real.exp (L^2/8)) ≤ sampling ε 1 L) ∧
  (∀ r : ℝ, 1 ≤ r → ∃ C D : ℝ, 0 < C ∧ 0 < D ∧
    (∀ᶠ L : ℝ in atTop, sampling 0 r L ≤ ENNReal.ofReal (C * L * Real.exp (L^2/8))) ∧
    ∀ L : ℝ, 0 ≤ L → sampling 0 r L ≤ ENNReal.ofReal (D * (1+L) * Real.exp (L^2/8))) ∧
  ∀ ε r L : ℝ, 0 ≤ ε → 1 ≤ r → 0 ≤ L →
    sampling ε 1 L ≤ sampling ε r L ∧ sampling ε r L ≤ sampling 0 r L

def Robust : Prop :=
  ∀ r : ℝ, 1 ≤ r → ∃ c D : ℝ, 0 < c ∧ 0 < D ∧ ∀ (d : ℕ) (B ξ : ℝ),
    0 ≤ B → 0 ≤ ξ → ξ ≤ c / ((1+(d:ℝ))^3 * (1+B)^6) →
    ∃ A : Algorithm (E d) (E d), ∀ f, Observed B ξ f →
      0 < Z f ∧ A.Solves f r (ENNReal.ofReal (D * (1+√B) * Real.exp (B/8))) (Exact f)

end GaussianTilts.Paper
end

/-! A routine uses an ordinary input that may include a random tape.
After n scalar replies the routine either queries a point or returns a
value. It can read only the input and those n replies. -/

open MeasureTheory
noncomputable section
namespace GaussianTilts.Paper

structure Routine (Q X Y : Type) [MeasurableSpace Q] [MeasurableSpace X]
    [MeasurableSpace Y] where
  action : (n : ℕ) → X × (Fin n → ℝ) → Q ⊕ Y
  valid : ∀ n, Measurable (action n)

namespace Routine

variable {Q X Y : Type} [MeasurableSpace Q] [MeasurableSpace X] [MeasurableSpace Y]

/-- The transcript contains exactly n queries, followed by a report. -/
def EndsAt (A : Routine Q X Y) (f : Q → ℝ) (x : X) (y : Y) (n : ℕ) : Prop :=
  ∃ q : Fin n → Q,
    (∀ i : Fin n, A.action i.val
      (x,fun j => f (q ⟨j.val,j.isLt.trans i.isLt⟩)) = .inl (q i)) ∧
    A.action n (x,f ∘ q) = .inr y

/-- Charging at most n queries permits conservative upper bounds. -/
def RunsLE (A : Routine Q X Y) (f : Q → ℝ) (x : X) (y : Y) (n : ℕ) : Prop :=
  ∃ k ≤ n, A.EndsAt f x y k

end Routine
end GaussianTilts.Paper
end

/-! Gaussian mixture transport and conditional work. -/

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal
noncomputable section
namespace GaussianTilts.Paper

variable {d : ℕ}

/-- Probability law with density exp(f)/Z relative to the standard Gaussian. -/
def tilt (f : E d → ℝ) : Measure (E d) :=
  (stdGaussian (E d)).withDensity (fun x => ENNReal.ofReal (Real.exp (f x) / Z f))

def rawMixture (f : E d → ℝ) (b : ℝ) :=
  stdGaussian (E d) + ENNReal.ofReal (Real.exp b) • tilt f

def mixture (f : E d → ℝ) (b : ℝ) :=
  ENNReal.ofReal (1 / (1 + Real.exp b)) • rawMixture f b

/-- Every continuously differentiable function of finite gradient energy
must have a finite second moment and satisfy the variance inequality. -/
def Poincare (μ : Measure (E d)) (D : ℝ) : Prop :=
  0 ≤ D ∧ ∀ g : E d → ℝ, ContDiff ℝ 1 g →
    Integrable (fun x => ‖fderiv ℝ g x‖^2) μ →
    MemLp g 2 μ ∧ Var[g; μ] ≤ D * ∫ x, ‖fderiv ℝ g x‖^2 ∂μ

/-- The infimum is infinite if no finite constant is valid. -/
def poincareConstant (μ : Measure (E d)) : ℝ≥0∞ :=
  sInf {a | ∃ D : ℝ, Poincare μ D ∧ a = ENNReal.ofReal D}

/-- A single deterministic coupling works for every nonnegative offset
and all finite-energy C¹ tests. The normalized mixture has a sharp
Poincaré bound, witnessed by the one-dimensional linear potential. -/
def TransportClaim : Prop :=
  (∃ C : ℝ, 0 < C ∧ ∀ (d : ℕ) (L ξ : ℝ) (f : E d → ℝ),
    1 ≤ L → 0 ≤ ξ → ξ ≤ 1 → Observed (L^2) ξ f →
    0 < Z f ∧ IsProbabilityMeasure (tilt f) ∧
    ∃ T : E d → E d, Measurable T ∧ (stdGaussian (E d)).map T = tilt f ∧
      ∀ b : ℝ, 0 ≤ b → ∀ g : E d → ℝ, ContDiff ℝ 1 g →
        Integrable (fun x => ‖fderiv ℝ g x‖^2) (rawMixture f b) →
        Integrable (fun x => (g (T x) - g x)^2) (stdGaussian (E d)) ∧
        (∫ x, (g (T x) - g x)^2 ∂stdGaussian (E d)) ≤
          C * (Real.exp (L^2/8) / L) * (Real.exp (-b/4) + Real.exp (-L^2/128)) *
          ∫ x, ‖fderiv ℝ g x‖^2 ∂rawMixture f b) ∧
  (∀ A : ℝ, 0 ≤ A → ∃ C : ℝ, 0 < C ∧ ∀ (d : ℕ) (L ξ b : ℝ) (f : E d → ℝ),
    1 ≤ L → 0 ≤ ξ → ξ ≤ 1 → Observed (L^2) ξ f → |b| ≤ A →
    IsProbabilityMeasure (mixture f b) ∧
    Poincare (mixture f b) (C * (Real.exp (L^2/8) / L)) ∧
    poincareConstant (mixture f b) ≤ ENNReal.ofReal (C * (Real.exp (L^2/8) / L))) ∧
  (∃ c : ℝ, 0 < c ∧ ∀ L : ℝ, 1 ≤ L →
    Lip L (fun x : E 1 => L * x 0) ∧
    ENNReal.ofReal (c * (Real.exp (L^2/8) / L)) ≤
      poincareConstant (mixture (fun x : E 1 => L * x 0) 0))

/-- Condition on the indicated sigma-field before taking the r-th root.
The conditional expectation may be infinite. -/
def conditionalWork {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (m : MeasurableSpace Ω) (W : Ω → ℝ≥0∞) (r : ℝ) :=
  fun z => μ⁻[fun t => W t ^ r | m] z ^ (1/r)

/-- The endpoint X is a measurable function of the path w. Work W can
depend on all additional randomness. Only the conditional cost is measured
in L²ʳ, and no integrability assumption is imposed on W. -/
def BridgeClaim : Prop :=
  ∀ {d : ℕ} {Ω H : Type} [MeasurableSpace Ω] [mH : MeasurableSpace H]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {w : Ω → H} {X : Ω → E d} {f : E d → ℝ},
    Measurable w → Measurable[mH.comap w] X → μ.map X = stdGaussian (E d) →
    Measurable f → Integrable (fun x => Real.exp (f x)) (stdGaussian (E d)) →
    ∀ (W : Ω → ℝ≥0∞) (r : ℝ), Measurable W → 0 < r →
      ∃ c : E d → ℝ≥0∞, Measurable c ∧
        conditionalWork μ (MeasurableSpace.comap X inferInstance) W r = c ∘ X ∧
        eLpNorm c (ENNReal.ofReal (2*r)) (tilt f) ≤
          eLpNorm (conditionalWork μ (mH.comap w) W r) (ENNReal.ofReal (2*r))
            (μ.withDensity (fun z => ENNReal.ofReal (Real.exp (f (X z)) / Z f)))

end GaussianTilts.Paper
end

/-! Finite-height cap, exact small-budget sampler, normalizer estimation
and rounded observations. The work bounds apply to the full run. -/

open MeasureTheory ProbabilityTheory Real Filter Set
open scoped ENNReal
noncomputable section
namespace GaussianTilts.Paper

def Φ (h : ℝ) := (gaussianReal 0 1).real (Iic h)

/-- The nonnegative cost makes a negative right side automatic. -/
def CapClaim : Prop :=
  (∀ (L h ε : ℝ), 0 < L → 0 < h →
    let A := Real.exp (L^2/2-L*h) * Φ (L-h)
    ENNReal.ofReal ((A / (Φ h + A) - ε) / (1 - Φ h)) ≤ sampling ε 1 L + 1) ∧
  ENNReal.ofReal (√(2*π) / 4) ≤
    liminf (fun L => sampling 0 1 L / ENNReal.ofReal (L * Real.exp (L^2/8))) atTop

def UnitClaim : Prop :=
  ∀ r : ℝ, 1 ≤ r → ∃ c D : ℝ, 0 < c ∧ 0 < D ∧ ∀ (d : ℕ) (B ξ : ℝ),
    0 ≤ B → B ≤ 1 → 0 ≤ ξ → ξ ≤ c / ((1+(d:ℝ))^3 * (1+B)^6) →
    ∃ A : Algorithm (E d) (E d), ∀ f, Observed B ξ f →
      0 < Z f ∧ A.Solves f r (ENNReal.ofReal D) (Exact f)

def PilotClaim : Prop :=
  ∀ r : ℝ, 1 ≤ r → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (d : ℕ) (B ξ τ α : ℝ),
    0 ≤ B → 0 ≤ ξ → ξ ≤ c / ((1+(d:ℝ))^3 * (1+B)^6) →
    0 < τ → τ ≤ 1 → 0 < α → α ≤ 1/4 →
    ∃ A : Algorithm (E d) ℝ, ∀ f, Observed B ξ f → 0 < Z f ∧
      A.Solves f r (ENNReal.ofReal
        (C * ((1+√B) * Real.exp (B/8) * τ⁻¹^2 * Real.log (2/τ) * Real.log (1/α))))
        (estimate τ α f)

/-- The expected work of estimating log Z for fixed accuracy and risk. -/
def EstimationClaim : Prop :=
  ∀ (τ α : ℝ), 0 < τ → 0 < α → α < 1/2 →
    ENNReal.ofReal ((1-2*α) * √(π / (2*(Real.exp (2*τ)-1)))) ≤
      liminf (fun L => estimating τ α L / ENNReal.ofReal (L * Real.exp (L^2/8))) atTop ∧
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ L : ℝ in atTop,
      ENNReal.ofReal (c * L * Real.exp (L^2/8)) ≤ estimating τ α L ∧
      estimating τ α L ≤ ENNReal.ofReal (C * L * Real.exp (L^2/8))

variable {d : ℕ} {Y : Type} [MeasurableSpace Y]

/-- Only integer tuples can be queried. The supplied reply table is fixed.
The comparison measure is the ideal tilt pushed through the same map ρ. -/
def OnGrid (a η L ε r D : ℝ) (ρ : E d → Y) : Prop :=
  ∃ A : Algorithm (Fin d → ℤ) Y, ∀ f, Lip L f →
    ∀ reply : (Fin d → ℤ) → ℝ,
      (∀ k, |reply k - f (WithLp.toLp 2 (fun i => a * (k i : ℝ)))| ≤ η) →
      A.Solves reply r (ENNReal.ofReal D) (fun ν =>
        ∀ s, MeasurableSet s → |ν.real s - ((tilt f).map ρ).real s| ≤ ε)

def RoundingClaim : Prop :=
  ∀ r : ℝ, 1 ≤ r →
  (∃ c D : ℝ, 0 < c ∧ 0 < D ∧ ∀ (d : ℕ) (a η L B : ℝ),
    0 < a → 0 ≤ η → 0 ≤ L → L^2 ≤ B →
    let b := η + L*a*√(d:ℝ)
    b ≤ c / ((1+(d:ℝ))^3 * (1+B)^6) →
    ∀ (Y : Type) [MeasurableSpace Y] (ρ : E d → Y), Measurable ρ →
      OnGrid a η L (Real.exp (2*b)-1) r (D * (1+√B) * Real.exp (B/8)) ρ) ∧
  (∃ K D : ℝ, 0 < K ∧ 0 < D ∧ ∀ (d : ℕ) (L ε : ℝ), 0 < d → 0 ≤ L → 0 < ε → ε ≤ 1 →
    ∃ n : ℕ, (n:ℝ) ≤ K * (1+Real.log d+Real.log (1+L)+Real.log (1/ε)) ∧
      ∀ (Y : Type) [MeasurableSpace Y] (ρ : E d → Y), Measurable ρ →
        OnGrid (1/(2:ℝ)^n) (1/(2:ℝ)^n) L ε r
          (D * (1+L) * Real.exp (L^2/8)) ρ)

end GaussianTilts.Paper
end

/-! Allocation with a forward score tape and a reverse trial tape.
A routine for scoring at x can sample any record conditionally on x
and discard everything except the score. A successful reverse trial
must reproduce the weighted joint law of the state and that same score.
The trial can also fail. Its work bound b applies on the entire tape.

Only the tape laws, the moment order and three scalar-query routines
are fixed when the algorithm is chosen. The reference law, weights and
work functions below can all depend on the oracle. -/

open MeasureTheory
open scoped ENNReal
noncomputable section
namespace GaussianTilts.Paper

open Classical in
/-- The cost of all attempts, including failures, is controlled by H
and a weighted integral of the conditional cost C. The final inequality
is the Cauchy–Schwarz estimate under a dominating measure. -/
def AllocationClaim : Prop :=
  ∀ (r K₀ z₀ : ℝ), 1 ≤ r → 1 ≤ K₀ → 0 < z₀ → ∃ c : ℝ, 0 < c ∧
  ∀ (Q X U V : Type) [MeasurableSpace Q] [Nonempty Q] [MeasurableSpace X]
     [MeasurableSpace U] [StandardBorelSpace U] [MeasurableSpace V] [StandardBorelSpace V]
     (μ : Measure U) (ν : Measure V) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
     (target : Routine Q X ℝ) (forward : Routine Q (X × U) ℝ)
     (reverse : Routine Q V (Unit ⊕ (X × ℝ))),
  ∃ A : Algorithm Q X, ∀ (f : Q → ℝ) (P : Measure X) [IsProbabilityMeasure P]
     (T : X → ℝ) (S : X → U → ℝ) (K : ℝ) (ok : Set V) (v : V → X × ℝ)
     (a : X → U → ℕ) (b : V → ℕ),
    Measurable f → Measurable T → (∀ x, 0 < T x) →
    Measurable (Function.uncurry S) → (∀ x u, 0 < S x u) →
    1 ≤ K → K ≤ K₀ → MeasurableSet ok → Measurable v → (∀ t ∈ ok, 0 < (v t).2) →
    Measurable (Function.uncurry a) → Measurable b →
    (∀ᵐ x ∂P, target.RunsLE f x (T x) 2) →
    (∀ᵐ x ∂P, ∀ᵐ u ∂μ, forward.RunsLE f (x,u) (S x u) (a x u)) →
    (∀ᵐ t ∂ν, reverse.RunsLE f t (if t ∈ ok then .inr (v t) else .inl ()) (b t)) →
    (ν.restrict ok).map v =
      ((P.prod μ).withDensity (fun p => ENNReal.ofReal (S p.1 p.2 / K))).map
        (fun p => (p.1, S p.1 p.2)) →
    (∀ᵐ x ∂P, Integrable (fun u => Real.log (S x u)) μ ∧
      Real.log (T x) ≤ ∫ u, Real.log (S x u) ∂μ) →
    z₀ ≤ (∫ x, T x ∂P) →
    let H := work ν b r
    let C := fun x => work μ (a x) r
    let s := fun x => ∫⁻ u, ENNReal.ofReal (S x u) ∂μ
    let W := (∫⁻ x, s x * C x ^ r ∂P) ^ (1 / r)
    Integrable T P ∧
    A.Solves f r (ENNReal.ofReal c * (1 + H + W))
      (fun law => ∀ E, MeasurableSet E →
        law.real E = (∫ x in E, T x ∂P) / (∫ x, T x ∂P)) ∧
    ∀ (D : Measure X) [SigmaFinite D], P.withDensity s ≪ D →
      W ≤ eLpNorm ((P.withDensity s).rnDeriv D) 2 D ^ (1 / r) *
        eLpNorm C (ENNReal.ofReal (2*r)) D

end GaussianTilts.Paper
end

/-! The local Gaussian proposal. The only calls to the unknown scalar
oracle are made through finite transcripts. The supplied latent sampler
and all new routines may read ordinary inputs and independent tapes. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal
noncomputable section
namespace GaussianTilts.Paper

variable {d : ℕ} {Q β T : Type} [MeasurableSpace Q] [MeasurableSpace β] [MeasurableSpace T]

/-- Log partition over the latent variable at a fixed center. -/
def localF (ν : Measure β) (l : E d × β → ℝ) (u : E d) :=
  Real.log (∫ v, Real.exp (l (u,v)) ∂ν)

/-- At each u the supplied routine samples the latent conditional law.
The uniform cost bound applies at every center, including random centers
chosen by an outer algorithm with an independent tape. -/
def Latent (a : Routine Q (E d × T) β) (f : Q → ℝ) (μ : Measure T) (ν : Measure β)
    (l : E d × β → ℝ) (r D : ℝ) : Prop :=
  ∃ (v : E d × T → β) (N : E d × T → ℕ), Measurable v ∧ Measurable N ∧
    ∀ u, (∀ᵐ t ∂μ, a.RunsLE f (u,t) (v (u,t)) (N (u,t))) ∧
      μ.map (fun t => v (u,t)) = ν.withDensity (fun z =>
        ENNReal.ofReal (Real.exp (l (u,z)) / ∫ w, Real.exp (l (u,w)) ∂ν)) ∧
      work μ (fun t => N (u,t)) r ≤ ENNReal.ofReal D

/-- The forward routine reports a positive score at the given x. The
reverse routine reports either failure or one state and its score. -/
structure Proposal (Q : Type) [MeasurableSpace Q] (d : ℕ) where
  U : Type
  V : Type
  [measurableU : MeasurableSpace U]
  [measurableV : MeasurableSpace V]
  [standardU : StandardBorelSpace U]
  [standardV : StandardBorelSpace V]
  μ : Measure U
  ρ : Measure V
  [probabilityU : IsProbabilityMeasure μ]
  [probabilityV : IsProbabilityMeasure ρ]
  forward : Routine Q (E d × U) ℝ
  reverse : Routine Q V (Unit ⊕ (E d × ℝ))

attribute [instance] Proposal.measurableU Proposal.measurableV Proposal.standardU
  Proposal.standardV Proposal.probabilityU Proposal.probabilityV

open Classical in
/-- On success the reverse pair has the score-weighted joint measure
used by allocation. A failed trial contributes no mass to this measure
and still contributes its full query cost. -/
def Proposal.Valid (A : Proposal Q d) (f : Q → ℝ) (g : E d → ℝ)
    (δ K C r D R : ℝ) (B : ℝ → ℝ) : Prop :=
  ∃ (S : E d × A.U → ℝ) (ok : Set A.V) (Y : A.V → E d × ℝ)
    (N : E d × A.U → ℕ) (M : A.V → ℕ) (P : E d → ℝ),
    Measurable S ∧ MeasurableSet ok ∧ Measurable Y ∧ Measurable N ∧ Measurable M ∧ Measurable P ∧
    (∀ z, 0 < S z) ∧ (∀ v ∈ ok, 0 < (Y v).2) ∧ (∀ x, 0 ≤ P x) ∧
    (∀ x, ∀ᵐ u ∂A.μ, A.forward.RunsLE f (x,u) (S (x,u)) (N (x,u))) ∧
    (∀ᵐ v ∂A.ρ, A.reverse.RunsLE f v (if v ∈ ok then .inr (Y v) else .inl ()) (M v)) ∧
    (A.ρ.restrict ok).map Y =
      (((stdGaussian (E d)).prod A.μ).withDensity (fun z => ENNReal.ofReal (S z / K))).map
        (fun z => (z.1,S z)) ∧
    (∀ x, Integrable (fun u => Real.log (S (x,u))) A.μ ∧
      g x / δ - C ≤ ∫ u, Real.log (S (x,u)) ∂A.μ) ∧
    eLpNorm S (ENNReal.ofReal (9/4)) ((stdGaussian (E d)).prod A.μ) ≤ ENNReal.ofReal C ∧
    work A.ρ M r ≤ ENNReal.ofReal (R * (1+D)) ∧
    (∀ x, work A.μ (fun u => N (x,u)) r ≤ ENNReal.ofReal (D + P x)) ∧
    ∀ q : ℝ, 1 ≤ q → eLpNorm P (ENNReal.ofReal q) (stdGaussian (E d)) ≤ ENNReal.ofReal (B q)

/-- Lemma 10. The constants are uniform in dimension, precision and
latent law. A single program pair works for all admissible oracles,
and the same forward allowance P works for all outer moments. Taking
the latent space to be a singleton permits a free latent draw. -/
def LocalClaim : Prop :=
  ∃ (c C : ℝ) (R : ℝ → ℝ) (B : ℝ → ℝ → ℝ),
    0 < c ∧ 0 < C ∧ (∀ r, 0 < R r) ∧ (∀ r q, 0 ≤ B r q) ∧
    ∀ d : ℕ, 0 < d → ∃ K : ℝ, 1 ≤ K ∧ K ≤ C ∧
    ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
    ∀ (Q β T : Type) [MeasurableSpace Q] [Nonempty Q] [MeasurableSpace β]
      [StandardBorelSpace β] [MeasurableSpace T] [StandardBorelSpace T]
      (μ : Measure T) [IsProbabilityMeasure μ]
      (eval : Routine Q (E d × β) ℝ) (draw : Routine Q (E d × T) β),
    ∃ A : Proposal Q d,
      ∀ (ν : Measure β) [IsProbabilityMeasure ν] (f : Q → ℝ) (l : E d × β → ℝ)
        (ξ r D : ℝ), Measurable f → Measurable l →
        0 ≤ ξ → ξ ≤ c * δ / (1 + (d:ℝ))^2 → 1 ≤ r → 0 ≤ D →
        (∃ l₀ : E d × β → ℝ, (∀ v, Lip δ (fun u => l₀ (u,v))) ∧
          ∀ z, |l z - l₀ z| ≤ ξ) →
        (∀ u, Integrable (fun v => Real.exp (l (u,v))) ν) →
        (∀ z, eval.RunsLE f z (l z) 1) → Latent draw f μ ν l r D →
        Integrable (fun u => Real.exp (localF ν l u)) (stdGaussian (E d)) ∧
        0 < Z (localF ν l) ∧ A.Valid f (fun x => localF ν l x - Real.log (Z (localF ν l))) δ K C r D (R r) (B r)

end GaussianTilts.Paper
end

/-! A short Gaussian increment. Each slot carries its own Gaussian candidate,
two independent pilot draws and an independent uniform threshold. The first
slot has index none. All other slots have indices some i. -/

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal
noncomputable section
namespace GaussianTilts.Paper

namespace Increment
variable {d m : ℕ}

def F (f : E d → ℝ) (B s : ℝ) (x : E d) :=
  Real.log (Z (fun v => f (x + √(1-s/B) • v)))

def g (f : E d → ℝ) (B s h : ℝ) (x w : E d) :=
  F f B (s+h) (x + √(h/B) • w) - F f B s x

abbrev seed := gaussianReal 0 1
abbrev Slot (d : ℕ) := E d × ℝ
abbrev Batch (d m : ℕ) := Option (Fin m) → Slot d
abbrev slotLaw (d : ℕ) := (stdGaussian (E d)).prod seed
abbrev batchLaw (d m : ℕ) := Measure.pi (fun _ : Option (Fin m) => slotLaw d)

/-- A scalar seed is split into independent seeds for the two pilots
and an independent uniform variable for thresholding. U carries the
separate random tape for the extra score. -/
structure Plan (d : ℕ) where
  U : Type
  [measurable : MeasurableSpace U]
  [standard : StandardBorelSpace U]
  ν : Measure U
  [probability : IsProbabilityMeasure ν]
  split : ℝ → (ℝ × ℝ) × unitInterval
  independent : MeasurePreserving split seed ((seed.prod seed).prod volume)
  pair : Routine (E d) ((E d × E d) × ℝ) ℝ
  extra : Routine (E d) (E d × E d × U) ℝ

attribute [instance] Plan.measurable Plan.standard Plan.probability

variable {a : Plan d}

structure Record (a : Plan d) where
  plus : (E d × E d) × ℝ → ℝ
  minus : E d × ℝ → ℝ
  star : E d × E d × a.U → ℝ
  mp : Measurable plus
  mm : Measurable minus
  ms : Measurable star

abbrev Tape (a : Plan d) (m : ℕ) := ℝ × (Fin m → Slot d) × a.U
abbrev tapeLaw (a : Plan d) (m : ℕ) :=
  seed.prod ((Measure.pi (fun _ : Fin m => slotLaw d)).prod a.ν)

namespace Record
variable (p : Record a) (x : E d)

def estimate (z : Slot d) :=
  p.plus ((x,z.1),(a.split z.2).1.1) - p.minus (x,(a.split z.2).1.2)

def flag := {z : Slot d | 0.49 + 0.02 * ((a.split z.2).2 : ℝ) ≤ p.estimate x z}.indicator
  (fun _ => (1:ℝ))

def weight (z : Slot d) := Real.exp (min (max (p.estimate x z) (-1)) 1)

def R (t : Batch d m) := p.weight x (t none) / ((∑ i, p.weight x (t i)) / ((m:ℝ)+1))

def S (n : ℝ) (w : E d) (t : Tape a m) :=
  let c : Batch d m := fun
    | none => (w,t.1)
    | some i => t.2.1 i
  p.R x c + Real.exp (-√n/2) * p.flag x (w,t.1) * p.star (x,w,t.2.2)

def costScale (b : ℝ) := (1+√b) * Real.exp (b/8)

/-- Both scalar routines are fixed before the oracle is given. The pilot
work bound holds at every w. For the local routine it is averaged over w. -/
def Implemented (f : E d → ℝ) (B s h n r D : ℝ) : Prop :=
  ∃ (P : (E d × E d) × ℝ → ℕ) (L : E d × E d × a.U → ℕ), Measurable P ∧ Measurable L ∧
    ∀ x : E d, (∀ w : E d,
      (∀ᵐ t ∂seed, a.pair.EndsAt f ((x,w),t) (p.estimate x (w,t)) (P ((x,w),t))) ∧
      work seed (fun t => P ((x,w),t)) r ≤ ENNReal.ofReal (D*n^8*costScale (B-s)) ∧
      (∀ᵐ u ∂a.ν, a.extra.RunsLE f (x,w,u) (p.star (x,w,u)) (L (x,w,u)))) ∧
    eLpNorm (fun w => work a.ν (fun u => L (x,w,u)) r) (ENNReal.ofReal r)
      (stdGaussian (E d)) ≤ ENNReal.ofReal (D*costScale (B-s-h) + D)

def Pilots (f : E d → ℝ) (B s h n : ℝ) : Prop :=
  seed.real {t | 1/(2*n^2) < |p.minus (x,t) - F f B s x|} ≤ Real.exp (-(n^2))/2 ∧
  ∀ w : E d,
    seed.real {t | 1/(2*n^2) < |p.plus ((x,w),t) - F f B (s+h) (x + √(h/B) • w)|} ≤
      Real.exp (-(n^2))/2 ∧
    seed.real {t | 1/n^2 < |p.estimate x (w,t) - g f B s h x w|} ≤ Real.exp (-(n^2))

def Extra (b : E d → ℝ) (n C : ℝ) : Prop :=
  (∀ w, (∀ u, 0 < p.star (x,w,u)) ∧ Integrable (fun u => Real.log (p.star (x,w,u))) a.ν ∧
    √n * b w - C ≤ ∫ u, Real.log (p.star (x,w,u)) ∂a.ν) ∧
  Integrable (fun z => p.star (x,z) ^ (9/4:ℝ)) ((stdGaussian (E d)).prod a.ν) ∧
  (∫ z, p.star (x,z) ^ (9/4:ℝ) ∂(stdGaussian (E d)).prod a.ν) ≤ C

/-- Swapping a weight-proportional choice of whole slot into the first
position has density R on the entire batch, even on pilot errors. -/
def Central (m : ℕ) : Prop :=
  (∫ t, p.R x t ∂batchLaw d m) = 1 ∧
  ∀ ψ : Batch d m → ℝ≥0∞, Measurable ψ →
    (∫⁻ t, ∑ i, ENNReal.ofReal (p.weight x (t i) / ∑ j, p.weight x (t j)) *
      ψ (t ∘ Equiv.swap none i) ∂batchLaw d m) =
    ∫⁻ t, ENNReal.ofReal (p.R x t) * ψ t ∂batchLaw d m

/-- The three final integrals measure requests under the reference,
tilted and central reverse laws respectively. -/
def Bounds (b : E d → ℝ) (n C : ℝ) (m : ℕ) : Prop :=
  Z b = 1 ∧ p.Central x m ∧
  (∀ w, (∀ t : Tape a m, 0 < p.S x n w t) ∧
    Integrable (fun t => Real.log (p.S x n w t)) (tapeLaw a m) ∧
    b w - C/n^2 ≤ ∫ t, Real.log (p.S x n w t) ∂tapeLaw a m) ∧
  Integrable (fun z => Real.exp (-b z.1) * p.S x n z.1 z.2 ^ 2)
    ((stdGaussian (E d)).prod (tapeLaw a m)) ∧
  (∫ z, Real.exp (-b z.1) * p.S x n z.1 z.2 ^ 2
    ∂(stdGaussian (E d)).prod (tapeLaw a m)) ≤ 1+C/n^2 ∧
  Integrable (p.flag x) (slotLaw d) ∧
  Integrable (fun z => p.flag x z * Real.exp (b z.1)) (slotLaw d) ∧
  Integrable (fun t => p.R x t * p.flag x (t none)) (batchLaw d m) ∧
  (∫ z, p.flag x z ∂slotLaw d) ≤ C * Real.exp (-n/64) ∧
  (∫ z, p.flag x z * Real.exp (b z.1) ∂slotLaw d) ≤ C * Real.exp (-n/64) ∧
  (∫ t, p.R x t * p.flag x (t none) ∂batchLaw d m) ≤ C * Real.exp (-n/64)

end Record
end Increment

/-- Lemma 14. The score constants hold uniformly for all sufficiently
fine grids, all admissible segments and all prefixes. There are n² slots,
one distinguished and n²−1 additional. -/
def StepClaim : Prop :=
  ∃ (N₀ : ℕ) (C : ℝ), 24 ≤ N₀ ∧ 0 < C ∧ ∀ r : ℝ, 1 ≤ r →
    ∃ D : ℝ, 0 < D ∧ ∀ N : ℕ, N₀ ≤ N → ∃ c : ℝ, 0 < c ∧
    ∀ (d n : ℕ) (B s h ξ : ℝ), 0 < d → 1 ≤ B → 0 ≤ s → 0 < h → s+h ≤ B →
      h ≤ 1/(n:ℝ) → N ≤ n → (n:ℝ) ≤ N*(1+B)^2 →
      0 ≤ ξ → ξ ≤ c / ((1+(d:ℝ))^3 * (1+B)^6) →
      ∃ a : Increment.Plan d, ∀ f, Observed B ξ f →
        ∃ p : Increment.Record a, p.Implemented f B s h n r D ∧ ∀ x,
          p.Pilots x f B s h n ∧ p.Extra x (Increment.g f B s h x) n C ∧
          p.Bounds x (Increment.g f B s h x) n C (n^2-1)

end GaussianTilts.Paper
end

/-! One mixed reverse step. The ordered record contains every candidate
and both of its pilot values, the real threshold, and either a dummy
or the entire local record. Failure is a separate outcome. -/

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal
noncomputable section
namespace GaussianTilts.Paper
namespace Reverse

variable {d m : ℕ} {U Ω : Type} [MeasurableSpace U] [MeasurableSpace Ω]

abbrev Index (m : ℕ) := Option (Fin m)
abbrev Slot (d : ℕ) := E d × ℝ × ℝ
abbrev Batch (d m : ℕ) := Index m → Slot d
abbrev Stored (d m : ℕ) (Ω : Type) := Batch d m × ℝ × (Unit ⊕ Ω)
abbrev Result (d m : ℕ) (Ω : Type) := Unit ⊕ Stored d m Ω
abbrev seeds := Increment.seed.prod Increment.seed
abbrev slots (d : ℕ) := (stdGaussian (E d)).prod seeds
abbrev batches (d m : ℕ) := Measure.pi (fun _ : Index m => slots d)

/-- Replace the fresh, independent pilot seeds of every slot by the
two observed pilot values, keeping the candidates in the same order. -/
def array (p : Slot d → ℝ × ℝ) (b : Batch d m) : Batch d m :=
  fun i => ((b i).1,p (b i))

def gap (z : Slot d) := z.2.1 - z.2.2
def weight (z : Slot d) := Real.exp (min (max (gap z) (-1)) 1)
def R (c : Batch d m) := weight (c none) / ((∑ i, weight (c i)) / ((m:ℝ)+1))
def threshold (u : unitInterval) : ℝ := 0.49 + 0.02 * (u:ℝ)

def store (F : E d × U → Ω) (c : Batch d m) (t : U × unitInterval) : Stored d m Ω :=
  (c,threshold t.2,if threshold t.2 ≤ gap (c none) then .inr (F ((c none).1,t.1))
    else .inl ())

/-- The reference law in Appendix G.2. The local record uses an independent tape. -/
def reference (p : Slot d → ℝ × ℝ) (μ : Measure U) (F : E d × U → Ω) (m : ℕ) :=
  ((batches d m).prod (μ.prod (volume : Measure unitInterval))).map
    (fun z => store F (array p z.1) z.2)

/-- The central branch selects by weight, swaps whole slots, then uses
a fresh threshold and draws a local record precisely when requested. -/
def central (p : Slot d → ℝ × ℝ) (μ : Measure U) (F : E d × U → Ω)
    (ψ : Result d m Ω → ℝ≥0∞) :=
  ∫⁻ b, ∑ i, ENNReal.ofReal (weight (array p b i) / ∑ j, weight (array p b j)) *
    ∫⁻ t, ψ (.inr (store F (array p b ∘ Equiv.swap none i) t))
      ∂μ.prod (volume : Measure unitInterval) ∂batches d m

/-- Q is the law of one local reverse trial, including its failure symbol.
The equality tests the entire local record jointly with the state. -/
def LocalLaw (μ : Measure U) (F : E d × U → Ω) (s : E d × Ω → ℝ) (K : ℝ)
    (Q : Measure (Unit ⊕ (E d × Ω))) : Prop :=
  ∀ φ : E d × Ω → ℝ≥0∞, Measurable φ →
    (∫⁻ y, Sum.elim (fun _ => 0) φ y ∂Q) =
      ∫⁻ z, ENNReal.ofReal (s (z.1,F z) / K) * φ (z.1,F z) ∂(stdGaussian (E d)).prod μ

abbrev Fill (d m : ℕ) := ((ℝ × ℝ) × (Fin m → Slot d)) × unitInterval

/-- The local branch keeps its original state and record. It supplies
fresh pilots for the first slot and fresh candidates and pilots for the
other slots. Either kind of rejection ends this trial. -/
def finish (p : Slot d → ℝ × ℝ) (y : Unit ⊕ (E d × Ω)) (a : Fill d m) : Result d m Ω :=
  Sum.elim (fun _ => .inl ()) (fun z =>
    let b : Batch d m := fun
      | none => (z.1,a.1.1)
      | some i => a.1.2 i
    let c := array p b
    if threshold a.2 ≤ gap (c none) then .inr (c,threshold a.2,.inr z.2) else .inl ()) y

def rare (p : Slot d → ℝ × ℝ) (Q : Measure (Unit ⊕ (E d × Ω))) (m : ℕ) :=
  (Q.prod ((seeds.prod (Measure.pi (fun _ : Fin m => slots d))).prod
    (volume : Measure unitInterval))).map (Function.uncurry (finish p))

def extra (s : E d × Ω → ℝ) (z : Stored d m Ω) : ℝ :=
  Sum.elim (fun _ => 0) (fun u => s ((z.1 none).1,u)) z.2.2

/-- The reverse identity in Appendix G.2, including the missing mass. Any measurable test
can inspect the complete stored record or distinguish the failure atom. -/
def Mixed (p : Slot d → ℝ × ℝ) (μ : Measure U) (F : E d × U → Ω)
    (s : E d × Ω → ℝ) (K : ℝ) (Q : Measure (Unit ⊕ (E d × Ω))) (m : ℕ) (n : ℝ) : Prop :=
  let P := reference p μ F m
  let κ := Real.exp (-√n/2)
  let L := 1 + κ*K
  IsProbabilityMeasure P ∧ IsProbabilityMeasure (rare p Q m) ∧ Integrable (extra s) P ∧
  ∀ ψ : Result d m Ω → ℝ≥0∞, Measurable ψ →
    (ENNReal.ofReal L)⁻¹ * (central p μ F ψ +
      ENNReal.ofReal (κ*K) * ∫⁻ z, ψ z ∂rare p Q m) =
    (∫⁻ z, ENNReal.ofReal ((R z.1 + κ * extra s z) / L) * ψ (.inr z) ∂P) +
      ENNReal.ofReal (κ / L * (K - ∫ z, extra s z ∂P)) * ψ (.inl ())

/-- A routine returning both pilot values on independent seeds. The
baseline uses a fresh seed per slot even though its law is independent
of the candidate. Both calls are charged on every trial. -/
def PilotPair : Prop :=
  ∀ r : ℝ, 1 ≤ r → ∃ c D : ℝ, 0 < c ∧ 0 < D ∧
    ∀ (d : ℕ) (B s h n ξ : ℝ), 1 ≤ B → 0 ≤ s → 0 < h → s+h ≤ B →
      24 ≤ n → h ≤ 1/n → 0 ≤ ξ → ξ ≤ c / (1 + (d:ℝ))^3 →
      ∃ A : Routine (E d) ((E d × E d) × ℝ × ℝ) (ℝ × ℝ),
      ∀ f, Observed B ξ f →
        ∃ (plus : (E d × E d) × ℝ → ℝ) (minus : E d × ℝ → ℝ)
          (N : (E d × E d) × ℝ × ℝ → ℕ),
        Measurable plus ∧ Measurable minus ∧ Measurable N ∧ ∀ x w,
          (∀ᵐ t ∂seeds, A.EndsAt f ((x,w),t) (plus ((x,w),t.1),minus (x,t.2)) (N ((x,w),t))) ∧
          work seeds (fun t => N ((x,w),t)) r ≤
            ENNReal.ofReal (D*n^8*Increment.Record.costScale (B-s)) ∧
          Increment.seed.real {t | 1/(2*n^2) <
            |plus ((x,w),t) - Increment.F f B (s+h) (x + √(h/B) • w)|} ≤ Real.exp (-(n^2))/2 ∧
          Increment.seed.real {t | 1/(2*n^2) <
            |minus (x,t) - Increment.F f B s x|} ≤ Real.exp (-(n^2))/2

end Reverse

/-- The joint law holds for every measurable pilot pair, including
inaccurate outputs. The second part supplies actual normalizer pilots. -/
def ReverseClaim : Prop :=
  (∀ (d m : ℕ) (n K : ℝ) (U Ω : Type) [MeasurableSpace U] [MeasurableSpace Ω]
    (p : Reverse.Slot d → ℝ × ℝ) (μ : Measure U) [IsProbabilityMeasure μ]
    (F : E d × U → Ω) (s : E d × Ω → ℝ)
    (Q : Measure (Unit ⊕ (E d × Ω))) [IsProbabilityMeasure Q],
    Measurable p → Measurable F → Measurable s → (∀ z, 0 ≤ s z) → 1 ≤ K →
    Reverse.LocalLaw μ F s K Q → Reverse.Mixed p μ F s K Q m n) ∧ Reverse.PilotPair

end GaussianTilts.Paper
end

open MeasureTheory ProbabilityTheory
open scoped ENNReal
noncomputable section
namespace GaussianTilts.Paper

/-- A measurable adaptive rule may start on an arbitrary probability
space. A single standard Borel seed suffices to reproduce every action
on every reply history. Almost sure termination, the output law and
the query cost are preserved for every measurable oracle. -/
def SeedClaim : Prop :=
  ∀ (Ω Q Y : Type) [MeasurableSpace Ω] [MeasurableSpace Q] [MeasurableSpace Y]
    [StandardBorelSpace Q] [StandardBorelSpace Y] [Nonempty Q] [Nonempty Y]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (P : Routine Q Ω Y),
    ∃ (A : Algorithm Q Y) (e : Ω → A.Ω), MeasurePreserving e μ A.μ ∧
      (∀ n t h, A.action n (e t,h) = P.action n (t,h)) ∧
      ∀ (f : Q → ℝ) (y : Ω → Y) (N : Ω → ℕ), Measurable f → Measurable y → Measurable N →
        (∀ᵐ t ∂μ, P.EndsAt f t (y t) (N t)) →
        ∃ (y' : A.Ω → Y) (N' : A.Ω → ℕ), Measurable y' ∧ Measurable N' ∧
          (∀ᵐ t ∂A.μ, A.EndsAt f t (y' t) (N' t)) ∧
          (∀ᵐ t ∂μ, y' (e t) = y t ∧ N' (e t) = N t) ∧
          A.μ.map y' = μ.map y ∧ ∀ r : ℝ, work A.μ N' r = work μ N r

/-- Finite histories determine the output and the cost. Zero variation
is exact equality to the Gaussian with normalized exponential density. -/
def ModelClaim : Prop :=
  (∀ (Q Y : Type) [MeasurableSpace Q] [MeasurableSpace Y] (A : Algorithm Q Y)
      (f : Q → ℝ) (t : A.Ω) (y z : Y) (n m : ℕ),
      A.EndsAt f t y n → A.EndsAt f t z m → n = m ∧ y = z) ∧
  (∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) (N : Ω → ℕ),
      work μ N 1 = ∫⁻ t, (N t : ℝ≥0∞) ∂μ) ∧
  ∀ (d : ℕ) (B ξ : ℝ) (f : E d → ℝ), Observed B ξ f →
    Integrable (fun x => Real.exp (f x)) (stdGaussian (E d)) ∧
    0 < Z f ∧ IsProbabilityMeasure (tilt f) ∧
    ∀ ν : Measure (E d), IsProbabilityMeasure ν →
      (TV f 0 ν ↔ Exact f ν) ∧ (Exact f ν ↔ ν = tilt f)

end GaussianTilts.Paper
end

/-! Dyadic oracle interface. Query coordinates and responses are signed
integers in units of 2⁻ⁿ. The bound is on fractional precision and the
number of calls. Integer ranges and internal computation are unbounded. -/

open MeasureTheory
open scoped ENNReal
noncomputable section
namespace GaussianTilts.Paper

structure IntegerTree (d : ℕ) (Y : Type) [MeasurableSpace Y] where
  Ω : Type
  [measurable : MeasurableSpace Ω]
  [standard : StandardBorelSpace Ω]
  μ : Measure Ω
  [probability : IsProbabilityMeasure μ]
  action : (m : ℕ) → Ω × (Fin m → ℤ) → (Fin d → ℤ) ⊕ Y
  valid : ∀ m, Measurable (action m)

attribute [instance] IntegerTree.measurable IntegerTree.standard IntegerTree.probability

variable {d : ℕ} {Y : Type} [MeasurableSpace Y]

def IntegerTree.EndsAt (A : IntegerTree d Y) (v : (Fin d → ℤ) → ℤ)
    (t : A.Ω) (y : Y) (m : ℕ) : Prop :=
  ∃ k : Fin m → Fin d → ℤ,
    (∀ i : Fin m, A.action i.val
      (t,fun j => v (k ⟨j.val,j.isLt.trans i.isLt⟩)) = .inl (k i)) ∧
    A.action m (t,v ∘ k) = .inr y

def gridValue (n : ℕ) (f : E d → ℝ) (k : Fin d → ℤ) :=
  f (WithLp.toLp 2 (fun i => (1/(2:ℝ)^n) * (k i : ℝ)))

def Admissible (n : ℕ) (f : E d → ℝ) (v : (Fin d → ℤ) → ℤ) : Prop :=
  ∀ k, |(v k : ℝ)/(2:ℝ)^n - gridValue n f k| ≤ 1/(2:ℝ)^n

/-- Flooring provides a valid table. One tree works for every potential
and every admissible fixed table at the chosen precision. -/
def IntegerGridClaim : Prop :=
  (∀ (d n : ℕ) (f : E d → ℝ), Admissible n f (fun k => ⌊(2:ℝ)^n * gridValue n f k⌋)) ∧
  ∀ r : ℝ, 1 ≤ r → ∃ K D : ℝ, 0 < K ∧ 0 < D ∧
  ∀ (d : ℕ) (L ε : ℝ), 0 < d → 0 ≤ L → 0 < ε → ε ≤ 1 →
    ∃ n : ℕ, (n:ℝ) ≤ K * (1+Real.log d+Real.log (1+L)+Real.log (1/ε)) ∧
    ∀ (Y : Type) [MeasurableSpace Y] (ρ : E d → Y), Measurable ρ →
    ∃ A : IntegerTree d Y, ∀ f, Lip L f → ∀ v, Admissible n f v →
    ∃ (y : A.Ω → Y) (N : A.Ω → ℕ), Measurable y ∧ Measurable N ∧
      (∀ᵐ t ∂A.μ, A.EndsAt v t (y t) (N t)) ∧
      (∀ s, MeasurableSet s → |(A.μ.map y).real s - ((tilt f).map ρ).real s| ≤ ε) ∧
      work A.μ N r ≤ ENNReal.ofReal (D * (1+L) * Real.exp (L^2/8))

end GaussianTilts.Paper
end

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal
noncomputable section
namespace GaussianTilts.Paper

/-- Exponential reweighting relative to the generator's own output law. -/
def rewardTilt {Y : Type} [MeasurableSpace Y] (ν : Measure Y) (R : Y → ℝ) :=
  ν.withDensity (fun y => ENNReal.ofReal (Real.exp (R y) / ∫ t, Real.exp (R t) ∂ν))

/-- A measurable generator may be singular. Every query and every report
is a generated point. The same algorithm works for all admissible rewards,
including every reward whose composite with G is L-Lipschitz. -/
def PushforwardClaim : Prop :=
  ∀ r : ℝ, 1 ≤ r → ∃ c D : ℝ, 0 < c ∧ 0 < D ∧
    ∀ (d : ℕ) (L : ℝ), 0 ≤ L →
    ∀ (Y : Type) [MeasurableSpace Y] (G : E d → Y), Measurable G →
    let ν := (stdGaussian (E d)).map G
    ∃ A : Algorithm Y Y,
      (∀ n t, ∃ z, A.action n t = .inl (G z) ∨ A.action n t = .inr (G z)) ∧
      ∀ R : Y → ℝ, Measurable R →
        Observed (L^2) (c / ((1+(d:ℝ))^3 * (1+L^2)^6)) (R ∘ G) →
        Integrable (fun y => Real.exp (R y)) ν ∧
        0 < (∫ y, Real.exp (R y) ∂ν) ∧
        A.Solves R r (ENNReal.ofReal (D * (1+L) * Real.exp (L^2/8)))
          (fun law => law = rewardTilt ν R)

end GaussianTilts.Paper
end
