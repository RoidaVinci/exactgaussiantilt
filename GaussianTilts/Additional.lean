module

public import GaussianTilts.Statements
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.ZMod.Basic
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.Probability.Kernel.Representation
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Tactic

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal
noncomputable section
namespace GaussianTilts.Paper

/-- The two constants occur under separate quantifiers. The lower
constant depends on the tolerance, the upper one on the moment order. -/
def OrderClaim : Prop :=
  (∀ ε : ℝ, 0 ≤ ε → ε < 1 → ∃ c > 0, ∀ᶠ L : ℝ in atTop,
    ENNReal.ofReal (c * (1+L) * Real.exp (L^2/8)) ≤ sampling ε 1 L) ∧
  (∀ r : ℝ, 1 ≤ r → ∃ C > 0, ∀ L : ℝ, 0 ≤ L →
    sampling 0 r L ≤ ENNReal.ofReal (C * (1+L) * Real.exp (L^2/8))) ∧
  (∀ ε r L : ℝ, 0 ≤ ε → 1 ≤ r → 0 ≤ L →
    sampling ε 1 L ≤ sampling ε r L ∧ sampling ε r L ≤ sampling 0 r L) ∧
  ∀ ε r : ℝ, 0 ≤ ε → ε < 1 → 1 ≤ r →
    (∀ᶠ L : ℝ in atTop, 0 < sampling ε r L ∧ sampling ε r L < ⊤) ∧
    Tendsto (fun L : ℝ => Real.log (sampling ε r L).toReal / L^2) atTop (𝓝 (1/8))

/-- One coupling handles all nonnegative offsets. Finite gradient
energy suffices, without a uniform bound on the function or gradient. -/
def MixtureClaim : Prop :=
  (∃ C : ℝ, 0 < C ∧ ∀ (d : ℕ) (L : ℝ) (f : E d → ℝ), 1 ≤ L → Lip L f →
    0 < Z f ∧ IsProbabilityMeasure (tilt f) ∧
    ∃ T : E d → E d, Measurable T ∧ (stdGaussian (E d)).map T = tilt f ∧
      ∀ b : ℝ, 0 ≤ b → ∀ g : E d → ℝ, ContDiff ℝ 1 g →
        Integrable (fun x => ‖fderiv ℝ g x‖^2) (rawMixture f b) →
        Integrable (fun x => (g (T x) - g x)^2) (stdGaussian (E d)) ∧
        (∫ x, (g (T x) - g x)^2 ∂stdGaussian (E d)) ≤
          C * (Real.exp (L^2/8) / L) * (Real.exp (-b/4) + Real.exp (-L^2/128)) *
          ∫ x, ‖fderiv ℝ g x‖^2 ∂rawMixture f b) ∧
  (∃ C : ℝ, 0 < C ∧ ∀ (d : ℕ) (L : ℝ) (f : E d → ℝ), 1 ≤ L → Lip L f →
    IsProbabilityMeasure (mixture f 0) ∧
    Poincare (mixture f 0) (C * (Real.exp (L^2/8) / L)) ∧
    poincareConstant (mixture f 0) ≤ ENNReal.ofReal (C * (Real.exp (L^2/8) / L)))

end GaussianTilts.Paper
end

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal
noncomputable section
namespace GaussianTilts.Paper
namespace Fresh

abbrev Cell (d : ℕ) := Fin d → ℤ
abbrev Table (d : ℕ) := Cell d → ℝ

variable {d : ℕ}

def effective (K : Kernel (E d) ℝ) (x : E d) :=
  Real.log (∫ y, Real.exp y ∂K x)

def Support (K : Kernel (E d) ℝ) (f : E d → ℝ) (ξ : ℝ) : Prop :=
  ∀ x, ∀ᵐ y ∂K x, |y - f x| ≤ ξ

/-- Every cell has an independent potential reply. Only a first visit
uses a call. A repetition can read the cached value. The charge below
counts even these reads. -/
abbrev tables (site : Cell d → E d) (K : Kernel (E d) ℝ) [IsMarkovKernel K] :=
  Measure.infinitePi (fun i => K (site i))

/-- A previously unobserved cell has its original law conditional on
any event insensitive to that cell. -/
def Unread (site : Cell d → E d) (K : Kernel (E d) ℝ) [IsMarkovKernel K] : Prop :=
  ∀ (i : Cell d) (H : Set (Table d)) (s : Set ℝ), MeasurableSet H → MeasurableSet s →
    (∀ v z, Function.update v i z ∈ H ↔ v ∈ H) →
    tables site K (H ∩ {v | v i ∈ s}) = tables site K H * K (site i) s

structure Proposal (d : ℕ) where
  site : Cell d → E d
  index : E d → Cell d
  index_m : Measurable index
  tree : Algorithm (E d) (E d)
  X : Table d × tree.Ω → E d
  N : Table d × tree.Ω → ℕ
  X_m : Measurable X
  N_m : Measurable N

namespace Proposal

variable (P : Proposal d)

abbrev Tape := (Table d × P.tree.Ω) × unitInterval × unitInterval

abbrev law (K : Kernel (E d) ℝ) [IsMarkovKernel K] : Measure P.Tape :=
  ((tables P.site K).prod P.tree.μ).prod
    ((volume : Measure unitInterval).prod (volume : Measure unitInterval))

/-- The only table access within the proposal is via the finite reply
history. A request x reads the entry for the site indexed by x. -/
def Executes (K : Kernel (E d) ℝ) [IsMarkovKernel K] : Prop :=
  ∀ᵐ t ∂(tables P.site K).prod P.tree.μ,
    P.tree.EndsAt (t.1 ∘ P.index) t.2 (P.X t) (P.N t)

def output (t : P.Tape) := P.X t.1

/-- Charge a table read at the output and a fresh reply there. -/
def paid (t : P.Tape) := P.N t.1 + 2

/-- The second uniform tests the likelihood ratio. The first uniform is
private to the oracle and supplies a fresh reply at the proposed point. -/
def accept (Y : E d → unitInterval → ℝ) : Set P.Tape :=
  {t | (t.2.2 : ℝ) ≤ Real.exp (Y (P.output t) t.2.1 - t.1.1 (P.index (P.output t)) - 2)}

def Repeats (K : Kernel (E d) ℝ) [IsMarkovKernel K]
    (Y : E d → unitInterval → ℝ) (r : ℝ) (b : ℝ≥0∞) : Prop :=
  let μ := Measure.infinitePi (fun _ : ℕ => P.law K)
  ∃ j : (ℕ → P.Tape) → ℕ, Measurable j ∧
    (∀ᵐ t ∂μ, (∀ i < j t, t i ∉ P.accept Y) ∧ t (j t) ∈ P.accept Y) ∧
    Measurable (fun t : ℕ → P.Tape => P.output (t (j t))) ∧
    Measurable (fun t : ℕ → P.Tape => ∑ i ∈ Finset.range (j t + 1), P.paid (t i)) ∧
    μ.map (fun t : ℕ → P.Tape => P.output (t (j t))) = tilt (effective K) ∧
    work μ (fun t : ℕ → P.Tape => ∑ i ∈ Finset.range (j t + 1), P.paid (t i)) r ≤ b

end Proposal
end Fresh

open Fresh

/-- Exact sampling for any measurable bounded-error reply kernel. The
algorithm is fixed before the kernel or the Lipschitz function is chosen.
The simulation works for every measurable realization of the kernel. -/
def FreshClaim : Prop :=
  ∀ r : ℝ, 1 ≤ r → ∃ c D : ℝ, 0 < c ∧ 0 < D ∧ ∀ (d : ℕ) (B ξ : ℝ),
    0 ≤ B → 0 ≤ ξ → ξ ≤ c / ((1+(d:ℝ))^3 * (1+B)^6) →
    ∃ P : Fresh.Proposal d, ∀ (K : Kernel (E d) ℝ) [IsMarkovKernel K] (f : E d → ℝ),
    Lip (√B) f → Support K f ξ →
    Unread P.site K ∧ P.Executes K ∧ Observed B ξ (effective K) ∧
    0 < Z (effective K) ∧ IsProbabilityMeasure (tilt (effective K)) ∧
    (∃ Y : E d → unitInterval → ℝ, Measurable (Function.uncurry Y) ∧
      ∀ x, volume.map (Y x) = K x) ∧
    (∀ Y : E d → unitInterval → ℝ, Measurable (Function.uncurry Y) →
      (∀ x, volume.map (Y x) = K x) →
      P.Repeats K Y r (ENNReal.ofReal (D * (1+√B) * Real.exp (B/8)))) ∧
    ((∃ ν : Measure ℝ, ∀ x, (K x).map (fun y => y - f x) = ν) →
      tilt (effective K) = tilt f)

end GaussianTilts.Paper
end

/-! Fair signs with exactly half of each kind, used in the explicit unit-scale sampler.
The expectation symbol on a finite type means the uniform average. -/

open Finset
open scoped BigOperators
noncomputable section
namespace GaussianTilts.Paper.Balanced

/-- A sign pattern is specified by the set of its n positive indices out of m = 2n. -/
abbrev Word (n : ℕ) := {s : Finset (Fin (2*n)) // s.card = n}

variable {n : ℕ}

def bit (ε : Word n) (i : Fin (2*n)) : ℝ := if i ∈ ε.val then 1 else -1

def corr (ε δ : Word n) : ℝ :=
  (∑ i, bit ε i * bit δ i) / (2*(n:ℝ))

/-- The correction for conditioning the signs on balance. -/
def correction (n : ℕ) (q : ℝ) : ℝ :=
  ∑ j ∈ range (n+1),
    (n.choose j : ℝ)^2 / ((2*n).choose (2*j) : ℝ) * q^(2*j)

def BalancedPolynomial : Prop :=
  ∀ (n : ℕ) (ε : Word n) (q : ℝ),
    (𝔼 δ : Word n, ∏ i, (1 + q * bit ε i * bit δ i)) = correction n q

/-- Sign correlation bound for every positive even number of columns. -/
def BalancedMGF : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (ε : Word n) (s : ℝ),
    (𝔼 δ : Word n, Real.exp (s * corr ε δ)) ≤
      Real.exp ((2*(n:ℝ)+2)*s^2 / (2*(2*(n:ℝ))^2))

end GaussianTilts.Paper.Balanced
end

/-! Conditional column experiment for the explicit sampler.
The angle, pool, anchor, jitter and balanced pattern are fixed. The same
one-Lipschitz column response A incorporates the shift and scale of each
probe. A standard Gaussian in the product Hilbert space supplies the fresh
independent columns. -/

open MeasureTheory ProbabilityTheory Real
open scoped BigOperators
noncomputable section
namespace GaussianTilts.Paper.Balanced

abbrev Columns (d n : ℕ) := PiLp 2 (fun _ : Fin (2*n) => E d)

variable {d n : ℕ}

/-- Unit balanced direction. -/
def weight (ε : Word n) (i : Fin (2*n)) := bit ε i / √(↑(2*n:ℕ) : ℝ)

def velocity (ε : Word n) (G : Columns d n) := ∑ i, weight ε i • G i

/-- Replace the balanced linear statistic by the prescribed velocity. -/
def projected (ε : Word n) (w : E d) (G : Columns d n) : Columns d n :=
  WithLp.toLp 2 (fun i => G i - weight ε i • velocity ε G + weight ε i • w)

def observations (A : E d → ℝ) (ε : Word n) (w : E d) (G : Columns d n) : E (2*n) :=
  WithLp.toLp 2 (fun i => A (projected ε w G i))

def statistic (δ : Word n) (a : E (2*n)) := ∑ i, weight δ i * a i

def normalizer (n : ℕ) (l : ℝ) (a : E (2*n)) :=
  𝔼 δ : Word n, exp (l * statistic δ a)

def likelihood (ε : Word n) (l : ℝ) (a : E (2*n)) :=
  exp (l * statistic ε a) / normalizer n l a

/-- The two marginal means. The standard Gaussian may be reflected
without changing its distribution. -/
def slotMean (n : ℕ) (A : E d → ℝ) (w : E d) (b : ℝ) :=
  ∫ z, A ((b / √(↑(2*n:ℕ) : ℝ)) • (w + √((↑(2*n:ℕ) : ℝ)-1) • z)) ∂stdGaussian (E d)

/-- The smoothed slope determined by the conditional column means. -/
def slope (n : ℕ) (A : E d → ℝ) (w : E d) :=
  √(↑(2*n:ℕ) : ℝ) * (slotMean n A w 1 - slotMean n A w (-1)) / 2

def effectiveSize (n : ℕ) := (2*(n:ℝ))^2 / (2*(n:ℝ)+2)

def lower (n : ℕ) (l v : ℝ) :=
  l*v - l^2/2 - l^2*v^2 / (2*(effectiveSize n + l^2))

/-- Lemma 19. The bound holds for every positive even number of columns. -/
def SignLikelihood : Prop :=
  ∀ (d n : ℕ), 0 < n → ∀ (A : E d → ℝ), LipschitzWith 1 A →
    ∀ (ε : Word n) (w : E d) (l : ℝ), 0 ≤ l →
    let X := fun G => log (likelihood ε l (observations A ε w G))
    Integrable X (stdGaussian (Columns d n)) ∧
      lower n l (slope n A w) ≤ ∫ G, X G ∂stdGaussian (Columns d n)

/-- Ideal likelihood experiment using independent scalar Gaussian entries. -/
def shifted (ε : Word n) (v : ℝ) (G : E (2*n)) : E (2*n) :=
  WithLp.toLp 2 (fun i => G i + weight ε i * v)

def ideal (ε : Word n) (l v : ℝ) :=
  l*v - ∫ G, log (normalizer n l (shifted ε v G)) ∂stdGaussian (E (2*n))

def scalar (n : ℕ) (l v g : ℝ) :=
  l * (g + v / √(↑(2*n:ℕ) : ℝ)) / √(↑(2*n:ℕ) : ℝ)

def sharper (n : ℕ) (l v : ℝ) :=
  let q := ∫ g, tanh (scalar n l v g) ∂gaussianReal 0 1
  l*v - 2*(n:ℝ) * (∫ g, log (cosh (scalar n l v g)) ∂gaussianReal 0 1) -
    log (correction n q)

/-- Lemma 23, including the concavity needed between adjacent grid points. -/
def SharperSign : Prop :=
  ∀ (d n : ℕ), 0 < n → ∀ (A : E d → ℝ), LipschitzWith 1 A →
    ∀ (ε : Word n) (w : E d) (l : ℝ), 0 ≤ l →
      ConcaveOn ℝ Set.univ (ideal ε l) ∧ (∀ v, sharper n l v ≤ ideal ε l v) ∧
      ideal ε l (slope n A w) ≤
        ∫ G, log (likelihood ε l (observations A ε w G)) ∂stdGaussian (Columns d n)

end GaussianTilts.Paper.Balanced
end

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Paper

/-! An online factory for an unknown p-coin. A block has n independent
input coins. Stop at the first block for which the number of ones is
at most the number of blocks. A zero count forces a zero output.
Otherwise a single extra uniform draw decides the output. -/

namespace BlockCoin

abbrev Tape := ℕ → Bool

def ones (x : Tape) (m : ℕ) := ∑ i ∈ Finset.range m, (x i).toNat

/-- Block indexing starts at zero, so b denotes b+1 completed blocks. -/
def stop (n b : ℕ) : Set Tape :=
  {x | ones x (n*(b+1)) ≤ b+1 ∧ ∀ i < b, i+1 < ones x (n*(i+1))}

def win (n : ℕ) (a : ℕ → unitInterval) (b : ℕ) : Set (Tape × unitInterval) :=
  (stop n b ∩ {x | 0 < ones x (n*(b+1))}) ×ˢ Iic (a b)

end BlockCoin

open BlockCoin in
/-- The rule is independent of the input probability. The two sums give
almost sure termination and the exact probability of output one. -/
def CoinClaim : Prop :=
  ∀ A : ℝ, 1 ≤ A →
  let n := ⌈10^5 * A⌉₊
  ∃ a : ℕ → unitInterval,
    (∀ b, MeasurableSet (stop n b) ∧ MeasurableSet (win n a b)) ∧
    Pairwise (fun i j => Disjoint (stop n i) (stop n j)) ∧
    (∀ x : Tape, ∀ k : ℕ, 64 ≤ k → (∀ b < k, x ∉ stop n b) → k ≤ 2 * ones x (n*k)) ∧
    ∀ (μ : Measure Bool) [IsProbabilityMeasure μ], μ.real {true} ≤ 1/(100*(n:ℝ)) →
      let p := μ.real {true}
      let P := Measure.infinitePi (fun _ : ℕ => μ)
      HasSum (fun b => P.real (stop n b)) 1 ∧
      HasSum (fun b => (P.prod volume).real (win n a b)) (A*p/(1-2*p))

end GaussianTilts.Paper
end

/-! Lower bounds for Gaussian orthants, adaptive sampling and external precision. -/

open MeasureTheory ProbabilityTheory Real Filter Set
open scoped ENNReal
noncomputable section
namespace GaussianTilts.Paper

/-- A uniform asymptotic comparison, also for singular joint laws. -/
def OrthantClaim : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ u : ℝ in atTop, ∀ n : ℕ, 0 < n →
    ∀ μ : Measure (E n), IsGaussian μ → (∫ x, x ∂μ) = 0 →
    (∀ i : Fin n, Var[fun x => x i; μ] = 1) →
    Real.exp (-(n:ℝ) * (1 - Φ u)) - δ ≤ μ.real {x | ∀ i, x i ≤ u}

/-- The supremum is in nonnegative extended reals. -/
def leading (ε : ℝ) : ℝ≥0∞ :=
  ⨆ x : ℝ, ⨆ _ : 0 < x,
    ENNReal.ofReal (√(π/2) * Real.log (1 / (ε + 1/(1+x))) / √x)

def LeadingClaim : Prop :=
  (∀ ε : ℝ, 0 ≤ ε → ε < 1 → leading ε ≤
    liminf (fun L => sampling ε 1 L / ENNReal.ofReal (L * Real.exp (L^2/8))) atTop) ∧
  ENNReal.ofReal (1.0085 : ℝ) <
    ENNReal.ofReal (√(π/2) * Real.log (1+(4:ℝ)) / √(4:ℝ)) ∧
  ENNReal.ofReal (√(π/2) * Real.log (1+(4:ℝ)) / √(4:ℝ)) ≤ leading 0

/-- Scalar rounding to the nearest multiple of 2⁻ᵇ, with arbitrary measurable tie breaking. -/
def Nearest (b : ℕ) (R : ℝ → ℝ) : Prop :=
  Measurable R ∧ (∀ z, ∃ k : ℤ, R z = (k:ℝ) / (2:ℝ)^b) ∧
    ∀ z, |R z - z| ≤ 1 / (2 * (2:ℝ)^b)

variable {d : ℕ}

def roundCoordinates (R : Fin d → ℝ → ℝ) (x : E d) : E d :=
  WithLp.toLp 2 (fun i => R i (x i))

def roundedTV (R : Fin d → ℝ → ℝ) (ε : ℝ) (f : E d → ℝ) (ν : Measure (E d)) : Prop :=
  ∀ s, MeasurableSet s →
    |ν.real s - ((tilt f).map (roundCoordinates R)).real s| ≤ ε

/-- The algorithm is given the value at the origin and can query at arbitrary real points. -/
def roundedBest (R : Fin d → ℝ → ℝ) (ε L : ℝ) :=
  sInf {a : ℝ≥0∞ | ∃ A : Algorithm (E d) (E d),
    ∀ f, Lip L f → f 0 = 0 → A.Solves f 1 a (roundedTV R ε f)}

/-- Even the precision and tie rules may be chosen separately for each dimension. -/
def roundedSampling (ε L : ℝ) : ℝ≥0∞ :=
  ⨆ d : ℕ, ⨆ _ : 0 < d, ⨅ b : ℕ, ⨅ R : Fin d → ℝ → ℝ,
    ⨅ _ : ∀ i, Nearest b (R i), roundedBest R ε L

def RoundedCostClaim : Prop :=
  (∀ b : ℕ, ∃ R, Nearest b R) ∧
  ∀ ε : ℝ, 0 ≤ ε → ε < 1 → leading ε ≤
    liminf (fun L => roundedSampling ε L / ENNReal.ofReal (L * Real.exp (L^2/8))) atTop

variable {Q : Type} [MeasurableSpace Q]

/-- A fixed decoder specifies all possible query points. The reply table is chosen once.
Only almost sure termination and accuracy are required. The query budget is unrestricted. -/
def tableAccuracy (A : Algorithm Q (E d)) (decode : Q → E d)
    (R : Fin d → ℝ → ℝ) (L ε η : ℝ) : Prop :=
  ∀ f, Lip L f → f 0 = 0 → ∀ g : E d → ℝ, Measurable g →
    (∀ x, |g x - f x| ≤ η) →
    A.Solves (g ∘ decode) 1 ⊤ (roundedTV R ε f)

def ExternalPrecisionClaim : Prop :=
  ∀ (d b : ℕ) (L ε : ℝ), 0 < d → 1 ≤ L →
    ∀ R : Fin d → ℝ → ℝ, (∀ i, Nearest b (R i)) →
    ∀ (Q : Type) [MeasurableSpace Q] (A : Algorithm Q (E d)) (decode : Q → E d),
    (∀ M : ℕ, 1 ≤ M → (∀ i, ∃ S : Finset ℝ, S.card ≤ M ∧ ∀ q, decode q i ∈ S) →
      tableAccuracy A decode R L ε 0 → (1/160000) * min 1 (L * √d / M) ≤ ε) ∧
    (∀ t : ℕ, (∀ q i, ∃ k : ℤ, decode q i = (k:ℝ) / (2:ℝ)^t) →
      tableAccuracy A decode R L ε 0 → (1/160000) * min 1 (L * (1/(2:ℝ)^t) * √d) ≤ ε) ∧
    (∀ η : ℝ, 0 ≤ η → tableAccuracy A decode R L ε η →
      (1/160000) * min 1 η ≤ ε)

end GaussianTilts.Paper
end

/-! Deterministic inequalities for the dyadic allocation and the
early rejection rule. In a positive-level block m denotes half its
length. Each row lists the two endpoints of one pair. -/

open Finset Real
open scoped BigOperators
noncomputable section
namespace GaussianTilts.Paper.Balanced

abbrev Block (m : ℕ) := Fin m → Bool → ℝ

variable {m k : ℕ}

def reward (a T s : ℝ) := max (a + log (s/T)) 0

def rewards (a T : ℝ) (S : Block m) : Block m :=
  fun i b => reward a T (S i b)

def half (Y : Block m) (b : Bool) := 𝔼 i, Y i b

def mean (Y : Block m) := (half Y false + half Y true)/2

def difference (Y : Block m) (i : Fin m) := Y i false - Y i true

def spread (Y : Block m) := |half Y false - half Y true|

def cap (b u : ℝ) := min 1 (u/b)

def increment (b Δ A : ℝ) (Y : Block m) := max (cap (b+Δ) (mean Y) - A) 0

def previous (b : ℝ) (Y : Block m) :=
  (cap b (half Y false) + cap b (half Y true))/2

def turn (σ : Fin m → Bool) (Y : Block m) : Block m :=
  fun i t => Y i (xor (σ i) t)

def moment (p : ℕ) (Y : Block m) := 𝔼 σ, spread (turn σ Y)^p

/-- Relative to uniform independent swaps. Division by zero is
interpreted as zero, giving an immediate failed trial. -/
def orientation (p : ℕ) (Y : Block m) := spread Y^p / moment p Y

def filterConstant (a : ℝ) (p : ℕ) := exp (-a) * (exp 1 / p)^p

def initialPrice (a b : ℝ) := exp (a-1) / b

def price (a b Δ : ℝ) (m k : ℕ) :=
  let p := 2*k
  exp (a-p) * ((p:ℝ)-1)^(p-1) * (p-1).doubleFactorial /
    (2*b * (m:ℝ)^k * (2*Δ)^(p-1))

def retainedDensity (a : ℝ) (k : ℕ) (Y : Block m) :=
  filterConstant a (2*k)/2 * (𝔼 i, difference Y i ^ 2)^k

/-- The two inequalities use respectively the thinned and the original
proposal density. A is the mean of the two previous block values. The
only assumption needed on those values follows from the max recursion. -/
def PositiveEnvelope : Prop :=
  ∀ (m k : ℕ), 0 < m → 0 < k →
    ∀ (a T b Δ A : ℝ) (S : Block m), 0 < T → 0 < b → 0 < Δ → Δ ≤ b →
    (∀ i t, 0 < S i t) →
    let Y := rewards a T S
    previous b Y ≤ A →
    let I := increment b Δ A Y
    let ρ := orientation (2*k) Y
    let D := retainedDensity a k Y
    let W := price a b Δ m k
    I ≤ W*ρ*D ∧ D ≤ mean S/T ∧ I ≤ W*ρ*mean S/T ∧
    ((𝔼 σ, orientation (2*k) (turn σ Y)) = 1 ∨
      (∀ σ, orientation (2*k) (turn σ Y) = 0 ∧
        ∀ A', previous b (turn σ Y) ≤ A' → increment b Δ A' (turn σ Y) = 0))

def initialReward (a T : ℝ) (S : Fin m → ℝ) := 𝔼 i, reward a T (S i)

def InitialEnvelope : Prop :=
  ∀ (m : ℕ), 0 < m → ∀ (a T b : ℝ) (S : Fin m → ℝ), 0 < T → 0 < b →
    (∀ i, 0 < S i) →
    let U := initialReward a T S
    let D := filterConstant a 1 * U
    cap b U ≤ initialPrice a b * D ∧ D ≤ (𝔼 i, S i)/T ∧
      cap b U ≤ initialPrice a b * (𝔼 i, S i)/T

/-- The first filter sees only the marked score s. The offset y₀ is
zero on the initial block and the base reward on positive levels. -/
def markFilter (a T y₀ : ℝ) (p : ℕ) (s : ℝ) :=
  T/s * filterConstant a p * (reward a T s - y₀)^p

def pairFilter (y₀ : ℝ) (p : ℕ) (Y : Block m) (i : Fin m) :=
  |difference Y i|^p / ((Y i false - y₀)^p + (Y i true - y₀)^p)

/-- The list is sampled with replacement. Its repeated entries refer
to the same pair of stored records. -/
def listFilter (Y : Block m) (L : Fin k → Fin m) :=
  (∏ j, difference Y (L j)^2) / (𝔼 j, |difference Y (L j)|^(2*k))

def pairWeight (a T y₀ : ℝ) (k : ℕ) (S : Block m) (i : Fin m) :=
  ((S i false * markFilter a T y₀ (2*k) (S i false) +
    S i true * markFilter a T y₀ (2*k) (S i true))/2) *
      pairFilter y₀ (2*k) (rewards a T S) i

/-- Density after the three tests, before orientation. The marked pair
may occupy any fixed position in the list. -/
def retained (a T b K : ℝ) (S : Block m) (r : Fin k) :=
  let y₀ := reward a T K
  if b ≤ y₀ then 0 else
    𝔼 L : Fin k → Fin m, pairWeight a T y₀ k S (L r) * listFilter (rewards a T S) L

def ValidTest (q : ℝ) : Prop := 0 ≤ q ∧ q ≤ 1

/-- A deterministic density identity at every pre-generated block.
W may include a geometric overestimate of the pointwise price. -/
def FilterLaw : Prop :=
  ∀ (m k : ℕ), 0 < m → 0 < k → ∀ (a T b Δ K W : ℝ) (S : Block m),
    0 < T → 0 < b → 0 < Δ → Δ ≤ b → 0 < K → (∀ i t, K ≤ S i t) →
    price a b Δ m k ≤ W → ∀ r : Fin k,
    let Y := rewards a T S
    let y₀ := reward a T K
    let D := retainedDensity a k Y
    (∀ i t, ValidTest (markFilter a T y₀ (2*k) (S i t))) ∧
    (∀ i, ValidTest (pairFilter y₀ (2*k) Y i)) ∧
    (∀ L : Fin k → Fin m, ValidTest (listFilter Y L)) ∧
    (∀ σ, retained a T b K (turn σ S) r = if b ≤ y₀ then 0 else T*D) ∧
    ∀ A, previous b Y ≤ A →
      let I := increment b Δ A Y
      let ρ := orientation (2*k) Y
      let accept := I / (W*ρ*D)
      ValidTest accept ∧ W*retained a T b K S r*ρ*accept = T*I

def InitialFilterLaw : Prop :=
  ∀ (m : ℕ), 0 < m → ∀ (a T b W : ℝ) (S : Fin m → ℝ),
    0 < T → 0 < b → (∀ i, 0 < S i) → initialPrice a b ≤ W →
    let U := initialReward a T S
    let D := filterConstant a 1 * U
    let pre := 𝔼 i, S i * markFilter a T 0 1 (S i)
    let accept := cap b U / (W*D)
    (∀ i, ValidTest (markFilter a T 0 1 (S i))) ∧ pre = T*D ∧
    ValidTest accept ∧ W*pre*accept = T*cap b U

end GaussianTilts.Paper.Balanced
end

/-! Two sets of numerical parameters for Lemma 18. In both, the index
of a block starts at zero. The gap from level j to j+1 is gap j. -/

open Finset Real Filter Topology
open scoped BigOperators
noncomputable section
namespace GaussianTilts.Paper.Balanced

inductive Scheme
  | base
  | fast
  deriving DecidableEq

namespace Scheme

def shift : Scheme → ℝ
  | .base => 1.344
  | .fast => 1.432

def start : Scheme → ℝ
  | .base => 0.976
  | .fast => 1.14

def initial : Scheme → ℕ
  | .base => 48
  | .fast => 192

def entries : Scheme → List ℕ
  | .base => [45,35,29,25,23,22,21,27,23,19,16,13,9]
  | .fast => [28,23,20,19,18,17,17,17,22,19,16,14,8]

/-- First level from which the weights are extended geometrically. -/
def cutoff : Scheme → ℕ
  | .base => 17
  | .fast => 14

def order : Scheme → ℕ → ℕ
  | .base, j => if j ≤ 7 then 1 else if j ≤ 13 then 2 else if j ≤ 16 then 3 else 4
  | .fast, j => if j ≤ 8 then 1 else if j ≤ 10 then 2 else if j ≤ 13 then 3 else 4

def exponent (s : Scheme) (j : ℕ) := if j = 0 then 1 else 2*s.order j

def size (s : Scheme) (j : ℕ) := s.initial * 2^j

def ratio := (2:ℝ)^(-(1:ℝ)/5)

def gap (s : Scheme) (j : ℕ) :=
  ((s.entries[min j 12]?.getD 0 : ℕ) : ℝ) / 1000 * ratio^(j-12)

def threshold (s : Scheme) (j : ℕ) := s.start + ∑ i ∈ range j, s.gap i

/-- For the geometric continuation, only the threshold in the
denominator is frozen at the value preceding the cutoff. -/
def mass (s : Scheme) : ℕ → ℝ
  | 0 => initialPrice s.shift s.start
  | j+1 => price s.shift (s.threshold (min j (s.cutoff-1))) (s.gap j)
      (s.size j) (s.order (j+1))

def total (s : Scheme) := ∑' j, s.mass j

def volume (s : Scheme) := ∑' j, (s.size j:ℝ) * s.mass j

def additional (s : Scheme) (p : ℕ) :=
  ∑' j, if s.exponent j = p then ((s.size j:ℝ)-1)*s.mass j else 0

def Valid (s : Scheme) : Prop :=
  (∃ c < s.shift, Tendsto s.threshold atTop (𝓝 c)) ∧
  (∀ j, 0 < s.gap j ∧ s.gap j < s.threshold j ∧ s.threshold j < s.shift) ∧
  (∀ j, 0 < s.mass j) ∧ (∀ j, 0 < s.order j ∧ 0 < s.size j) ∧
  (∀ j, price s.shift (s.threshold j) (s.gap j) (s.size j) (s.order (j+1)) ≤ s.mass (j+1)) ∧
  (∀ j, s.cutoff ≤ j → s.mass (j+1) = (2:ℝ)^(-(13:ℝ)/5) * s.mass j) ∧
  Summable s.mass ∧ Summable (fun j => (s.size j:ℝ) * s.mass j) ∧
  Summable (fun j => (s.size j:ℝ)^2 * s.mass j)

end Scheme

open Scheme in
/-- Lemma 18 for the base sampler, with the changed schedule and
the five extra-record sums of Appendix N for the thinned sampler. -/
def DyadicEnvelope : Prop :=
  InitialEnvelope ∧ PositiveEnvelope ∧ (∀ s : Scheme, s.Valid) ∧
  base.total < 1.6 ∧ base.volume < 159 ∧ fast.total < 1.404 ∧
  fast.additional 1 < 258.08 ∧ fast.additional 2 < 95.91 ∧
  fast.additional 4 < 2.014 ∧ fast.additional 6 < 0.963 ∧ fast.additional 8 < 0.333

end GaussianTilts.Paper.Balanced
end

open MeasureTheory ProbabilityTheory
open scoped NNReal
noncomputable section
namespace GaussianTilts.Paper.Balanced

/-- Pinelis's vector-valued comparison under standard Gaussian measure.
This is the translated form of the centered inequality, restricted to
Lipschitz convex test functions. See I. F. Pinelis, "Fractional sums
and integrals of r-concave tails and applications to comparison
probability inequalities", Contemp. Math. 234 (1999), 149–168.
The vector-valued form is described by S. G. Bobkov after equation (6)
in https://www-users.cse.umn.edu/~bobko001/papers/2002_TVP_Eng2003.pdf .
The domain and codomain are arbitrary finite-dimensional real Hilbert spaces. -/
def Pinelis : Prop :=
  ∀ (X Y : Type) [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    [MeasurableSpace Y] [BorelSpace Y]
    (F : X → Y) (ψ : Y → ℝ) (K : ℝ≥0), LipschitzWith 1 F →
    ConvexOn ℝ Set.univ ψ → LipschitzWith K ψ →
    (∫ x, ψ (F x) ∂stdGaussian X) ≤
      ∫ z, ψ ((∫ x, F x ∂stdGaussian X) + z) ∂stdGaussian Y

end GaussianTilts.Paper.Balanced
end

open MeasureTheory Finset
open scoped ENNReal BigOperators
noncomputable section
namespace GaussianTilts.Paper.Balanced

/-- Equality on every orbit of unordered pairs. The test can inspect
the orientation and hence any part of a fixed labelled full record.
The two proposals use the same distribution of the orientation given
the unordered pairs, and different final acceptance probabilities. -/
def SameAcceptedLaw : Prop :=
  ∀ (m k : ℕ), 0 < m → 0 < k → ∀ (a T b Δ K W : ℝ) (S : Block m),
    0 < T → 0 < b → 0 < Δ → Δ ≤ b → 0 < K → (∀ i t, K ≤ S i t) →
    price a b Δ m k ≤ W → ∀ (r : Fin k) (A : (Fin m → Bool) → ℝ),
    let Y := fun σ => rewards a T (turn σ S)
    (∀ σ, previous b (Y σ) ≤ A σ) →
    let I := fun σ => increment b Δ (A σ) (Y σ)
    let ρ := fun σ => orientation (2*k) (Y σ)
    let D := retainedDensity a k (rewards a T S)
    let old := fun σ => T*I σ / (W*ρ σ*mean S)
    let new := fun σ => I σ / (W*ρ σ*D)
    (∀ σ, ValidTest (old σ) ∧ ValidTest (new σ)) ∧
    ∀ test : (Fin m → Bool) → ℝ,
      W * mean S * (𝔼 σ, ρ σ * old σ * test σ) = T * (𝔼 σ, I σ * test σ) ∧
      W * retained a T b K S r * (𝔼 σ, ρ σ * new σ * test σ) = T * (𝔼 σ, I σ * test σ)

/-- The same cost bound applies when a random subset of the slots is
generated and each distinct slot is charged only once. Extra includes
the direct trial and the call costs incurred before block generation.
All attempts, including the failed ones, may have random block sizes. -/
def SavedWork : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω)
    (attempts : Ω → ℕ) (length extra : Ω → ℕ → ℕ)
    (cost : (ω : Ω) → (j : ℕ) → Fin (length ω j) → ℕ)
    (used : (ω : Ω) → (j : ℕ) → Finset (Fin (length ω j))),
    (∫⁻ ω, (↑(∑ j ∈ range (attempts ω),
      (extra ω j + ∑ i ∈ used ω j, cost ω j i)) : ℝ≥0∞)^2 ∂μ) ≤
    (∫⁻ ω, (↑(∑ j ∈ range (attempts ω),
      (extra ω j + ∑ i, cost ω j i)) : ℝ≥0∞)^2 ∂μ)

/-- Lemma 22. All filter probabilities, accepted densities and the
comparison of second-moment charges are simultaneous. -/
def EarlyRejection : Prop := InitialFilterLaw ∧ FilterLaw ∧ SameAcceptedLaw ∧ SavedWork

end GaussianTilts.Paper.Balanced
end

open MeasureTheory
open scoped ENNReal
noncomputable section
namespace GaussianTilts.Paper

variable {Q Y : Type} [MeasurableSpace Q] [MeasurableSpace Y]

/-- At the cap every action is a report, for every tape and every
history. Unused actions after an earlier report may be filled arbitrarily. -/
def Algorithm.Capped (A : Algorithm Q Y) (n : ℕ) : Prop :=
  ∀ t h, ∃ y, A.action n (t,h) = .inr y

/-- A deterministic cap valid in every positive dimension. -/
def FitsCap (n : ℕ) (ε L : ℝ) : Prop :=
  ∀ d : ℕ, 0 < d → ∃ A : Algorithm (E d) (E d), A.Capped n ∧
    ∀ f, Lip L f → A.Solves f 1 ⊤ (TV f ε)

/-- Every input incurs a cost of at most n even for an exceptional tape.
The output law and r-th query moment are measured at the same stopping time. -/
def BoundedRun (A : Algorithm Q Y) (f : Q → ℝ) (r : ℝ) (n : ℕ)
    (b : ℝ≥0∞) (good : Measure Y → Prop) : Prop :=
  A.Capped n ∧ A.Solves f r b good

end GaussianTilts.Paper
end

open MeasureTheory ProbabilityTheory Real Filter Set Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Paper



/-- Deterministic query caps in the regime where the Lipschitz bound and
the accuracy requirement can increase simultaneously. -/
def JointLowerClaim : Prop :=
  ∀ (n k : ℕ) (L ε : ℝ), 4 ≤ L → 1 ≤ k → (k:ℝ) ≤ Real.exp (L^2/2) →
    ε ≤ Real.exp (-(15 * Real.log 2) * k) → FitsCap n ε L →
      (1/(2:ℝ)^16) * ((1+L) * Real.exp (L^2/8)) * √k *
        Real.exp ((Real.log k)^2 / (2*L^2)) ≤ n

end GaussianTilts.Paper
end

/-! Classical facts about finite-dimensional Gaussian measures used as
explicit premises of the comparison theorem. None mentions scores,
patterns, tilts of the signs, stopping rules or query algorithms. -/

open MeasureTheory ProbabilityTheory Real
open scoped NNReal ENNReal
noncomputable section
namespace GaussianTilts.Paper.Balanced

/-- Ehrhard's increasing Gaussian rearrangement, with the concavity statement
obtained from the convex version by reflecting the function and the real line.
See A. Ehrhard (1983, 1984) and Lemma 2.2 in
https://arxiv.org/pdf/1706.09446#page=4 . -/
def Ehrhard : Prop :=
  ∀ (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    (F : X → ℝ) (K : ℝ≥0), LipschitzWith K F →
      ∃ q : ℝ → ℝ, Monotone q ∧ LipschitzWith K q ∧
        (gaussianReal 0 1).map q = (stdGaussian X).map F ∧
        (ConcaveOn ℝ Set.univ F → ConcaveOn ℝ Set.univ q)

/-- L. A. Caffarelli's contraction theorem on the line, with the
target specified by its concave log-density relative to the Gaussian.
See "Monotonicity properties of optimal transportation and the FKG
and related inequalities", Comm. Math. Phys. 214 (2000), 547–563. -/
def Caffarelli : Prop :=
  ∀ r : ℝ → ℝ, ConcaveOn ℝ Set.univ r → Continuous r →
    Integrable (fun t => exp (r t)) (gaussianReal 0 1) →
    (∫ t, exp (r t) ∂gaussianReal 0 1) = 1 →
    ∃ T : ℝ → ℝ, Monotone T ∧ LipschitzWith 1 T ∧
      (gaussianReal 0 1).map T =
        (gaussianReal 0 1).withDensity (fun t => ENNReal.ofReal (exp (r t)))

/-- L. Gross, "Logarithmic Sobolev inequalities", Amer. J. Math. 97
(1975), 1061–1083. The density form follows by taking the square root
of the density in the usual Gaussian inequality. -/
def Gross : Prop :=
  ∀ (d : ℕ) (f : E d → ℝ) (K : ℝ≥0), (∀ x, 0 < f x) →
    Differentiable ℝ f → LipschitzWith K f →
    (∫ x, f x ∂stdGaussian (E d)) = 1 →
    Integrable (fun x => f x * log (f x)) (stdGaussian (E d)) →
    Integrable (fun x => f x * ‖fderiv ℝ (fun z => log (f z)) x‖^2) (stdGaussian (E d)) →
    2 * (∫ x, f x * log (f x) ∂stdGaussian (E d)) ≤
      ∫ x, f x * ‖fderiv ℝ (fun z => log (f z)) x‖^2 ∂stdGaussian (E d)

end GaussianTilts.Paper.Balanced
end

/-! Balanced sign comparison. The reference averages below are over
an independent standard Gaussian U, a uniform balanced pattern, and
independent standard Gaussian columns V. -/

open MeasureTheory ProbabilityTheory Real
open scoped NNReal BigOperators
noncomputable section
namespace GaussianTilts.Paper.Balanced

/-- Mean positive part of z minus a standard normal. -/
def excess (z : ℝ) := ∫ u, max (z-u) 0 ∂gaussianReal 0 1

def survival (z : ℝ) := (gaussianReal 0 1).real (Set.Ioi z)

/-- Gaussian survival at the inverse of the increasing excess function.
The infimum form also gives one at nonpositive arguments. -/
def psi (t : ℝ) :=
  sInf (insert 1 (survival '' {z | excess z ≤ t}))

def drift (n : ℕ) (l : ℝ) :=
  l * √(2 / (1 + √(1 + 4*l^2 / (2*(n:ℝ)-1))))

variable {d e n : ℕ}

def responses (A : E e × E d → ℝ) (u : E e) (V : Columns d n) : E (2*n) :=
  WithLp.toLp 2 (fun i => A (u,V i))

abbrev Event (d e n : ℕ) := Word n → E e × Columns d n → ℝ

def reference (F : Event d e n) :=
  ∫ u, (𝔼 ε, ∫ V, F ε (u,V) ∂stdGaussian (Columns d n)) ∂stdGaussian (E e)

def biased (A : E e × E d → ℝ) (l : ℝ) (F : Event d e n) :=
  ∫ u, (𝔼 ε, ∫ V,
    likelihood ε l (responses A u V) * F ε (u,V) ∂stdGaussian (Columns d n))
    ∂stdGaussian (E e)

def exceed (n : ℕ) (G : E e × E d → ℝ) (h : ℝ) : Event d e n :=
  fun ε z => if h < G (z.1, velocity ε z.2) then 1 else 0

def jointLip (D : ℝ≥0) (G : E e × E d → ℝ) : Prop :=
  ∀ u w v y, |G (u,w) - G (v,y)| ≤ D * √(dist u v ^ 2 + dist w y ^ 2)

/-- Theorem 21. The gate inequality allows any test in [0,1]. An
event involving an additional independent tape is represented by
integrating its indicator over that tape for fixed U, V and signs. -/
def Comparison : Prop :=
  ∀ (d e n : ℕ), 0 < n → ∀ (A : E e × E d → ℝ),
    Measurable A → (∀ u, LipschitzWith 1 (fun w => A (u,w))) →
    ∀ l : ℝ, 0 ≤ l →
    (∀ (G : E e × E d → ℝ) (D a₀ : ℝ≥0), 0 < D → jointLip D G →
      (∀ u, LipschitzWith a₀ (fun w => G (u,w))) → ∀ h : ℝ,
      let b := ∫ u, (∫ w, G (u,w) ∂stdGaussian (E d)) ∂stdGaussian (E e)
      biased A l (exceed n G h) ≤ psi ((h-b-a₀*drift n l) / D)) ∧
    (∀ (F : Event d e n), (∀ ε, Measurable (F ε)) →
      (∀ ε z, 0 ≤ F ε z ∧ F ε z ≤ 1) →
      ∀ g : ℝ, reference F ≤ survival g → biased A l F ≤ psi (g - drift n l))

end GaussianTilts.Paper.Balanced
end

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Paper

/-! Proposition 26. Each routine receives one independent standard
normal seed. The forward and finite-horizon routines may be coupled by
using the same seed. Both must pay for any oracle calls at the given pair.
A reverse failure still has a charged transcript. -/

structure Search (d : ℕ) where
  full : Routine (E d) ((E d × E d) × ℝ) (ℕ × Bool)
  test : ℕ → Routine (E d) ((E d × E d) × ℝ) Bool
  reverse : Routine (E d) ℝ ((E d × E d) × Bool)

namespace Search
variable {d : ℕ}

abbrev seed := gaussianReal 0 1
abbrev base (d : ℕ) := (stdGaussian (E d)).prod (stdGaussian (E d))
def H (f : E d → ℝ) (z : E d × E d) := f z.1 - f z.2
def high (L B : ℝ) (f : E d → ℝ) := {z | B*(max 1 L)^2 < H f z}
def budget (K : ℕ) (f : E d → ℝ) (z : E d × E d) (j : ℕ) :=
  K * (⌈H f z⌉₊ + j + 1)

abbrev Record (d : ℕ) := (E d × E d) → ℝ → ℕ × Bool
def p (Y : Record d) (z : E d × E d) (j : ℕ) := seed.real {u | Y z u = (j,false)}
def q (Y : Record d) (z : E d × E d) := seed.real {u | (Y z u).2 = true}

/-- Observable forward records, and reverse output and success bit. -/
structure Law (S : Search d) (f : E d → ℝ) (L B a c : ℝ) (K : ℕ) where
  Y : Record d
  R : ℝ → (E d × E d) × Bool
  work : ℝ → ℕ
  hmY : Measurable (Function.uncurry Y)
  hmR : Measurable R
  hmW : Measurable work
  full : ∀ z ∈ high L B f, ∀ u,
    S.full.RunsLE f (z,u) (Y z u) (budget K f z (Y z u).1)
  test : ∀ z ∈ high L B f, ∀ u j,
    (S.test j).RunsLE f (z,u) (decide (Y z u = (j,false))) (budget K f z j)
  failure : ∀ z ∈ high L B f, ∀ j, p Y z j ≤
    exp (-(a * (⌈H f z⌉₊ / (max 1 L)^2) * (j+1:ℝ)^6))
  mass : ∀ z, q Y z = 1 - ∑' j, p Y z j
  levels : (∫⁻ z, (high L B f).indicator
    (fun z => ∫⁻ u, ENNReal.ofReal (exp ((Y z u).1:ℝ)) ∂seed) z ∂base d) ≤ 4
  reverse : ∀ u, S.reverse.RunsLE f u (R u) (work u)
  accepted : ∀ T, MeasurableSet T →
    seed {u | (R u).2 = true ∧ (R u).1 ∈ T} =
      ∫⁻ z in high L B f ∩ T, ENNReal.ofReal (exp (H f z) * q Y z) ∂base d
  cost : (∫⁻ u, ENNReal.ofReal (exp (c * work u)) ∂seed) ≤ 4

end Search

def SearchClaim : Prop :=
  ∃ (K : ℕ) (a c B₀ : ℝ), 0 < K ∧ 0 < a ∧ 0 < c ∧ 0 < B₀ ∧
    ∀ B ≥ B₀, ∀ L : ℝ, 0 ≤ L → ∀ d : ℕ, 0 < d → ∃ S : Search d,
      ∀ f, Lip L f → Nonempty (S.Law f L B a c K)

end GaussianTilts.Paper
end

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal RealInnerProductSpace ContDiff
noncomputable section
namespace GaussianTilts.Paper.Hard

variable {m d : ℕ}

/-- Parameters of the bounded family. The square root is the positive
one and amplitude is 8^(1/4) exp(9π/8). -/
def beta : ℝ := 1/100000
def offset : ℝ := √((9*π/2) / beta)
def amplitude : ℝ := exp (log 8 / 4 + 9*π/8)

def hidden (v : E m) : Prop := ‖v‖^2 ∈ Icc (1/4:ℝ) (1/2)

def family (v : E m) (x : E (m+1)) :=
  log (1 + tanh (x 0)/16 +
    amplitude * exp (-beta * (⟪v,WithLp.toLp 2 (fun i : Fin m => x i.succ)⟫ - offset)^2))

def event (m : ℕ) : Set (E (m+1)) := {x | 0 < x 0}

/-- For a smooth function, the second derivative on the indicated
line at t = 0 is the quadratic form of the Hessian at x on u. -/
def Regular (f : E d → ℝ) : Prop :=
  Lip 1 f ∧ ContDiff ℝ ∞ f ∧ (∃ M : ℝ, ∀ x, |f x| ≤ M) ∧
  ∀ x u, |deriv (deriv (fun t : ℝ => f (x + t • u))) 0| ≤ ‖u‖^2/2

/-- Every capped algorithm has a member of the family for which a
single fixed output event witnesses the lower bound. The quantifiers
include an actual terminal record on this member. -/
def ProjectionLower : Prop :=
  (∀ m : ℕ, ∀ v : E m, hidden v → Regular (family v)) ∧
  ∃ c C : ℝ, ∃ D : ℕ, 0 < c ∧ 0 < C ∧ 0 < D ∧
    ∀ n m : ℕ, 1 ≤ n → D*n ≤ m →
    ∀ A : Algorithm (E (m+1)) (E (m+1)), A.Capped n →
    ∃ v : E m, hidden v ∧ ∃ (y : A.Ω → E (m+1)) (N : A.Ω → ℕ),
      Measurable y ∧ Measurable N ∧
      (∀ᵐ t ∂A.μ, A.EndsAt (family v) t (y t) (N t)) ∧
      c*exp (-C*n) < |(A.μ.map y).real (event m) - mass (family v) (event m)|

/-- Exactness only on the bounded family is required. A conclusion
for every terminal representation makes the cost interpretation explicit. -/
def ExactTailLower : Prop :=
  ∃ c C : ℝ, ∃ D : ℕ, 0 < c ∧ 0 < C ∧ 0 < D ∧
    ∀ n m : ℕ, 1 ≤ n → D*n ≤ m →
    ∀ A : Algorithm (E (m+1)) (E (m+1)),
    (∀ v : E m, hidden v → A.Solves (family v) 1 ⊤ (Exact (family v))) →
    ∃ v : E m, hidden v ∧ ∀ (y : A.Ω → E (m+1)) (N : A.Ω → ℕ),
      Measurable y → Measurable N →
      (∀ᵐ t ∂A.μ, A.EndsAt (family v) t (y t) (N t)) →
      c*exp (-C*n) < A.μ.real {t | n < N t}

def LowerCap : Prop :=
  ∃ c > (0:ℝ), ∃ δ > (0:ℝ), ∀ ε : ℝ, 0 < ε → ε ≤ δ →
    ∀ n : ℕ, FitsCap n ε 1 → c * log (1/ε) ≤ n

end GaussianTilts.Paper.Hard
end

/-! Conditional forward record for a pool. Level zero has two likelihood
terms and a constant. Level i+1 has a plain and a tilted term of the
same mass. Every level uses a fresh balanced pattern, Gaussian column
matrix, fair half and Brownian increment. The last two are used only
on continuation. -/

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal BigOperators
noncomputable section
namespace GaussianTilts.Paper.Balanced.Arc

structure Parameters where
  halfBase : ℕ
  h : ℝ
  plain : ℝ
  first : ℝ
  second : ℝ
  lambda₁ : ℝ
  lambda₂ : ℝ
  gate : ℝ
  initial : ℝ
  κ : ℝ

def original : Parameters :=
  ⟨30,4.9,4.5,0.85,0.012,2.55,4.65,7.1,3.5,0.0014⟩

def fast : Parameters :=
  ⟨22,4.25,4.65,0.878,0.0154,2.9,6.9,6.55,3.6,0.0025⟩

variable {d : ℕ}

def intervals (d : ℕ) := 128 * ⌈32 * √(d:ℝ)⌉₊

def width (d i : ℕ) := π / (4 * intervals d * 2^i)

def angle (d i j : ℕ) := (2 * (j:ℝ) + 1) * width d i

abbrev Pair (d : ℕ) := E d × E d

def radius (p : Pair d) := √(‖p.1‖^2 + ‖p.2‖^2)

def position (p : Pair d) (θ : ℝ) := sin θ • p.1 + cos θ • p.2

def speed (p : Pair d) (θ : ℝ) := cos θ • p.1 - sin θ • p.2

def center (p : Pair d) (i j : ℕ) (b : E d) :=
  cos (width d i) • position p (angle d i j) + b

def tangent (p : Pair d) (i j : ℕ) := speed p (angle d i j)

def halfCount (P : Parameters) (i : ℕ) := P.halfBase * 4^i + 2

def size (P : Parameters) (i : ℕ) := 2 * halfCount P i

def sigma (P : Parameters) (d i : ℕ) := √((size P i : ℝ) - 1) * sin (width d i)

def scale (P : Parameters) (d i : ℕ) := √(size P i : ℝ) * sin (width d i)

def step (P : Parameters) (d i : ℕ) := √(sigma P d i ^2 - sigma P d (i+1)^2)

def probe (P : Parameters) (f : E d → ℝ) (i : ℕ) (U V : E d) :=
  f (U + scale P d i • V) / (width d i * √(size P i : ℝ))

def s (P : Parameters) (i : ℕ) := P.initial * 2^i

def mass (P : Parameters) : ℕ → ℝ
  | 0 => P.κ
  | i+1 => mass P i * exp (-(s P i)^2 / 2)

def payment (P : Parameters) : (i : ℕ) → Word (halfCount P i) → E (size P i) → ℝ
  | 0, ε, A => P.plain + P.first * likelihood ε P.lambda₁ A + P.second * likelihood ε P.lambda₂ A
  | i+1, ε, A => mass P i * (1 + likelihood ε (1.15 * s P i) A)

def passes (P : Parameters) (R : ℝ) : ℕ → ℝ → Prop
  | 0, T => P.gate < T
  | i+1, T => 2.8 * s P i < T ∧ 3.4 * s P i < R

abbrev Draw (d n : ℕ) := Word n × Columns d n
abbrev Next (d : ℕ) := Bool × E d
abbrev Layer (P : Parameters) (d i : ℕ) := Draw d (halfCount P i) × Next d
abbrev Tape (P : Parameters) (d : ℕ) := ∀ i, Layer P d i

def fair (X : Type) [Fintype X] [MeasurableSpace X] : Measure X :=
  (Fintype.card X : ℝ≥0∞)⁻¹ • Measure.count

abbrev drawLaw (d n : ℕ) := (fair (Word n)).prod (stdGaussian (Columns d n))
abbrev nextLaw (d : ℕ) := (fair Bool).prod (stdGaussian (E d))
abbrev layerLaw (P : Parameters) (d i : ℕ) := (drawLaw d (halfCount P i)).prod (nextLaw d)
abbrev tapeLaw (P : Parameters) (d : ℕ) := Measure.infinitePi (layerLaw P d)

def readings (P : Parameters) (f : E d → ℝ) (p : Pair d) (i j : ℕ) (b : E d)
    (D : Draw d (halfCount P i)) :=
  observations (probe P f i (center p i j b)) D.1 (tangent p i j) D.2

def child (j : ℕ) (r : Bool) := if r then 2*j+1 else 2*j

def jitter (P : Parameters) (i : ℕ) (b z : E d) := b + step P d i • z

open Classical in
def score (P : Parameters) (f : E d → ℝ) (p : Pair d) (t : Tape P d) :
    ℕ → ℕ → ℕ → E d → ℝ
  | 0, _, _, _ => 0
  | k+1, i, j, b =>
    let D := (t i).1
    let A := readings P f p i j b D
    payment P i D.1 A +
      if passes P (radius p) i (statistic D.1 A) then
        score P f p t k (i+1) (child j (t i).2.1) (jitter P i b (t i).2.2)
      else 0

/-- Any depth reaching the deterministic radius cutoff is sufficient. -/
def covers (P : Parameters) (p : Pair d) (k : ℕ) : Prop :=
  radius p ≤ 3.4 * s P k

def record (P : Parameters) (f : E d → ℝ) (p : Pair d) (k j : ℕ) (t : Tape P d) :=
  score P f p t (k+2) 0 j 0

abbrev Anchors (d : ℕ) := Fin 16 → E d

def gap (f : E d → ℝ) (x : E d) (y : Anchors d) :=
  f x - log (𝔼 a, exp (f (y a)))

def expectedLog (P : Parameters) (f : E d → ℝ) (x : E d) (y : Anchors d)
    (k : Fin 16 → ℕ) :=
  𝔼 a, 𝔼 j : Fin (intervals d),
    ∫ t, log (record P f (x,y a) (k a) j t) ∂tapeLaw P d

/-- Proposition 20. Averaging over the selected anchor and initial interval
is part of the conditional law of the record. All scores are computed by
the displayed finite recursion, with deterministic depth chosen separately
for each anchor. -/
def RecordClaim (P : Parameters) : Prop :=
  ∀ d : ℕ, 0 < d → ∀ (f : E d → ℝ), Lip 1 f → ∀ (x : E d) (y : Anchors d),
    (∀ a, ∃ k, covers P (x,y a) k) ∧
    ∀ k : Fin 16 → ℕ, (∀ a, covers P (x,y a) (k a)) →
      (∀ (a : Fin 16) (j : Fin (intervals d)),
        (∀ t, 0 < record P f (x,y a) (k a) j t) ∧
        Integrable (fun t => log (record P f (x,y a) (k a) j t)) (tapeLaw P d)) ∧
      (P.h < gap f x y →
        log (exp (gap f x y) - exp P.h) ≤ expectedLog P f x y k)

/-- Scale and monotone Brownian clock, at all potential levels. -/
def ScaleClaim (P : Parameters) : Prop :=
  ∀ d : ℕ, 0 < d → ∀ i,
    0.001 / √(d:ℝ) ≤ scale P d i ∧ scale P d i ≤ 0.0016 / √(d:ℝ) ∧
      sigma P d (i+1)^2 < sigma P d i ^2

end GaussianTilts.Paper.Balanced.Arc
end

open MeasureTheory ProbabilityTheory Real Filter Set Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Paper



/-! The external interface uses a fixed signed dyadic format. Both the
input and reply alphabets count the integer part and sign. The restriction
to finite words here concerns the interface and output only. -/

abbrev Code (M : ℕ) := Fin (2*M+1)

def signedValue {M : ℕ} (n : ℕ) (u : Code M) : ℝ :=
  (1/(2:ℝ)^n) * ((u.val : ℝ) - M)

abbrev CodePoint (d M : ℕ) := Fin d → Code M

def decodePoint {d M : ℕ} (n : ℕ) (x : CodePoint d M) : E d :=
  WithLp.toLp 2 (fun i => signedValue n (x i))

def FitsTable {d M N : ℕ} (n : ℕ) (f : E d → ℝ) (v : CodePoint d M → Code N) : Prop :=
  ∀ x, |signedValue n (v x) - f (decodePoint n x)| ≤ 1/(2:ℝ)^n

def wordScale (B : ℕ) := (1+√(B:ℝ))*Real.exp ((B:ℝ)/8)

def externalSize (d : ℕ) (L ε : ℝ) :=
  1+Real.log (d+1:ℝ)+Real.log (1+L)+Real.log (1/ε)

/-- A single capped algorithm for every fixed table consistent with the target.
It is chosen using the supplied budget B and the desired accuracy and rounding rule.
The fractional precision n, signed ranges and cap are chosen before the output precision. -/
def ExternalWordClaim : Prop :=
  ∀ r : ℝ, 1 ≤ r → ∃ K D : ℝ, 0 < K ∧ 0 < D ∧
    ∀ (d B : ℕ) (ε : ℝ), 0 < d → 1 ≤ B → 0 < ε → ε ≤ 1/2 →
    ∃ n M N w cap : ℕ, n ≤ w ∧ 2*M+1 ≤ 2^w ∧ 2*N+1 ≤ 2^w ∧
      (∀ L : ℝ, 0 ≤ L → B = max 1 ⌈L^2⌉₊ → (w:ℝ) ≤ K * externalSize d L ε) ∧
      (cap:ℝ) ≤ D * wordScale B * (1/ε)^(1/r) ∧
      (∀ f : E d → ℝ, Lip (√(B:ℝ)) f → |f 0| ≤ 1 →
        ∃ v : CodePoint d M → Code N, FitsTable n f v) ∧
      ∀ (b : ℕ) (R : Fin d → ℝ → ℝ), (∀ i, Nearest b (R i)) →
        ∃ J : ℕ, 2*J+1 ≤ 2^(w+b) ∧
        ∃ A : Algorithm (CodePoint d M) (CodePoint d J),
          ∀ f, Lip (√(B:ℝ)) f → |f 0| ≤ 1 →
          ∀ v : CodePoint d M → Code N, FitsTable n f v →
          BoundedRun A (signedValue n ∘ v) r cap (ENNReal.ofReal (D * wordScale B))
            (fun ν => roundedTV R ε f (ν.map (decodePoint b)))

end GaussianTilts.Paper
end

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Paper

open Search

abbrev Corrector (d : ℕ) := Routine (E d) ((E d × E d) × ℝ) ℝ

/-- The reported factor uses fresh randomness after a successful reverse
trial. The exponential moment includes the full cost at a high pair. -/
structure Correction {d : ℕ} {S : Search d} {f : E d → ℝ} {L B a c : ℝ} {K : ℕ}
    (A : Corrector d) (D : S.Law f L B a c K) (η C : ℝ) where
  value : ((E d × E d) × ℝ) → ℝ
  work : ((E d × E d) × ℝ) → ℕ
  mv : Measurable value
  mw : Measurable work
  range : ∀ z u, value (z,u) ∈ Icc (1:ℝ) 5
  runs : ∀ z ∈ high L B f, ∀ᵐ u ∂seed, A.RunsLE f (z,u) (value (z,u)) (work (z,u))
  unbiased : ∀ z ∈ high L B f, q D.Y z > 0 ∧
    (∫ u, value (z,u) ∂seed) = 1 / q D.Y z
  cost : (∫⁻ z in high L B f, ENNReal.ofReal (exp (H f z)) *
    (∫⁻ u, ENNReal.ofReal (exp (η / (max 1 L)^2 * work (z,u))) ∂seed) ∂base d) ≤
    ENNReal.ofReal (exp (C*(max 1 L)^2))

/-- A common correction routine works for every admissible search
implementation and requires no access to the probabilities pⱼ. -/
def CorrectionClaim : Prop :=
  ∀ (K : ℕ) (a : ℝ), 0 < K → 0 < a →
    ∃ (B₀ η C : ℝ), 0 < B₀ ∧ 0 < η ∧ 0 < C ∧
    ∀ B ≥ B₀, ∀ L : ℝ, 0 ≤ L → ∀ d : ℕ, 0 < d → ∀ S : Search d, ∃ A : Corrector d,
      ∀ f, Lip L f → ∀ c : ℝ, ∀ D : S.Law f L B a c K, Nonempty (Correction A D η C)

end GaussianTilts.Paper
end

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Paper

/-- One exact scalar-query decision tree per dimension and Lipschitz
bound. Its first report and its number of paid replies are taken on the
same tape. The exponential tail constant is universal. -/
def ExponentialSampler : Prop :=
  ∃ C > (0:ℝ), ∀ L : ℝ, 0 ≤ L → ∀ d : ℕ, 0 < d →
    ∃ A : Algorithm (E d) (E d), ∀ f, Lip L f →
      ∃ (y : A.Ω → E d) (N : A.Ω → ℕ), Measurable y ∧ Measurable N ∧
        (∀ᵐ t ∂A.μ, A.EndsAt f t (y t) (N t)) ∧ Exact f (A.μ.map y) ∧
        (∫⁻ t, ENNReal.ofReal (exp (N t / exp (C*(1+L^2)))) ∂A.μ) ≤ 2

/-- Uniform deterministic caps at unit Lipschitz constant. The upper
bound is attained by some integer cap. The lower bound holds for every
feasible cap at the same accuracy. -/
def SharpBudget : Prop :=
  ∃ c C δ : ℝ, 0 < c ∧ 0 < C ∧ 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ δ →
    (∃ n : ℕ, FitsCap n ε 1 ∧ (n:ℝ) ≤ C*log (1/ε)) ∧
    ∀ n : ℕ, FitsCap n ε 1 → c*log (1/ε) ≤ n

def BudgetClaim : Prop := ExponentialSampler ∧ SharpBudget

end GaussianTilts.Paper
end

open Real
noncomputable section
namespace GaussianTilts.Paper

/-- One cap works for all positive dimensions. Within each dimension the
algorithm is chosen before the potential and halts at or before that cap
on every tape and every history. -/
def JointUpperClaim : Prop :=
  ∃ C > (0:ℝ), ∀ L ε : ℝ, 1 ≤ L → 0 < ε → ε ≤ 1/2 →
    ∃ n : ℕ, FitsCap n ε L ∧ (n:ℝ) ≤ C * ((1+L)*exp (L^2/8)) * log (2/ε)

def JointClaim := JointUpperClaim ∧ JointLowerClaim

end GaussianTilts.Paper
end

open MeasureTheory ProbabilityTheory Real Filter Set Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Paper



/-- The strict zero-error lower constant holds eventually. For the full
range of tolerances up to 1/2, the query order is uniform in both the output
precision and the coordinate-specific tie rules. -/
def RoundedOrderClaim : Prop :=
  (∀ᶠ L : ℝ in atTop,
    ENNReal.ofReal (1.0085*L*Real.exp (L^2/8)) < roundedSampling 0 L ∧
      roundedSampling 0 L ≤ sampling 0 1 L) ∧
  ∃ D > (0:ℝ), ∀ᶠ L : ℝ in atTop, ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1/2 →
    ENNReal.ofReal ((1/8)*L*Real.exp (L^2/8)) ≤ roundedSampling ε L ∧
      ∀ (d b : ℕ), 0 < d → ∀ R : Fin d → ℝ → ℝ, (∀ i, Nearest b (R i)) →
        roundedBest R ε L ≤ ENNReal.ofReal (D*L*Real.exp (L^2/8))

/-- Input bits required for a fixed decoding. Even preprocessing the
entire vector of exact answers into a reply table cannot evade this bound.
The response format and the final output encoding are unrestricted. -/
def WordLowerClaim : Prop :=
  ∀ (d b w : ℕ) (L ε : ℝ), 0 < d → 1 ≤ L → 0 < ε → ε < 1/160000 →
    ∀ R : Fin d → ℝ → ℝ, (∀ i, Nearest b (R i)) →
    ∀ (Q Y : Type) [MeasurableSpace Q] [MeasurableSpace Y]
      (decode : Q → E d) (report : Y → E d) (reply : (Q → ℝ) → Q → ℝ),
    Measurable report →
    (∀ i, ∃ S : Finset ℝ, S.card ≤ 2^w ∧ ∀ q, decode q i ∈ S) →
    ∀ A : Algorithm Q Y,
      (∀ f, Lip L f → f 0 = 0 → A.Solves (reply (f ∘ decode)) 1 ⊤
        (fun ν => roundedTV R ε f (ν.map report))) →
      Real.log (L*√d/(160000*ε)) / Real.log 2 ≤ w

end GaussianTilts.Paper
end

/-! Unit-Lipschitz sampling by scalar probes. A direct query specifies a
pool vector. A column query specifies its level, centre and column, so
the transcript records the scale even at the finest levels. -/

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal
noncomputable section
namespace GaussianTilts.Paper.Balanced.Wrapper

abbrev Query (d : ℕ) := E d ⊕ (ℕ × E d × E d)

variable {d : ℕ}

/-- A request receives just the scalar value of the oracle at this point. -/
def point : Query d → E d
  | .inl x => x
  | .inr (i,U,V) => U + Arc.scale Arc.fast d i • V

theorem point_measurable : Measurable (point (d := d)) := by
  have h : Measurable (Arc.scale Arc.fast d) := measurable_of_countable _
  change Measurable (Sum.elim id (fun p : ℕ × E d × E d => p.2.1 + Arc.scale Arc.fast d p.1 • p.2.2))
  exact measurable_id.sumElim (measurable_snd.fst.add ((h.comp measurable_fst).smul measurable_snd.snd))

/-- Replace each request by its position. Finite signed responses are
unchanged and the transcript has exactly the same length. -/
def scalarAlgorithm (A : Algorithm (Query d) (E d)) : Algorithm (E d) (E d) where
  Ω := A.Ω
  μ := A.μ
  action n t := Sum.map point id (A.action n t)
  valid n := (point_measurable.sumMap measurable_id).comp (A.valid n)

def Paid (A : Algorithm (Query d) (E d)) (f : E d → ℝ) (b C : ℝ) : Prop :=
  ∃ (y : A.Ω → E d) (N : A.Ω → ℕ), Measurable y ∧ Measurable N ∧
    (∀ᵐ t ∂A.μ, A.EndsAt (f ∘ point) t (y t) (N t) ∧
      (scalarAlgorithm A).EndsAt f t (y t) (N t)) ∧ Exact f (A.μ.map y) ∧
    (∫⁻ t, (N t : ℝ≥0∞) ∂A.μ) ≤ ENNReal.ofReal b ∧
    (∫⁻ t, (N t : ℝ≥0∞)^2 ∂A.μ) ≤ ENNReal.ofReal C

/-- A common strict upper bound for the mean, and a common finite bound for
the second moment. The same algorithm and the same transcript count occur
in both assertions. -/
def Explicit : Prop :=
  Arc.ScaleClaim Arc.fast ∧
    ∃ b C : ℝ, 0 ≤ b ∧ b < 164 ∧ 0 ≤ C ∧ ∀ d : ℕ, 0 < d →
      ∃ A : Algorithm (Query d) (E d), ∀ f, Lip 1 f → Paid A f b C

end GaussianTilts.Paper.Balanced.Wrapper
end

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Paper.Prox

open scoped MeasureTheory

variable {d : ℕ}

def admissible (G : ℝ) (V : E d → ℝ) : Prop :=
  Lip G V ∧ Integrable (fun x => exp (-V x)) (volume : Measure (E d))

def equilibrium (V : E d → ℝ) := (volume : Measure (E d)).tilted (fun x => -V x)

def shift (G : ℝ) (x z : E d) := x + G⁻¹ • z

def weight (G : ℝ) (V : E d → ℝ) (y u : E d) := -V (shift G y u)

/-- A draw of the auxiliary Gaussian, followed by a draw from the
conditional Gibbs law. The function being tested can see both draws. -/
def move (G : ℝ) (V : E d → ℝ) (x : E d) (F : E d → E d → ℝ) :=
  ∫ z, ∫ u, F (shift G x z) (shift G (shift G x z) u)
    ∂(tilt (weight G V (shift G x z))) ∂stdGaussian (E d)

def test {X : Type} [MeasurableSpace X] (h : X → ℝ) : Prop :=
  Measurable h ∧ ∃ C : ℝ, ∀ x, |h x| ≤ C

/-- Characterization of the transition by all bounded Borel observables. -/
def Transition (G : ℝ) (V : E d → ℝ) (K : Kernel (E d) (E d)) : Prop :=
  ∀ h, test h → ∀ x, (∫ t, h t ∂K x) = move G V x (fun _ t => h t)

abbrev History (d k : ℕ) := E d × (Fin k → E d × E d)

def prepend {k : ℕ} (x y : E d) (p : History d k) : History d (k+1) :=
  (x, Fin.cons (y,p.1) p.2)

def pathMean (G : ℝ) (V : E d → ℝ) :
    ∀ k : ℕ, (History d k → ℝ) → E d → ℝ
  | 0, F, x => F (x,Fin.elim0)
  | k+1, F, x => move G V x (fun y t => pathMean G V k (F ∘ prepend x y) t)

def pathLaw (G : ℝ) (V : E d → ℝ) (k : ℕ) (ρ : Measure (E d))
    (ν : Measure (History d k)) : Prop :=
  ∀ F, test F → (∫ p, F p ∂ν) = ∫ x, pathMean G V k F x ∂ρ

/-- The output consists of X₀ followed by the pairs (Yⱼ,Xⱼ₊₁).
One algorithm works for all the potentials, given G and the initial law. -/
def Simulation : Prop :=
  ∃ b : ℝ, 0 ≤ b ∧ b < 164 ∧ ∀ (d : ℕ), 0 < d → ∀ G : ℝ, 0 < G →
    ∀ (k : ℕ), 0 < k → ∀ (ρ : Measure (E d)), IsProbabilityMeasure ρ →
      ∃ A : Algorithm (E d) (History d k), ∀ V, Lip G V →
        A.Solves V 1 (ENNReal.ofReal (k*b)) (pathLaw G V k ρ)

def iterateLaw (K : Kernel (E d) (E d)) (k : ℕ) (ρ : Measure (E d)) :=
  (fun μ => K ∘ₘ μ)^[k] ρ

def endpoint : ∀ k : ℕ, History d k → E d
  | 0, p => p.1
  | k+1, p => (p.2 (Fin.last k)).2

def KernelClaim : Prop :=
  ∀ (d : ℕ) (G : ℝ), 0 < G → ∀ V : E d → ℝ, Lip G V →
    (∃ K, IsMarkovKernel K ∧ Transition G V K) ∧
    ∀ K, IsMarkovKernel K → Transition G V K →
      ∀ (k : ℕ) (ρ : Measure (E d)) (ν : Measure (History d k)),
        IsProbabilityMeasure ρ → IsProbabilityMeasure ν → pathLaw G V k ρ ν →
          ν.map (endpoint k) = iterateLaw K k ρ

def optimal (μ : Measure (E d)) (α : ℝ) : Prop :=
  0 < α ∧ Poincare μ α⁻¹ ∧ ∀ β : ℝ, 0 < β → Poincare μ β⁻¹ → β ≤ α

def form (μ : Measure (E d)) (K : Kernel (E d) (E d)) (h : E d → ℝ) :=
  (∫ p, (h p.1 - h p.2)^2 ∂(μ ⊗ₘ K)) / 2

/-- The variational gap is taken over the whole L² space. -/
def hasGap (μ : Measure (E d)) (K : Kernel (E d) (E d)) (b : ℝ) : Prop :=
  ∀ h : E d → ℝ, MemLp h 2 μ → b * Var[h; μ] ≤ form μ K h

def gap (μ : Measure (E d)) (K : Kernel (E d) (E d)) :=
  sSup {b | hasGap μ K b}

def GapClaim : Prop :=
  ∀ (d : ℕ), 0 < d → ∀ (G : ℝ), 0 < G → ∀ V : E d → ℝ, admissible G V →
    ∀ K, IsMarkovKernel K → Transition G V K →
      let μ := equilibrium V
      IsProbabilityMeasure μ ∧ K ∘ₘ μ = μ ∧
      (μ ⊗ₘ K).map Prod.swap = μ ⊗ₘ K ∧
      (∀ h : E d → ℝ, MemLp h 2 μ → 0 ≤ ∫ p, h p.1 * h p.2 ∂(μ ⊗ₘ K)) ∧
      ∀ α, optimal μ α →
        hasGap μ K (gap μ K) ∧ α / (G^2 + α) ≤ gap μ K ∧
        gap μ K ≤ min (4*α / G^2) (1/((d:ℝ)+1)) ∧ α ≤ G^2/d

end GaussianTilts.Paper.Prox
end

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Paper.Prox

open scoped MeasureTheory

variable {d : ℕ}

def imbalance (ρ μ : Measure (E d)) (x : E d) := (ρ.rnDeriv μ x).toReal - 1

open scoped Classical in
/-- Chi-square divergence is infinite for singular mass or a non-square-
integrable density. -/
def chi (ρ μ : Measure (E d)) :=
  if ρ ≪ μ ∧ MemLp (imbalance ρ μ) 2 μ then
    ENNReal.ofReal (∫ x, (imbalance ρ μ x)^2 ∂μ)
  else ∞

def ChiClaim : Prop :=
  ∀ (d : ℕ) (G : ℝ), 0 < G → ∀ V : E d → ℝ, admissible G V →
    ∀ K, IsMarkovKernel K → Transition G V K →
    ∀ α : ℝ, 0 < α → Poincare (equilibrium V) α⁻¹ →
    ∀ ρ, IsProbabilityMeasure ρ → ∀ k : ℕ,
      chi (iterateLaw K k ρ) (equilibrium V) ≤
        chi ρ (equilibrium V) / ENNReal.ofReal ((1 + α/G^2)^(2*k))

end GaussianTilts.Paper.Prox
end

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Paper.Prox

open scoped MeasureTheory

open InformationTheory

variable {d : ℕ}

/-- The squared Wasserstein distance, allowing infinite transportation cost. -/
def Wsq (ρ μ : Measure (E d)) : ℝ≥0∞ :=
  ⨅ J : Measure (E d × E d), ⨅ _ : J.fst = ρ, ⨅ _ : J.snd = μ,
    ∫⁻ p, ENNReal.ofReal (‖p.1-p.2‖^2) ∂J

def densityMoment (q : ℝ) (ρ μ : Measure (E d)) :=
  ∫⁻ x, (ρ.rnDeriv μ x)^q ∂μ

open scoped Classical in
def renyi (q : ℝ) (ρ μ : Measure (E d)) :=
  if ρ ≪ μ ∧ densityMoment q ρ μ ≠ ⊤ then
    ENNReal.ofReal (Real.log (densityMoment q ρ μ).toReal / (q-1))
  else (⊤ : ℝ≥0∞)

/-- One-step inequalities from Chen, Chewi, Salim and Wibisono,
Theorems 1 and 2 and Appendix A.3. The positive step size is η.
No scalar oracle or implementation is assumed here. -/
def ConvexStep : Prop :=
  ∀ (d : ℕ) (η : ℝ), 0 < η → ∀ V : E d → ℝ, ConvexOn ℝ univ V →
    Integrable (fun x => exp (-V x)) (volume : Measure (E d)) →
    ∀ K, IsMarkovKernel K → Transition (√η)⁻¹ V K →
    ∀ ρ, IsProbabilityMeasure ρ →
      let μ := equilibrium V
      Wsq (K ∘ₘ ρ) μ ≤ Wsq ρ μ ∧
      (klDiv ρ μ)⁻¹ + ENNReal.ofReal η / Wsq ρ μ ≤ (klDiv (K ∘ₘ ρ) μ)⁻¹

/-- A late-iteration consequence of Theorem 4 of Chen, Chewi, Salim
and Wibisono. The time allowed before exponential decay is rounded up. -/
def RenyiDecay : Prop :=
  ∀ (d : ℕ) (η : ℝ), 0 < η → ∀ V : E d → ℝ, Continuous V →
    Integrable (fun x => exp (-V x)) (volume : Measure (E d)) →
    ∀ K, IsMarkovKernel K → Transition (√η)⁻¹ V K →
    ∀ α : ℝ, 0 < α → Poincare (equilibrium V) α⁻¹ →
    ∀ ρ, IsProbabilityMeasure ρ → ∀ q D : ℝ, 2 ≤ q → 0 ≤ D →
    renyi q ρ (equilibrium V) ≤ ENNReal.ofReal D →
    ∀ n j : ℕ, q*D ≤ 2*n*Real.log (1+α*η) →
      renyi q (iterateLaw K (n+j) ρ) (equilibrium V) ≤
        ENNReal.ofReal (exp (-(2*j*Real.log (1+α*η)/q)))

def KLClaim : Prop :=
  ∀ (d : ℕ) (G : ℝ), 0 < G → ∀ V : E d → ℝ, admissible G V →
    ConvexOn ℝ univ V → ∀ K, IsMarkovKernel K → Transition G V K →
    ∀ ρ, IsProbabilityMeasure ρ → ∀ k : ℕ, 0 < k →
      klDiv (iterateLaw K k ρ) (equilibrium V) ≤
        ENNReal.ofReal (G^2/k) * Wsq ρ (equilibrium V)

def KLWork : Prop :=
  ∀ (d : ℕ), 0 < d → ∀ (G W ε : ℝ), 0 < G → 0 ≤ W → 0 < ε →
    ∀ ρ : Measure (E d), IsProbabilityMeasure ρ →
    ∃ A : Algorithm (E d) (E d), ∀ V, admissible G V → ConvexOn ℝ univ V →
      Wsq ρ (equilibrium V) ≤ ENNReal.ofReal W →
      A.Solves V 1 (ENNReal.ofReal (164*(1+G^2*W/ε)))
        (fun ν => klDiv ν (equilibrium V) ≤ ENNReal.ofReal ε)

def RenyiWork : Prop :=
  ∀ (d : ℕ), 0 < d → ∀ (G α q D ε : ℝ), 0 < G → 0 < α →
    2 ≤ q → 0 ≤ D → 0 < ε → ε ≤ 1/2 →
    ∀ ρ : Measure (E d), IsProbabilityMeasure ρ →
    ∃ A : Algorithm (E d) (E d), ∀ V, admissible G V →
      Poincare (equilibrium V) α⁻¹ → renyi q ρ (equilibrium V) ≤ ENNReal.ofReal D →
      A.Solves V 1 (ENNReal.ofReal (820 * (q*G^2/α) * (D + Real.log (1/ε))))
        (fun ν => renyi q ν (equilibrium V) ≤ ENNReal.ofReal ε)

end GaussianTilts.Paper.Prox
end

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Paper.Prox

open scoped MeasureTheory

/-- Dimension-free cost without specifying a numerical constant. -/
def FiniteSimulation : Prop :=
  ∃ b : ℝ, 0 < b ∧ ∀ d : ℕ, 0 < d → ∀ G : ℝ, 0 < G →
    ∀ k : ℕ, 0 < k → ∀ ρ : Measure (E d), IsProbabilityMeasure ρ →
      ∃ A : Algorithm (E d) (History d k), ∀ V, Lip G V →
        A.Solves V 1 (ENNReal.ofReal (k*b)) (pathLaw G V k ρ)

/-- An exact unit-scale scalar sampler with a dimension-free second moment. -/
def FiniteSecond : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ d : ℕ, 0 < d → ∃ A : Algorithm (E d) (E d),
    ∀ f, Lip 1 f → A.Solves f 2 (ENNReal.ofReal c) (Exact f)

end GaussianTilts.Paper.Prox
end

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Paper.Prox

open scoped MeasureTheory

open Balanced.Wrapper

/-- A numerical sharpening with a common second moment over all
dimensions. The two guarantees are about the same random transcript. -/
def UnitNumerical : Prop :=
  ∃ C ≥ (0:ℝ), ∀ d : ℕ, 0 < d →
    ∃ A : Algorithm (Query d) (E d), ∀ f, Lip 1 f → Paid A f 162.72 C

def Relaxation : Prop :=
  ∀ (d : ℕ), 0 < d → ∀ (G : ℝ), 0 < G → ∀ V : E d → ℝ, admissible G V →
    ∀ K, IsMarkovKernel K → Transition G V K → ∀ α, optimal (equilibrium V) α →
      let T := (gap (equilibrium V) K)⁻¹
      max (G^2/(4*α)) (d+1:ℝ) ≤ T ∧ T ≤ 2*G^2/α

/-- Exact simulation, marginal law, convergence and spectral estimates. -/
def Corollary : Prop :=
  Simulation ∧ KernelClaim ∧ KLClaim ∧ ChiClaim ∧ GapClaim ∧ Relaxation ∧ KLWork ∧ RenyiWork

end GaussianTilts.Paper.Prox
end

open MeasureTheory ProbabilityTheory Real Filter Set Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Paper.RAM



/-!
An indexed finite-word machine. A program is a fixed finite term. It
has no host-language functions, advice strings or real-valued instructions.
A word or address has w bits. Arithmetic is unsigned, with truncation at
zero for subtraction and reduction modulo 2^w on overflow. A random read
uses a fresh word, equivalent to w independent bits. The table is read
only by the ask instruction, once per execution of that instruction.

Costs include the expression sizes, data and address widths, the d-word
I/O transfers, control tests and the final output. The charge per visited
command uses the size of the entire fixed program as an upper bound on
the number of primitive word operations. We allow cubic bit work in w+1
per word operation, including indexed access and long division.
-/

abbrev Reg (w : ℕ) := Fin (2^w)
abbrev Store (w : ℕ) := Reg w → Reg w
abbrev Tape (w : ℕ) := Reg w → Reg w

def word (w n : ℕ) : Reg w :=
  ⟨n % (2^w),Nat.mod_lt _ (by positivity)⟩

def uniform (w : ℕ) : Measure (Reg w) :=
  (↑(2^w : ℕ) : ℝ≥0∞)⁻¹ • Measure.count

def tapeLaw (w : ℕ) : Measure (Tape w) := Measure.pi (fun _ => uniform w)

inductive Op
  | add | sub | mul | div | rem | lt

def Op.calc (o : Op) (a b : ℕ) : ℕ :=
  match o with
  | .add => a+b
  | .sub => a-b
  | .mul => a*b
  | .div => a/b
  | .rem => a%b
  | .lt => if a < b then 1 else 0

inductive Expr
  | lit (n : ℕ)
  | get (i : Expr)
  | bin (op : Op) (x y : Expr)

inductive Cmd
  | skip
  | put (i x : Expr)
  | draw (i : Expr)
  | ask (base dst : Expr)
  | emit (base : Expr)
  | seq (a b : Cmd)
  | branch (test : Expr) (a b : Cmd)
  | loop (test : Expr) (body : Cmd)

def Expr.weight : Expr → ℕ
  | .lit n => n.log2+1
  | .get i => i.weight+1
  | .bin _ x y => x.weight+y.weight+1

def Cmd.weight : Cmd → ℕ
  | .skip => 1
  | .put i x | .ask i x => i.weight+x.weight+1
  | .draw i | .emit i => i.weight+1
  | .seq a b => a.weight+b.weight+1
  | .branch e a b => e.weight+a.weight+b.weight+1
  | .loop e a => e.weight+a.weight+1

variable {w d M N : ℕ}

def Expr.eval (σ : Store w) : Expr → Reg w
  | .lit n => word w n
  | .get i => σ (i.eval σ)
  | .bin o x y => word w (o.calc (x.eval σ).val (y.eval σ).val)

/-- Counters here are for accounting and the clock limit. Only the
indexed store is accessible to the program. -/
structure State (w : ℕ) where
  store : Store w
  ticks : ℕ
  queries : ℕ
  result : Option (Reg w)

def start (w d B t b : ℕ) : State w where
  store i := word w (match i.val with
    | 0 => d
    | 1 => B
    | 2 => t
    | 3 => b
    | 4 => w
    | _ => 0)
  ticks := 0
  queries := 0
  result := none

def State.read (s : State w) (d M : ℕ) (a : Reg w) : CodePoint d M :=
  fun i => ⟨(s.store (word w (a.val+i.val))).val % (2*M+1),Nat.mod_lt _ (by omega)⟩

def State.write (s : State w) (i x : Reg w) : State w :=
  {s with store := Function.update s.store i x}

def State.take (s : State w) (base dst : Expr) (v : CodePoint d M → Code N) : State w :=
  let x := s.read d M (base.eval s.store)
  {s.write (dst.eval s.store) (word w (v x).val) with queries := s.queries+1}

/-- One tick pays for one visited command. Each loop test is a new visit.
The depth parameter is initialized to the global clock limit. -/
def run (v : CodePoint d M → Code N) (z : Tape w) : ℕ → Cmd → State w → State w
  | 0, _, s => s
  | fuel+1, p, s =>
    if s.result.isSome ∨ 2^w ≤ s.ticks then s else
    let a := {s with ticks := s.ticks+1}
    match p with
    | .skip => a
    | .put i x => a.write (i.eval s.store) (x.eval s.store)
    | .draw i => a.write (i.eval s.store) (z (word w s.ticks))
    | .ask i j => a.take i j v
    | .emit i => {a with result := some (i.eval s.store)}
    | .seq p q => run v z fuel q (run v z fuel p a)
    | .branch e p q =>
      run v z fuel (if (e.eval s.store).val = 0 then q else p) a
    | .loop e p =>
      if (e.eval s.store).val = 0 then a else
        run v z fuel (.loop e p) (run v z fuel p a)

def State.out (s : State w) (d J : ℕ) : CodePoint d J :=
  match s.result with
  | some i => s.read d J i
  | none => fun _ => ⟨J,by omega⟩

def bitCharge (p : Cmd) (d : ℕ) (s : State w) :=
  (s.ticks+1)*(p.weight+1)*(d+1)*(w+1)^3

end GaussianTilts.Paper.RAM
end

open MeasureTheory ProbabilityTheory Real Filter Set Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Paper.RAM



/-! The accuracy input t requests total variation at most 2⁻ᵗ. The
machine parameters c and k are fixed for the chosen moment order. No
per-instance information is stored in the choice of format or code. -/

structure Layout where
  c : ℕ
  k : ℕ
  d : ℕ
  B : ℕ
  t : ℕ
  b : ℕ

namespace Layout
variable (G : Layout)
def valid := 0 < G.d ∧ 1 ≤ G.B ∧ 1 ≤ G.t
def ε := 1/(2:ℝ)^G.t
def digits := 1 + Nat.log 2 G.d + Nat.log 2 G.B + G.t
def precision := G.c * G.digits
def radius := G.d + G.B + 1 + 2^(G.t+4)
def M := G.radius * 2^G.precision
def N := (2+G.B*G.d*G.radius) * 2^G.precision
def J := (G.radius+1)*2^G.b
def external := G.precision + 16*G.digits
def budget := 1 + G.B + Nat.log 2 G.d + G.t + G.b
def width := G.external + (G.k+1)*G.budget

abbrev Table := CodePoint G.d G.M → Code G.N

def execute (p : Cmd) (v : G.Table) (z : Tape G.width) :=
  run v z (2^G.width) p (start G.width G.d G.B G.t G.b)

def report (p : Cmd) (v : G.Table) (z : Tape G.width) :=
  decodePoint G.b ((G.execute p v z).out G.d G.J)

def qWork (p : Cmd) (v : G.Table) (r : ℝ) :=
  work (tapeLaw G.width) (fun z => (G.execute p v z).queries) r

def bitWork (p : Cmd) (v : G.Table) (r : ℝ) :=
  work (tapeLaw G.width) (fun z => bitCharge p G.d (G.execute p v z)) r

def Accurate (p : Cmd) (v : G.Table) (f : E G.d → ℝ) : Prop :=
  ∀ R : Fin G.d → ℝ → ℝ, (∀ i, Nearest G.b (R i)) →
    roundedTV R G.ε f ((tapeLaw G.width).map (G.report p v))

def Bound (p : Cmd) (r D : ℝ) (a : ℕ) : Prop :=
  p.weight ≤ G.width ∧
  (∀ v : G.Table, ∀ z : Tape G.width,
    ((G.execute p v z).queries:ℝ) ≤ D * wordScale G.B * (1/G.ε)^(1/r)) ∧
  ∀ f : E G.d → ℝ, Lip (√(G.B:ℝ)) f → |f 0| ≤ 1 →
  ∀ v : G.Table, FitsTable G.precision f v →
    G.Accurate p v f ∧ G.qWork p v r ≤ ENNReal.ofReal (D * wordScale G.B) ∧
    G.bitWork p v r ≤ ENNReal.ofReal (D * wordScale G.B * (1+G.d+G.width:ℝ)^a)

end Layout

/-- The uniform finite arithmetic target. A program and all constants
are chosen before the input size, error, output precision or table. -/
def UniformBits : Prop :=
  ∀ r : ℝ, 1 ≤ r →
    ∃ (p : Cmd) (c k a : ℕ) (D : ℝ), 0 < D ∧ 0 < c ∧
      ∀ d B t b : ℕ, let G : Layout := ⟨c,k,d,B,t,b⟩
      G.valid → G.Bound p r D a

end GaussianTilts.Paper.RAM
end

open Set
noncomputable section
namespace GaussianTilts.Paper.Signs

open scoped BigOperators

/-! Sampling orientations for a block of m pairs. The inputs are integer
numerators of dyadic differences. A row holds the moments of orders zero
through p. The table is filled once from right to left. Choosing the
orientations reads successive rows from left to right. -/

abbrev Row (p : ℕ) := Fin (p+1) → ℤ
abbrev Table (p m : ℕ) := Fin (m+1) → Row p
abbrev Vector (α : Type) (m : ℕ) := Fin m → α

variable {m p : ℕ}

def index (q : Fin (p+1)) (i : ℕ) : Fin (p+1) :=
  ⟨q.val-i,lt_of_le_of_lt (Nat.sub_le _ _) q.isLt⟩

def shift (a : ℤ) (R : Row p) (q : Fin (p+1)) :=
  ∑ i ∈ Finset.range (q.val+1), a^i * R (index q i) * (q.val.choose i:ℤ)

def next (a : ℤ) (R : Row p) : Row p := fun q =>
  ∑ i ∈ Finset.range (q.val+1),
    if i % 2 = 0 then a^i * R (index q i) * (q.val.choose i:ℤ) else 0

def rows (p : ℕ) : {m : ℕ} → Vector ℤ m → Table p m
  | 0, _ => fun _ q => if q.val = 0 then 1 else 0
  | m+1, d =>
    let t := rows p (m := m) (Fin.tail d)
    Fin.cons (next (d 0) (t 0)) t

def mass (B a : ℤ) (R : Row p) : ℤ := B + shift a R (Fin.last p)

def addSign (b : Bool) (x a : ℤ) := if b then x-a else x+a

def cutoff (w : ℕ) (B x a : ℤ) (R : Row p) :=
  let t := (mass B (x-a) R).toNat
  let f := (mass B (x+a) R).toNat
  2^w * t / (t+f)

def draw (w : ℕ) (B : ℤ) : {m : ℕ} → Vector ℤ m → Table p m →
    ℤ → Vector (Fin (2^w)) m → Vector Bool m
  | 0, _, _, _, _ => Fin.elim0
  | m+1, d, t, x, u =>
    let b := decide ((u 0).val < cutoff w B x (d 0) (t (Fin.succ 0)))
    Fin.cons b (draw w B (m := m) (Fin.tail d) (Fin.tail t)
      (addSign b x (d 0)) (Fin.tail u))

def simulate (k w H : ℕ) (d : Vector ℤ m) :=
  draw w ((m:ℤ)^k * (H:ℤ)^(2*k)) d (rows (2*k) d) 0

def signedSum (d : Vector ℝ m) (σ : Vector Bool m) :=
  ∑ i, if σ i then -(d i) else d i

def weight (k : ℕ) (d : Vector ℝ m) (σ : Vector Bool m) :=
  (signedSum d σ / m)^(2*k) + ((m:ℝ)^k)⁻¹

def desired (k : ℕ) (d : Vector ℝ m) (v : Vector Bool m → ℝ) :=
  (𝔼 σ, weight k d σ * v σ) / (𝔼 σ, weight k d σ)

/-- A finite independent word at each pair, with integer arithmetic throughout.
The input differences have common positive denominator H. -/
def WordLaw : Prop :=
  ∀ m k w H : ℕ, 0 < m → 0 < H → ∀ (d : Vector ℤ m) (v : Vector Bool m → ℝ),
    (∀ σ, v σ ∈ Icc (0:ℝ) 1) →
      |(𝔼 u, v (simulate k w H d u)) - desired k (fun i => (d i:ℝ)/H) v| ≤
        m / (2:ℝ)^w

end GaussianTilts.Paper.Signs
end

open Set
noncomputable section
namespace GaussianTilts.Paper.Signs

open scoped BigOperators

/-- Perturbing each score difference by at most e, then using a single
w-bit word for each of the m pairs. This bounds every event simultaneously
by testing against functions with values in [0,1]. -/
def StableLaw : Prop :=
  ∀ m k w H : ℕ, 0 < m → 0 < H →
    ∀ (d : Vector ℤ m) (x : Vector ℝ m) (A e : ℝ), 0 ≤ e →
    (∀ i, |(d i:ℝ)/H - x i| ≤ e) → (∀ i, |x i| ≤ A) →
    ∀ (v : Vector Bool m → ℝ), (∀ σ, v σ ∈ Icc (0:ℝ) 1) →
      |(𝔼 u, v (simulate k w H d u)) - desired k x v| ≤
        m/(2:ℝ)^w + (e*(2*k:ℕ)*(A+e)^(2*k-1))*(m:ℝ)^k

/-- Suffix-table entries are bounded independently of the number of
possible orientations. The bound also applies to order zero. -/
def RowBound : Prop :=
  ∀ m p D : ℕ, ∀ d : Vector ℤ m, (∀ i, |d i| ≤ (D:ℤ)) →
    ∀ (i : Fin (m+1)) (q : Fin (p+1)),
      |rows p d i q| ≤ (((m-i.val:ℕ):ℤ)*D)^q.val

end GaussianTilts.Paper.Signs
end

open Set
noncomputable section
namespace GaussianTilts.Paper.Signs.Code

open scoped BigOperators
open RAM

/-! A fixed two-pass word program. All signed polynomial operations
are in the residue ring of the word size. Only the probability
division and the addresses require unsigned magnitude bounds.

Locations 5 through 10 store the length, the number of values of a
random digit, the regularizer, the cursor, the prefix and one random
word. A block beginning at 16 stores each signed difference and its
negative, the chosen bit and a row of p+1 moments. -/

def address (p i j : ℕ) := 16 + i*(p+4) + j

abbrev load (i : ℕ) : Expr := .get (.lit i)
abbrev plus (a b : Expr) : Expr := .bin .add a b
abbrev times (a b : Expr) : Expr := .bin .mul a b
abbrev cursor := load 8
abbrev successor := plus cursor (.lit 1)

def addressExpr (p : ℕ) (i : Expr) (j : ℕ) : Expr :=
  plus (plus (.lit 16) (times i (.lit (p+4)))) (.lit j)

def get (p j : ℕ) : Expr := .get (addressExpr p cursor j)
def entry (p j : ℕ) : Expr := .get (addressExpr p successor (3+j))

def power (x : Expr) : ℕ → Expr
  | 0 => .lit 1
  | n+1 => times (power x n) x

def sumCode (f : ℕ → Expr) : ℕ → Expr
  | 0 => .lit 0
  | n+1 => plus (sumCode f n) (f n)

def term (p q : ℕ) (x : Expr) (i : ℕ) : Expr :=
  times (times (power x i) (entry p (q-i))) (.lit (q.choose i))

def update (p q : ℕ) : Expr :=
  sumCode (fun i => if i%2 = 0 then term p q (get p 0) i else .lit 0) (q+1)

def base (q : ℕ) : Expr := .lit (if q = 0 then 1 else 0)

def writeRows (p : ℕ) (f : ℕ → Expr) : ℕ → Cmd
  | 0 => .skip
  | n+1 => .seq (writeRows p f n) (.put (addressExpr p cursor (3+n)) (f n))

def backStep (p : ℕ) : Cmd :=
  .seq (.put (.lit 8) (.bin .sub cursor (.lit 1))) (writeRows p (update p) (p+1))

def backward (p : ℕ) : Cmd :=
  .seq (.put (.lit 8) (load 5))
    (.seq (writeRows p base (p+1)) (.loop cursor (backStep p)))

def move (p j : ℕ) := plus (load 9) (get p j)
def price (p j : ℕ) := plus (load 7) (sumCode (term p p (move p j)) (p+1))

def thresholdExpr (p : ℕ) : Expr :=
  .bin .div (times (load 6) (price p 1)) (plus (price p 1) (price p 0))

def pick (p : ℕ) : Expr := .bin .lt (.bin .rem (load 10) (load 6)) (thresholdExpr p)

def forwardStep (p : ℕ) : Cmd :=
  .seq (.draw (.lit 10))
    (.seq (.put (addressExpr p cursor 2) (pick p))
      (.seq (.branch (get p 2) (.put (.lit 9) (move p 1)) (.put (.lit 9) (move p 0)))
        (.put (.lit 8) successor)))

def test : Expr := .bin .lt cursor (load 5)

def forward (p : ℕ) : Cmd :=
  .seq (.put (.lit 9) (.lit 0)) (.loop test (forwardStep p))

def code (k : ℕ) : Cmd := .seq (backward (2*k)) (forward (2*k))

def backTicks (p m : ℕ) := 2*p+7 + m*(2*p+6)
def ticks (k m : ℕ) := backTicks (2*k) m + 9*m+4

def digit {w : ℕ} (r : ℕ) (a : Reg w) : Fin (2^r) :=
  ⟨a.val % (2^r), Nat.mod_lt _ (by positivity)⟩

def stream {w : ℕ} (k m r t : ℕ) (z : Tape w) : Vector (Fin (2^r)) m :=
  fun i => digit r (z (word w (t+backTicks (2*k) m+5+9*i.val)))

def stored {w : ℕ} (σ : Store w) (i : ℕ) := (σ (word w i)).val

def residue {w : ℕ} (σ : Store w) (i : ℕ) (a : ℤ) :=
  (stored σ i : ZMod (2^w)) = (a : ZMod (2^w))

def inputs {w m : ℕ} (k r H : ℕ) (d : Vector ℤ m) (σ : Store w) :=
  stored σ 5 = m ∧ stored σ 6 = 2^r ∧
    residue σ 7 ((m:ℤ)^k * (H:ℤ)^(2*k)) ∧
    ∀ i, residue σ (address (2*k) i.val 0) (d i) ∧
      residue σ (address (2*k) i.val 1) (-(d i))

def outputs {w : ℕ} (k m : ℕ) (τ : Store w) : Vector Bool m :=
  fun i => decide (stored τ (address (2*k) i.val 2) ≠ 0)

/-- Each fixed degree has one program, independent of the vector length
and word size. It uses a linear number of instructions, reads no entries
of the external oracle and matches the finite sampler on every tape. -/
def ExecutionClaim : Prop :=
  ∀ (w m r k H D t : ℕ), 0 < m → 0 < H →
    16+(m+1)*(2*k+4) ≤ 2^w →
    (2^r+2)*(m^k*H^(2*k)+(m*D)^(2*k)) < 2^w →
    t + ticks k m ≤ 2^w →
    ∀ (d : Vector ℤ m), (∀ i, |d i| ≤ (D:ℤ)) →
    ∀ (σ : Store w), inputs k r H d σ →
    ∀ (z : Tape w), ∃ τ : Store w,
      outputs k m τ = simulate k r H d (stream k m r t z) ∧
      ∀ (l M N : ℕ) (v : CodePoint l M → Code N) (q fuel : ℕ), ticks k m ≤ fuel →
        run v z fuel (code k) ⟨σ,t,q,none⟩ = ⟨τ,t+ticks k m,q,none⟩

end GaussianTilts.Paper.Signs.Code
end

open Set
noncomputable section
namespace GaussianTilts.Paper.Signs.Code

open scoped BigOperators
open RAM

open MeasureTheory

/-- The output of the register program on a uniform word tape has the
target orientation law up to the displayed two error terms. -/
def TapeClaim : Prop :=
  ∀ (w m r k H D t : ℕ), 0 < m → 0 < H → r ≤ w →
    16+(m+1)*(2*k+4) ≤ 2^w →
    (2^r+2)*(m^k*H^(2*k)+(m*D)^(2*k)) < 2^w →
    t + ticks k m ≤ 2^w →
    ∀ d : Vector ℤ m, (∀ i, |d i| ≤ (D:ℤ)) →
    ∀ (σ : Store w), inputs k r H d σ →
    ∀ (l M N : ℕ) (oracle : CodePoint l M → Code N) (q : ℕ)
      (x : Vector ℝ m) (A e : ℝ), 0 ≤ e →
    (∀ i, |(d i:ℝ)/H - x i| ≤ e) → (∀ i, |x i| ≤ A) →
    ∀ (v : Vector Bool m → ℝ), (∀ s, v s ∈ Icc (0:ℝ) 1) →
      |(∫ z, v (outputs k m (run oracle z (ticks k m) (code k) ⟨σ,t,q,none⟩).store)
        ∂tapeLaw w) - desired k x v| ≤
        m/(2:ℝ)^r + (e*(2*k:ℕ)*(A+e)^(2*k-1))*(m:ℝ)^k

end GaussianTilts.Paper.Signs.Code
end
