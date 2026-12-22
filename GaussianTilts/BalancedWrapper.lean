module
public import GaussianTilts.Additional
public import GaussianTilts.ProgramBound

@[expose] public section

/-! Internal interface between the column experiment and the block algorithm.
The reverse routine pads the nonconstant terms to mass one by immediate,
zero-query failure. Its success law already enforces a positive residual. -/

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal
noncomputable section
namespace GaussianTilts.Paper.Balanced.Wrapper

abbrev Pool (d : ℕ) := E d × Arc.Anchors d
abbrev poolLaw (d : ℕ) := (stdGaussian (E d)).prod
  (Measure.pi (fun _ : Fin 16 => stdGaussian (E d)))
abbrev Report (d : ℕ) := Unit ⊕ (Pool d × ℝ × ℝ)

variable {d : ℕ}

def H (f : E d → ℝ) (z : Pool d) := Arc.gap f z.1 z.2
def residual (f : E d → ℝ) (z : Pool d) := max (exp (H f z) - exp 4.25) 0
abbrev high (f : E d → ℝ) (z : Pool d) := 4.25 < H f z

/-- The index of a gap is that of the preceding block size. -/
structure Plan where
  a : ℝ
  n : ℕ
  b : ℕ → ℝ
  W : ℕ → ℝ
  pair : ℕ → Bool

namespace Plan

def size (p : Plan) (j : ℕ) := p.n * 2^j
def total (p : Plan) := ∑' j, p.W j
def order (p : Plan) (j : ℕ) : ℕ := if p.pair j then 1 else 4
def gap (p : Plan) (j : ℕ) := p.b (j+1) - p.b j

structure Valid (p : Plan) : Prop where
  n : 0 < p.n
  init : 0 < p.b 0
  thresholds : ∀ j, 0 < p.gap j ∧ p.gap j ≤ p.b j ∧ p.b j < p.a
  limit : ∃ c < p.a, Tendsto p.b atTop (𝓝 c)
  pos : ∀ j, 0 < p.W j
  initPrice : initialPrice p.a (p.b 0) ≤ p.W 0
  nextPrice : ∀ j,
    price p.a (p.b j) (p.gap j) (p.size j) (p.order (j+1)) ≤ p.W (j+1)
  summable : Summable p.W
  second : Summable (fun j => (p.size j:ℝ)^2 * p.W j)

end Plan

/-- A is the charge for the mark including all the screening.
B₁ and B₂ bound the charge of one extra record after the initial
and single-pair tests. B₈ is the unfiltered bound. -/
structure Budget where
  A : ℝ
  B₁ : ℝ
  B₂ : ℝ
  B₈ : ℝ
  C : ℝ
  posA : 0 ≤ A
  posB₁ : 0 ≤ B₁
  posB₂ : 0 ≤ B₂
  posB₈ : 0 ≤ B₈
  posC : 0 ≤ C

def Budget.extra (b : Budget) (p : Plan) (j : ℕ) :=
  if j = 0 then (p.size j:ℝ) * b.B₁ else
    b.B₈ + (p.size j:ℝ) * (if p.pair j then b.B₂ else b.B₈)

def Budget.mean (b : Budget) (p : Plan) :=
  exp 4.25 + 16^2/exp 4.25 + 4.65*p.total + p.total * b.A +
    ∑' j, p.W j * b.extra p j

variable {F R : Type} [MeasurableSpace F] [MeasurableSpace R]

structure Routines (d : ℕ) (F R : Type) [MeasurableSpace F] [MeasurableSpace R] where
  forward : Program (Query d) (Pool d × F) ℝ
  reverse : Program (Query d) R (Report d)

structure Data (d : ℕ) (F R : Type) [MeasurableSpace F] [MeasurableSpace R] where
  S : Pool d → F → ℝ
  c : Pool d → F → ℕ
  hit : R → Report d
  r : R → ℕ
  measurableS : Measurable (Function.uncurry S)
  measurableC : Measurable (Function.uncurry c)
  measurableHit : Measurable hit
  measurableR : Measurable r
  floor : ∀ z t, 4.65 ≤ S z t

def observe (φ : Pool d × ℝ × ℝ → ℝ≥0∞) : Report d → ℝ≥0∞ :=
  Sum.elim (fun _ => 0) φ

structure Implements (D : Routines d F R) (f : E d → ℝ) (M : Data d F R)
    (μ : Measure F) (ν : Measure R) : Prop where
  forward : ∀ z t, D.forward.RunsLE (f ∘ point) (z,t) (M.S z t) (M.c z t)
  reverse : ∀ w, D.reverse.RunsLE (f ∘ point) w (M.hit w) (M.r w)
  integrable : ∀ z, Integrable (M.S z) μ
  logIntegrable : ∀ z, Integrable (fun u => log (M.S z u)) μ
  logLower : ∀ z, high f z → log (residual f z) ≤ ∫ u, log (M.S z u) ∂μ
  law : ∀ φ : Pool d × ℝ × ℝ → ℝ≥0∞, Measurable φ →
    (∫⁻ w, observe φ (M.hit w) ∂ν) =
      ∫⁻ z, if high f z then
        ∫⁻ u, ENNReal.ofReal (M.S z u - 4.65) * φ (z,H f z,M.S z u) ∂μ
      else 0 ∂poolLaw d

namespace Data

variable (M : Data d F R) (f : E d → ℝ) (μ : Measure F) (ν : Measure R)

def markCharge (k : ℕ) :=
  (∫⁻ w, (M.r w : ℝ≥0∞)^k ∂ν) +
    ENNReal.ofReal 4.65 *
      (∫⁻ z, if high f z then ∫⁻ u, (M.c z u : ℝ≥0∞)^k ∂μ else 0 ∂poolLaw d)

def L₁ (a : ℝ) (z : Pool d) :=
  ∫⁻ u, ENNReal.ofReal (M.S z u * markFilter a (residual f z) 0 1 (M.S z u)) ∂μ

def L₂ (a : ℝ) (z : Pool d) :=
  ∫⁻ u, ∫⁻ v, ENNReal.ofReal (residual f z * filterConstant a 2 / 2 *
    (reward a (residual f z) (M.S z u) - reward a (residual f z) (M.S z v))^2) ∂μ ∂μ

def L₈ (z : Pool d) := ∫⁻ u, ENNReal.ofReal (M.S z u) ∂μ

def additional (L : Pool d → ℝ≥0∞) (k : ℕ) :=
  ∫⁻ z, if high f z then L z * (∫⁻ u, (M.c z u : ℝ≥0∞)^k ∂μ) else 0 ∂poolLaw d

structure Within (p : Plan) (b : Budget) : Prop where
  mark : M.markCharge f μ ν 1 ≤ ENNReal.ofReal b.A
  first : M.additional f μ (M.L₁ f μ p.a) 1 ≤ ENNReal.ofReal b.B₁
  paired : M.additional f μ (M.L₂ f μ p.a) 1 ≤ ENNReal.ofReal b.B₂
  full : M.additional f μ (M.L₈ μ) 1 ≤ ENNReal.ofReal b.B₈
  secondMark : M.markCharge f μ ν 2 ≤ ENNReal.ofReal b.C
  secondFull : M.additional f μ (M.L₈ μ) 2 ≤ ENNReal.ofReal b.C

end Data

end GaussianTilts.Paper.Balanced.Wrapper
