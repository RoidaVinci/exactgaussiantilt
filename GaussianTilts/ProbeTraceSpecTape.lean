module

public import GaussianTilts.ProbeWitnessSpec
public import Mathlib.MeasureTheory.Constructions.UnitInterval

@[expose] public section

/-! Independent inputs for a full charged transcript of the unit-scale sampler. -/

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal
noncomputable section
namespace GaussianTilts.Paper.Balanced.Wrapper.Trace

open Arc

set_option synthInstance.maxSize 4096

variable {d : ℕ}

/-- Only the first `count` requests belong to a finite transcript. -/
structure Log (d : ℕ) where
  count : ℕ
  ask : ℕ → Query d

namespace Log

def empty : Log d := ⟨0,fun _ => .inl 0⟩
def single (q : Query d) : Log d := ⟨1,fun _ => q⟩

def append (u v : Log d) : Log d :=
  ⟨u.count + v.count,fun j => if j < u.count then u.ask j else v.ask (j-u.count)⟩

def sequence (init : Log d) (step : ℕ → Log d) : ℕ → Log d
  | 0 => init
  | i+1 => append (sequence init step i) (step i)

def array : (n : ℕ) → (Fin n → Log d) → Log d
  | 0, _ => empty
  | n+1, g => append (g 0) (array n fun i => g i.succ)

def enumerate {ι : Type} [Fintype ι] (g : ι → Log d) :=
  array _ (fun i => g ((Fintype.equivFin ι).symm i))

/-- The same scalar history supplies every request and the final report. -/
def Follows (l : Log d) (A : Algorithm (Query d) (E d)) (f : E d → ℝ)
    (t : A.Ω) (y : E d) (n : ℕ) : Prop :=
  n = l.count ∧
  (∀ i < n, A.action i (t,fun j => f (point (l.ask j.val))) = .inl (l.ask i)) ∧
  A.action n (t,fun j => f (point (l.ask j.val))) = .inr y

end Log

abbrev Index := Option (Fin 16)
abbrev Group (d : ℕ) := Index → E d
abbrev Vectors (d : ℕ) := E d × Anchors d
abbrev Route (d : ℕ) := Fin (intervals d) × Tape fast d
abbrev Stream (d : ℕ) := Fin 16 × Route d
abbrev Scene (d : ℕ) := Vectors d × Stream d
abbrev Matrix (d i : ℕ) := Columns d (halfCount fast i)
abbrev Plain (d : ℕ) := (Group d × unitInterval) × Stream d
abbrev Marked (d i : ℕ) := (Stream d × Vectors d × Matrix d i × E d) × unitInterval
abbrev Reverse (d : ℕ) := Unit ⊕ Σ i : ℕ, Marked d i ⊕ Marked d i
abbrev Entry (d : ℕ) := Plain d ⊕ Reverse d
abbrev Extra (n d j : ℕ) := (Stream d × (Fin (n * 2^j) → Stream d)) × unitInterval × unitInterval
abbrev Board (n d : ℕ) := Σ j : ℕ, Extra n d j
abbrev Trial (n d : ℕ) := Entry d × Board n d

abbrev uniform := (volume : Measure unitInterval)
abbrev vectors (d : ℕ) := (stdGaussian (E d)).prod
  (Measure.pi (fun _ : Fin 16 => stdGaussian (E d)))
abbrev streams (d : ℕ) := (fair (Fin 16)).prod ((fair (Fin (intervals d))).prod (tapeLaw fast d))
abbrev plain (d : ℕ) := ((Measure.pi (fun _ : Index => stdGaussian (E d))).prod uniform).prod
  (streams d)
abbrev marked (d i : ℕ) := ((streams d).prod ((vectors d).prod
  ((stdGaussian (Matrix d i)).prod (stdGaussian (E d))))).prod uniform
abbrev extra (n d j : ℕ) := ((streams d).prod
  (Measure.pi (fun _ : Fin (n * 2^j) => streams d))).prod (uniform.prod uniform)

def put (i : ℕ) (b : Bool) (p : Marked d i) : Reverse d :=
  .inr ⟨i,if b then .inr p else .inl p⟩

def amplitude : ℕ → Bool → ℝ
  | 0, false => 0.878
  | 0, true => 0.0154
  | i+1, _ => Arc.mass fast i

def leaf (d i : ℕ) (b : Bool) := ENNReal.ofReal (amplitude i b) • (marked d i).map (put i b)

def padding := 1 - ∑' i, (ENNReal.ofReal (amplitude i false) + ENNReal.ofReal (amplitude i true))

def reverse (d : ℕ) : Measure (Reverse d) :=
  padding • Measure.dirac (.inl ()) + Measure.sum (fun i => leaf d i false + leaf d i true)

/-- The allocation schedule fixes sizes and weights. Route selection sees
only the 17 scalar replies. The additional-record filter sees the level,
residual, marked score and partner score. -/
structure Rules where
  n : ℕ
  W : ℕ → ℝ
  choose : (Index → ℝ) → unitInterval → Unit ⊕ Index ⊕ Index
  filter : ℕ → ℝ → ℝ → ℝ → ℝ
  sign : (k : ℕ) → ℝ → E (2*k) → unitInterval → Word k

def Rules.Valid (r : Rules) : Prop :=
  0 < r.n ∧ (∀ j, 0 < r.W j) ∧ Summable r.W ∧
    ∀ (k : ℕ) (l : ℝ), Measurable (Function.uncurry (r.sign k l)) ∧
      ∀ (v : E (2*k)) (g : Word k → ℝ≥0∞),
      (∫⁻ u : unitInterval, g (r.sign k l v u)) =
        ∫⁻ ε, ENNReal.ofReal (likelihood ε l v) * g ε ∂fair (Word k)

def Rules.total (r : Rules) := ∑' j, r.W j
def Rules.poolMass (r : Rules) := (exp 4.25 + 16^2 / exp 4.25 + 4.65*r.total) / 17

def entries (r : Rules) (d : ℕ) : Measure (Entry d) :=
  ENNReal.ofReal r.poolMass • (plain d).map Sum.inl + ENNReal.ofReal r.total •
    (reverse d).map Sum.inr

def boards (r : Rules) (d : ℕ) : Measure (Board r.n d) :=
  (ENNReal.ofReal r.total)⁻¹ • Measure.sum (fun j => ENNReal.ofReal (r.W j) •
    (extra r.n d j).map (Sigma.mk j))

/-- The entry and all potential extra records are drawn independently.
The whole sequence of trials is sampled before any oracle interaction. -/
def law (r : Rules) (d : ℕ) : Measure (Trial r.n d) :=
  (ENNReal.ofReal (r.poolMass + r.total))⁻¹ • (entries r d).prod (boards r d)

end GaussianTilts.Paper.Balanced.Wrapper.Trace
