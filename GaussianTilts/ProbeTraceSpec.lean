module

public import GaussianTilts.ProbeTraceSpecTape

@[expose] public section

/-! Ordered scalar calls of the unit-scale construction. -/

open MeasureTheory ProbabilityTheory Real Classical
open scoped ENNReal
noncomputable section
namespace GaussianTilts.Paper.Balanced.Wrapper.Trace

open Arc

set_option synthInstance.maxSize 4096

variable {d : ℕ}

def path (t : Route d) : ℕ → ℕ × E d
  | 0 => (t.1,0)
  | i+1 => (child (path t i).1 (t.2 i).2.1, jitter fast i (path t i).2 (t.2 i).2.2)

def pair (x : Scene d) : Pair d := (x.1.1,x.1.2 x.2.1)
def depth (x : Scene d) := ⌈radius (pair x)⌉₊ + 2

def row (i : ℕ) (z : E d × Matrix d i) : Log d :=
  Log.array (size fast i) fun j => Log.single (.inr (i,z.1,z.2 j))

/-- Projection replaces the balanced component with the velocity at the
current midpoint. The remaining components are unchanged. -/
def panel (x : Scene d) (i : ℕ) :=
  let a := path x.2.2 i
  let D := (x.2.2.2 i).1
  (center (pair x) i a.1 a.2,projected D.1 (tangent (pair x) i a.1) D.2)

def gate (f : E d → ℝ) (x : Scene d) (i : ℕ) : Prop :=
  let a := path x.2.2 i
  let D := (x.2.2.2 i).1
  passes fast (radius (pair x)) i (statistic D.1 (readings fast f (pair x) i a.1 a.2 D))

def reached (f : E d → ℝ) (x : Scene d) (i : ℕ) := ∀ k < i, gate f x k

def stage (f : E d → ℝ) (x : Scene d) (skip : ℕ → Bool) (i : ℕ) : Log d :=
  if reached f x i then (if skip i then .empty else row i (panel x i)) else .empty

def scan (f : E d → ℝ) (x : Scene d) (skip : ℕ → Bool) :=
  Log.sequence .empty (stage f x skip) (depth x)

def forward (f : E d → ℝ) (z : Vectors d) (t : Stream d) := scan f (z,t) (fun _ => false)

def score (f : E d → ℝ) (z : Vectors d) (t : Stream d) :=
  record fast f (pair (z,t)) ⌈radius (pair (z,t))⌉₊ t.2.1 t.2.2

def levelTilt : ℕ → Bool → ℝ
  | 0, false => 2.9
  | 0, true => 6.9
  | _+1, false => 0
  | i+1, true => 1.15 * s fast i

def initial (i : ℕ) (v : Marked d i) :=
  (cos (width d i) • v.1.2.1.1 + (path v.1.1.2 i).2,v.1.2.2.1)

/-- The marked row is paid before selecting the signs. Recover the pool
from the Gaussian position and the velocity selected by these signs. -/
def restore (r : Rules) (f : E d → ℝ) (i : ℕ) (b : Bool) (v : Marked d i) : Scene d :=
  let t := v.1.1
  let z := v.1.2.1
  let V := v.1.2.2.1
  let A := WithLp.toLp 2 (fun j => probe fast f i (initial i v).1 (V j))
  let ε := r.sign (halfCount fast i) (levelTilt i b) A v.2
  let θ := angle d i (path t.2 i).1
  let u := (z.1,velocity ε V)
  let pool := (position u θ, Function.update z.2 t.1 (speed u θ))
  let tape := Function.update t.2.2 i ((ε,projected ε v.1.2.2.2 V),(t.2.2 i).2)
  (pool,t.1,t.2.1,tape)

def anchor (a : Fin 16) (j : ℕ) := Equiv.swap a (15 : Fin 16) ⟨j%16,Nat.mod_lt _ (by decide)⟩

def check (f : E d → ℝ) (x : Scene d) (j : ℕ) : Log d :=
  let used := (Finset.range j).image (anchor x.2.1)
  if (∑ k ∈ used, exp (f (x.1.2 k))) < 16 * exp (f x.1.1 - 4.25) then
    .single (.inl (x.1.2 (anchor x.2.1 j))) else .empty

def screen (f : E d → ℝ) (x : Scene d) :=
  Log.sequence (.single (.inl x.1.1)) (check f x) 16

abbrev Mark (d : ℕ) := Vectors d × ℝ × ℝ
abbrev Signal (d : ℕ) := Unit ⊕ E d ⊕ Mark d

def success (f : E d → ℝ) (x : Scene d) : Signal d :=
  .inr (.inr (x.1,gap f x.1.1 x.1.2,score f x.1 x.2))

def replay (f : E d → ℝ) (i : ℕ) (x : Scene d) :=
  if 4.25 < gap f x.1.1 x.1.2 then scan f x (fun k => decide (k = i)) else .empty

def markedRun (r : Rules) (f : E d → ℝ) (i : ℕ) (b : Bool) (v : Marked d i) :
    Log d × Signal d :=
  let x := restore r f i b v
  (.append (row i (initial i v)) (.append (screen f x) (replay f i x)),
   if 4.25 < gap f x.1.1 x.1.2 ∧ reached f x i then success f x else .inl ())

def place (u : Group d) (a : Index) : Vectors d :=
  (u a,fun j => u (Equiv.swap none a (some j)))

def poolLog (u : Group d) := Log.enumerate fun a => Log.single (.inl (u a))

def plainRun (r : Rules) (f : E d → ℝ) (v : Plain d) : Log d × Signal d :=
  let u := v.1.1
  match r.choose (f ∘ u) v.1.2 with
  | .inl _ => (.append (poolLog u) .empty,.inl ())
  | .inr (.inl a) => (.append (poolLog u) .empty,.inr (.inl (u a)))
  | .inr (.inr a) =>
    let z := place u a
    (.append (poolLog u) (forward f z v.2),success f (z,v.2))

def start (r : Rules) (f : E d → ℝ) : Entry d → Log d × Signal d
  | .inl v => plainRun r f v
  | .inr (.inl _) => (.empty,.inl ())
  | .inr (.inr ⟨i,.inl w⟩) => markedRun r f i false w
  | .inr (.inr ⟨i,.inr w⟩) => markedRun r f i true w

def partner (f : E d → ℝ) (m : Mark d) (j : ℕ) (t : Stream d) : Log d :=
  if j = 0 then .empty else forward f m.1 t

def additional (r : Rules) (f : E d → ℝ) (m : Mark d) (j : ℕ) (u : Extra r.n d j) : Log d :=
  let a := if j = 0 then m.2.2 else score f m.1 u.1.1
  let T := max (exp m.2.1 - exp 4.25) 0
  .append (partner f m j u.1.1) (if (u.2.1:ℝ) ≤ r.filter j T m.2.2 a then
    Log.enumerate (fun i => forward f m.1 (u.1.2 i)) else .empty)

def finish (r : Rules) (f : E d → ℝ) (u : Board r.n d) : Signal d → Log d
  | .inl _ => .empty
  | .inr (.inl _) => .empty
  | .inr (.inr m) => additional r f m u.1 u.2

def trial (r : Rules) (f : E d → ℝ) (v : Trial r.n d) : Log d :=
  let z := start r f v.1
  .append z.1 (finish r f v.2 z.2)

/-- All paid requests, in order, through the final trial. Each run uses
the same decoding of the seed for every admissible input. -/
def Follows (r : Rules) (A : Algorithm (Query d) (E d)) : Prop :=
  ∃ (_ : IsProbabilityMeasure (law r d)) (D : A.Ω → ℕ → Trial r.n d),
    MeasurePreserving D A.μ (Measure.infinitePi (fun _ : ℕ => law r d)) ∧
      ∀ f, Lip 1 f → ∀ᵐ t ∂A.μ, ∃ (k n : ℕ) (y : E d),
        (Log.sequence .empty (fun i => trial r f (D t i)) (k+1)).Follows A f t y n

def Claim : Prop :=
  ScaleClaim fast ∧ ∃ (C : ℝ) (r : Rules), 0 ≤ C ∧ r.Valid ∧ ∀ d : ℕ, 0 < d →
    ∃ A : Algorithm (Query d) (E d), GaussianFirst A ∧ Follows r A ∧
      ∀ f, Lip 1 f → Paid A f 162.72 C

end GaussianTilts.Paper.Balanced.Wrapper.Trace
