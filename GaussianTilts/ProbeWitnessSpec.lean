module

public import GaussianTilts.Additional

@[expose] public section

/-! First paid Gaussian block of the unit-scale sampler. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal
noncomputable section
namespace GaussianTilts.Paper.Balanced.Wrapper

open Arc

variable {d : ℕ}

/-- The tag of a column request is its level. A pool query or a report has no tag. -/
def probeTag : Query d ⊕ E d → Option ℕ :=
  Sum.elim (Sum.elim (fun _ => none) (fun p => some p.1)) (fun _ => none)

/-- This event is observable before any oracle reply is received. -/
def startsAt (A : Algorithm (Query d) (E d)) (i : ℕ) : Set A.Ω :=
  {t | probeTag (A.action 0 (t,fun _ => 0)) = some i}

/-- Each level can occur as the first paid block. Conditional on its level,
the entire matrix of perturbations is standard Gaussian and independent of
the common centre. Every possible reply history leads to the same requests
through the end of this block, including on trials that later fail. -/
def GaussianFirst (A : Algorithm (Query d) (E d)) : Prop :=
  ∀ i : ℕ, MeasurableSet (startsAt A i) ∧ 0 < A.μ (startsAt A i) ∧
    ∃ (ν : Measure (E d)) (W : A.Ω → E d × Columns d (halfCount fast i)),
      IsProbabilityMeasure ν ∧ Measurable W ∧
      (A.μ.restrict (startsAt A i)).map W =
        A.μ (startsAt A i) • ν.prod (stdGaussian (Columns d (halfCount fast i))) ∧
      ∀ᵐ t ∂A.μ, t ∈ startsAt A i → ∀ (j : Fin (size fast i)) (h : Fin j.val → ℝ),
        A.action j.val (t,h) = .inl (.inr (i,(W t).1,(W t).2 j))

/-- The same sampler has the Gaussian first-block law, exact output and
both uniform query bounds. No conditioning on ultimate success is used. -/
def GaussianProbeClaim : Prop :=
  ScaleClaim fast ∧ ∃ C ≥ (0:ℝ), ∀ d : ℕ, 0 < d →
    ∃ A : Algorithm (Query d) (E d), GaussianFirst A ∧
      ∀ f, Lip 1 f → Paid A f 162.72 C

end GaussianTilts.Paper.Balanced.Wrapper
