module

public import GaussianTilts.Normal

@[expose] public section

noncomputable section
namespace GaussianTilts.Fixed

/-- Two-sided tail bound for the radius with a buffer of 12L. -/
def err (L : ℝ) := 2 * Real.exp (-(4*L)^2/2)

/-- A lower bound for the normalizer of the truncated cap potential. -/
def mass (L h : ℝ) :=
  capZ L h - err L * Real.exp (L*(3*L)) - Real.exp (-(L*(3*L))) * capZ (2*L) h

end GaussianTilts.Fixed
