module

public import GaussianTilts.ProbeTrace

public section

/-! The Dimension-Free Query Complexity of Exact Gaussian Tilting

Theorem 2, p. 2 and Appendices K and N. -/

namespace GaussianTilts.Certificate
open GaussianTilts.Paper

/-- Gaussian sources, projected columns, screening and the ordered queries
of every attempt, with exact output and both uniform cost bounds. -/
theorem gaussianTrace : Balanced.Ehrhard → Balanced.Pinelis → Balanced.Caffarelli → Balanced.Gross → Balanced.Wrapper.Trace.Claim := Balanced.Wrapper.Trace.gaussian_trace

end GaussianTilts.Certificate
