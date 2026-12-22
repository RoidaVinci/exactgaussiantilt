module

public import GaussianTilts.PaperReverseProofMixed
public import GaussianTilts.PaperReverseProofPilots

@[expose] public section

namespace GaussianTilts.Paper

/-- The complete one-trial identity and the pair of independent
normalizer estimates used in its Gaussian application. -/
theorem reverse : ReverseClaim := by
  refine ⟨?_,Reverse.pilots⟩
  intro d m n K U Ω _ _ p μ _ F s Q _ hp hF hs h₀ hK hQ
  exact Reverse.mixed hp hF hs h₀ hK hQ m n

end GaussianTilts.Paper
