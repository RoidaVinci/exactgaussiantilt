module

public import GaussianTilts
public import GaussianTilts.BalancedNumbers
public import GaussianTilts.FreshProof
public import GaussianTilts.JointTheorem29
public import GaussianTilts.LatencyTheorem3
public import GaussianTilts.MissConsequences
public import GaussianTilts.MissWordResults
public import GaussianTilts.OrderProof
public import GaussianTilts.ProxCorollary
public import GaussianTilts.SignsAllocation
public import GaussianTilts.SignsTape

public section

/-! The Dimension-Free Query Complexity of Exact Gaussian Tilting

Each declaration below implements the matching proposition in the independent challenge. -/

namespace GaussianTilts.Certificate
open GaussianTilts.Paper

/-- Theorem 1 (Section 1.1, p. 2). -/
theorem theorem1 : OrderClaim := GaussianTilts.Paper.order

/-- Theorem 2 (Section 1.1, p. 2). -/
theorem theorem2 : Balanced.Ehrhard → Balanced.Pinelis → Balanced.Caffarelli → Balanced.Gross → Balanced.Wrapper.Explicit := GaussianTilts.Paper.Balanced.Wrapper.theorem2

/-- Theorem 3 (Section 1.1, p. 2). -/
theorem theorem3 : BudgetClaim := GaussianTilts.Paper.theorem3

/-- Proposition 4 (Section 2.2, p. 4). -/
theorem proposition4 : MixtureClaim := GaussianTilts.Paper.mixture_estimate

/-- Theorem 5 (Appendix A, p. 10). -/
theorem theorem5 : Robust := GaussianTilts.Paper.theorem2

/-- Proposition 6 (Appendix B, p. 10). -/
theorem proposition6 : CapClaim := GaussianTilts.Paper.proposition3

/-- Lemma 7 (Appendix B.1, p. 11). -/
theorem lemma7 : OrthantClaim := GaussianTilts.Paper.orthant

/-- Corollary 8 (Appendix B.1, p. 12). -/
theorem corollary8 : LeadingClaim := GaussianTilts.Paper.leadingConstant

/-- Lemma 9 (Appendix C, p. 12). -/
theorem lemma9 : AllocationClaim := GaussianTilts.Paper.lemma4

/-- Lemma 10 (Appendix D, p. 14). -/
theorem lemma10 : LocalClaim := GaussianTilts.Paper.lemma5

/-- Corollary 11 (Appendix D, p. 17). -/
theorem corollary11 : UnitClaim := GaussianTilts.Paper.corollary6

/-- Theorem 12 (Appendix E, p. 17). -/
theorem theorem12 : TransportClaim := GaussianTilts.Paper.theorem7

/-- Proposition 13 (Appendix F, p. 18). -/
theorem proposition13 : PilotClaim := GaussianTilts.Paper.proposition8

/-- Lemma 14 (Appendix G.2, p. 21). -/
theorem lemma14 : StepClaim := GaussianTilts.Paper.lemma9

/-- Corollary 15 (Appendix I.1, p. 24). -/
theorem corollary15 : RoundingClaim := GaussianTilts.Paper.corollary10

/-- Proposition 16 (Appendix I.2, p. 24). -/
theorem proposition16 : FreshClaim := GaussianTilts.Paper.fresh

/-- Lemma 18 (Appendix J.2, p. 30). -/
theorem lemma18 : Balanced.DyadicEnvelope := GaussianTilts.Paper.Balanced.lemma18

/-- Lemma 19 (Appendix K.2, p. 32). -/
theorem lemma19 : Balanced.SignLikelihood := GaussianTilts.Paper.Balanced.lemma19

/-- Proposition 20 (Appendix K.3, p. 32). -/
theorem proposition20 : Balanced.Arc.RecordClaim Balanced.Arc.original := GaussianTilts.Paper.Balanced.Arc.proposition20

/-- Theorem 21 (Appendix L, p. 34). -/
theorem theorem21 : Balanced.Ehrhard → Balanced.Caffarelli → Balanced.Gross → Balanced.Comparison := GaussianTilts.Paper.Balanced.theorem21

/-- Lemma 22 (Appendix N.1, p. 39). -/
theorem lemma22 : Balanced.EarlyRejection := GaussianTilts.Paper.Balanced.lemma22

/-- Lemma 23 (Appendix N.2, p. 39). -/
theorem lemma23 : Balanced.Pinelis → Balanced.SharperSign := GaussianTilts.Paper.Balanced.lemma23

/-- Theorem 24 (Appendix O.1, p. 43). -/
theorem theorem24 : Hard.ProjectionLower := GaussianTilts.Paper.Hard.theorem24

/-- Corollary 25 (Appendix O.1, p. 44). -/
theorem corollary25 : Hard.ExactTailLower := GaussianTilts.Paper.Hard.corollary25

/-- Proposition 26 (Appendix P, p. 44). -/
theorem proposition26 : SearchClaim := GaussianTilts.Paper.proposition26

/-- Lemma 27 (Appendix Q, p. 47). -/
theorem lemma27 : CoinClaim := GaussianTilts.Paper.lemma27

/-- Proposition 28 (Appendix R, p. 48). -/
theorem proposition28 : CorrectionClaim := GaussianTilts.Paper.proposition28

/-- Theorem 29 (Appendix T, p. 50). -/
theorem theorem29 : JointClaim := GaussianTilts.Paper.theorem29

/-- Proposition 30 (Appendix U, p. 52). -/
theorem proposition30 : RoundedCostClaim := GaussianTilts.Paper.roundedCost

/-- Proposition 31 (Appendix U, p. 53). -/
theorem proposition31 : ExternalPrecisionClaim := GaussianTilts.Paper.externalPrecision

/-- Appendix H.2. Conditional cost comparison under a change of measure. -/
theorem conditionalWork : BridgeClaim := GaussianTilts.Paper.lemma11

/-- Appendix F. Minimax cost of log-normalizer estimation. -/
theorem estimation : EstimationClaim := GaussianTilts.Paper.estimation

/-- Appendix G.2. The reverse step includes the probability of failure. -/
theorem reverseStep : ReverseClaim := GaussianTilts.Paper.reverse

/-- Section 1.1. Adaptive scalar queries and finite transcripts. -/
theorem oracleModel : ModelClaim := GaussianTilts.Paper.model

/-- Section 1.1. Reduction to a standard probability space. -/
theorem arbitrarySeed : SeedClaim := GaussianTilts.Paper.seed

/-- Appendix I.1. Integer representation of the oracle replies. -/
theorem integerGrid : IntegerGridClaim := GaussianTilts.Paper.integerGrid

/-- Appendix I.4. Reward tilts of a measurable Gaussian generator. -/
theorem pushforward : PushforwardClaim := GaussianTilts.Paper.pushforward

/-- Appendix K.2. The balanced sign polynomial. -/
theorem balancePolynomial : Balanced.BalancedPolynomial := GaussianTilts.Paper.Balanced.balance_polynomial

/-- Appendix K.2. Exponential moments of the sign correlation. -/
theorem signMGF : Balanced.BalancedMGF := GaussianTilts.Paper.Balanced.sign_mgf

/-- Appendix T.2. Lower bounds with varying accuracy and Lipschitz parameter. -/
theorem jointLower : JointLowerClaim := GaussianTilts.Paper.jointLower

/-- Appendix O.1. Lower bound on the deterministic budget. -/
theorem capLower : Hard.LowerCap := GaussianTilts.Paper.Hard.cap_lower

/-- Appendix I.3. External word sizes and query bounds with unrestricted internal computation. -/
theorem externalWord : ExternalWordClaim := GaussianTilts.Paper.externalWord

/-- Appendices K and N. Perturbation scales for both schedules. -/
theorem probeScales : Balanced.Arc.ScaleClaim Balanced.Arc.original ∧ Balanced.Arc.ScaleClaim Balanced.Arc.fast := GaussianTilts.Paper.Balanced.Arc.scales

/-- Appendix U. Query order after rounding. -/
theorem roundedOrder : RoundedOrderClaim := GaussianTilts.Paper.roundedOrder

/-- Appendix U. External precision under a fixed decoding rule. -/
theorem wordLower : WordLowerClaim := GaussianTilts.Paper.wordLower

/-- Appendix N.3. Conditional forward bound for the 48-column schedule. -/
theorem fastForward : Balanced.Ehrhard → Balanced.Pinelis → Balanced.Arc.RecordClaim Balanced.Arc.fast := GaussianTilts.Paper.Balanced.Arc.fast_forward

/-- Theorem 2. An alternative allocation schedule gives a mean of at most 162.72. -/
theorem unitNumerical : Balanced.Ehrhard → Balanced.Pinelis → Balanced.Caffarelli → Balanced.Gross → Prox.UnitNumerical := GaussianTilts.Paper.Balanced.Wrapper.unit_16272

/-- Corollary 11. A dimension-independent second moment at unit scale. -/
theorem unitSecond : Prox.FiniteSecond := GaussianTilts.Paper.Prox.finite_second

/-- Appendix I.3. Accuracy of the integer orientation law. -/
theorem integerSigns : Signs.WordLaw := GaussianTilts.Paper.Signs.word_law

/-- Appendix I.3. Stability under perturbations of the pair differences. -/
theorem stableSigns : Signs.StableLaw := GaussianTilts.Paper.Signs.stable_law

/-- Appendix I.3. Bounds on the suffix moment table. -/
theorem suffixBound : Signs.RowBound := GaussianTilts.Paper.Signs.row_bound

/-- Appendix I.3. Execution of the two-pass orientation program. -/
theorem signProgram : Signs.Code.ExecutionClaim := GaussianTilts.Paper.Signs.Code.execution

/-- Appendix I.3. Orientation error for the program on a uniform tape. -/
theorem signTape : Signs.Code.TapeClaim := GaussianTilts.Paper.Signs.Code.tape_claim

/-- Appendix V, p. 54. Gaussian augmentation and the endpoint law. -/
theorem proximalKernel : Prox.KernelClaim := GaussianTilts.Paper.Prox.kernel

/-- Appendix V, p. 54. Exact paths with dimension-independent expected cost per transition. -/
theorem proximalFinite : Prox.FiniteSimulation := GaussianTilts.Paper.Prox.finite_path

/-- Appendix V, p. 54. Exact paths with fewer than 164 expected queries per transition. -/
theorem proximalSimulation : Balanced.Ehrhard → Balanced.Pinelis → Balanced.Caffarelli → Balanced.Gross → Prox.Simulation := GaussianTilts.Paper.Prox.explicit_simulation

/-- Appendix V, p. 54. Stationarity, reversibility, positivity and both bounds on the spectral gap. -/
theorem proximalGap : Prox.GapClaim := GaussianTilts.Paper.Prox.spectral_gap

/-- Appendix V, p. 54. Bounds on the inverse gap for an optimal positive Poincaré constant. -/
theorem proximalRelaxation : Prox.Relaxation := GaussianTilts.Paper.Prox.relaxation

/-- Appendix V, p. 54. Contraction of the chi-squared divergence. -/
theorem proximalChi : Prox.ChiClaim := GaussianTilts.Paper.Prox.chi_contraction

/-- Appendix V, p. 54. Convex potentials and the relative entropy bound. -/
theorem proximalKL : Prox.ConvexStep → Prox.KLClaim := GaussianTilts.Paper.Prox.kl

/-- Appendix V, p. 54. The combined corollary, including KL and Rényi query bounds. -/
theorem proximalCorollary : Balanced.Ehrhard → Balanced.Pinelis → Balanced.Caffarelli → Balanced.Gross → Prox.ConvexStep → Prox.RenyiDecay → Prox.Corollary := GaussianTilts.Paper.Prox.corollary

end GaussianTilts.Certificate
