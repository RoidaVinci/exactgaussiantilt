# Results and assumptions

This index follows *The Dimension-Free Query Complexity of Exact Gaussian Tilting*. The numbered statements are in [Challenge.lean](Challenge.lean). Their claim types are in [Statements.lean](GaussianTilts/Statements.lean) and [Additional.lean](GaussianTilts/Additional.lean). The [supplementary challenge](GaussianTilts/ConsequencesChallenge.lean) covers the fixed-dimension regime, growing moments and the law of the first Gaussian block.

## Numbered results

| Result | Location | Lean declaration | Claim |
| --- | --- | --- | --- |
| Theorem 1 | Section 1.1, p. 2 | [`theorem1`](Challenge.lean#L16) | Sharp query order, moment and TV comparisons, and the logarithmic limit 1/8 for every fixed tolerance below one. |
| Theorem 2 | Section 1.1, p. 2 | [`theorem2`](Challenge.lean#L19) | **Conditional on `Balanced.Ehrhard`, `Balanced.Pinelis`, `Balanced.Caffarelli` and `Balanced.Gross`**. Exact unit-scale sampler, mean below 164, common finite second moment, and the all-level perturbation scale bounds. See [the scope of the probe statement](#theorem-2). |
| Theorem 3 | Section 1.1, p. 2 | [`theorem3`](Challenge.lean#L22) | A single exact sampler with an exponential query moment at scale exp(C(1+L²)), and sharp logarithmic deterministic budgets at L = 1. |
| Proposition 4 | Section 2.2, p. 4 | [`proposition4`](Challenge.lean#L25) | Simultaneous transport for every nonnegative offset, with the equal-mixture Poincaré bound. |
| Theorem 5 | Appendix A, p. 10 | [`theorem5`](Challenge.lean#L28) | Exact sampling for the observed potential with a pointwise perturbation and a fixed real moment order. |
| Proposition 6 | Appendix B, p. 10 | [`proposition6`](Challenge.lean#L31) | Finite cap bound with the denominator Φ(h) + A and the first lower constant for zero TV. |
| Lemma 7 | Appendix B.1, p. 11 | [`lemma7`](Challenge.lean#L34) | Uniform asymptotic Gaussian orthant comparison, including singular joint laws. |
| Corollary 8 | Appendix B.1, p. 12 | [`corollary8`](Challenge.lean#L37) | Lower bound on the normalized expected query count for every fixed TV tolerance below one, including the strict lower constant 1.0085 for zero TV. |
| Lemma 9 | Appendix C, p. 12 | [`lemma9`](Challenge.lean#L40) | Allocation, including failed attempts and the conditional cost change of measure. |
| Lemma 10 | Appendix D, p. 14 | [`lemma10`](Challenge.lean#L43) | Local forward and reverse routines, latent draws, log and score moments, and query costs. |
| Corollary 11 | Appendix D, p. 17 | [`corollary11`](Challenge.lean#L46) | A bounded moment for budgets at most one. |
| Theorem 12 | Appendix E, p. 17 | [`theorem12`](Challenge.lean#L49) | Mixture transport with measurable perturbations and matching one-dimensional sharpness. |
| Proposition 13 | Appendix F, p. 18 | [`proposition13`](Challenge.lean#L52) | Uniform log-normalizer pilot with the stated accuracy, failure and moment costs. |
| Lemma 14 | Appendix G.2, p. 21 | [`lemma14`](Challenge.lean#L55) | Step estimates and request probabilities under the three laws. |
| Corollary 15 | Appendix I.1, p. 24 | [`corollary15`](Challenge.lean#L58) | Fixed dyadic tables, fractional precision and common output rounding. |
| Proposition 16 | Appendix I.2, p. 24 | [`proposition16`](Challenge.lean#L61) | Independent bounded-error replies, the exact effective target, the additive-noise consequence, and cost including all restarts. |
| Theorem 17 | Appendix I.3, pp. 25–28 | [Partial results only](#theorem-17) | A Lean proof of the full finite arithmetic statement remains open. |
| Lemma 18 | Appendix J.2, p. 30 | [`lemma18`](Challenge.lean#L64) | Dyadic allocation envelope, both schedules, summability through second moments, and eight explicit numerical bounds. |
| Lemma 19 | Appendix K.2, p. 32 | [`lemma19`](Challenge.lean#L67) | Balanced likelihood bound for every positive even number of projected columns. |
| Proposition 20 | Appendix K.3, p. 32 | [`proposition20`](Challenge.lean#L70) | Conditional logarithmic guarantee for the full forward score with the original schedule, for every fixed input and anchor pool. |
| Theorem 21 | Appendix L, p. 34 | [`theorem21`](Challenge.lean#L73) | **Conditional on `Balanced.Ehrhard`, `Balanced.Caffarelli` and `Balanced.Gross`**. Both the Lipschitz and arbitrary gate bounds, with the stated dimension correction. |
| Lemma 22 | Appendix N.1, p. 39 | [`lemma22`](Challenge.lean#L76) | Early rejection for the initial pool and paired levels, the accepted law for each orientation and second-moment cost comparison. |
| Lemma 23 | Appendix N.2, p. 39 | [`lemma23`](Challenge.lean#L79) | **Conditional on `Balanced.Pinelis`**. Concavity, the scalar correction bound and the sharper projected likelihood comparison. |
| Theorem 24 | Appendix O.1, p. 43 | [`theorem24`](Challenge.lean#L82) | Exponential TV obstruction with dimension linear in the cap, for the specified smooth bounded family with the two-sided Hessian bound. |
| Corollary 25 | Appendix O.1, p. 44 | [`corollary25`](Challenge.lean#L85) | Exponential lower bound on the strict tail of any sampler exact on that same family. |
| Proposition 26 | Appendix P, p. 44 | [`proposition26`](Challenge.lean#L88) | Search, finite failure tests and reverse sampling with charged calls, joint law and exponential moments. |
| Lemma 27 | Appendix Q, p. 47 | [`lemma27`](Challenge.lean#L91) | Exact block coin rule, almost sure termination, and deterministic rare-output requirement on long runs. |
| Proposition 28 | Appendix R, p. 48 | [`proposition28`](Challenge.lean#L94) | Bounded, conditionally unbiased reciprocal correction and the integrated exponential cost bound for every admissible search routine. |
| Theorem 29 | Appendix T, p. 50 | [`theorem29`](Challenge.lean#L97) | Deterministic query budget bounds for jointly varying L and error, including both absolute lower constants. |
| Proposition 30 | Appendix U, p. 52 | [`proposition30`](Challenge.lean#L100) | Lower bound after nearest dyadic rounding with measurable tie breaking. The precision and rules can vary by dimension. |
| Proposition 31 | Appendix U, p. 53 | [`proposition31`](Challenge.lean#L103) | Three lower bounds on coordinate alphabets, dyadic precision and reply error. |

## Supporting results

| Paper | Lean declarations | Claim |
| --- | --- | --- |
| Appendix H.2, Appendix F, Appendix G.2 | [`conditionalWork`](Challenge.lean#L106), [`estimation`](Challenge.lean#L109), [`reverseStep`](Challenge.lean#L112) | Conditional moment comparison, minimax log-normalizer complexity and the full short-step reverse mixture identity. |
| Section 1.1, Appendix I.1, Appendix I.4 | [`oracleModel`](Challenge.lean#L115), [`arbitrarySeed`](Challenge.lean#L118), [`integerGrid`](Challenge.lean#L121), [`pushforward`](Challenge.lean#L124) | Transcript semantics, arbitrary starting probability spaces, integer reply trees and reward tilting of a measurable generator. |
| Appendix K.2 | [`balancePolynomial`](Challenge.lean#L127), [`signMGF`](Challenge.lean#L130) | Exact balance polynomial and a correlation moment generating function bound. |
| Appendix O.1, Appendix T.2 | [`capLower`](Challenge.lean#L136), [`jointLower`](Challenge.lean#L133) | Lower half of Theorem 3 at unit scale and lower half of Theorem 29, with constants 2⁻¹⁶ and 15 log 2. |
| Appendix I.3 | [`externalWord`](Challenge.lean#L139) | Finite signed dyadic inputs, replies and outputs, with explicit alphabet bounds, a deterministic cap, rounded TV accuracy and query moments. |
| Appendices K and N | [`probeScales`](Challenge.lean#L142) | All-level scale interval and strictly decreasing Brownian variances for both schedules. |
| Appendix U | [`roundedOrder`](Challenge.lean#L145), [`wordLower`](Challenge.lean#L148) | Uniform rounded query order, eventual strict zero-error constant, and the explicit lower bound in bits for a fixed grid decoding. |
| Appendix N.3 | [`fastForward`](Challenge.lean#L151) | Conditional logarithmic guarantee for the 48-column schedule, given `Balanced.Ehrhard` and `Balanced.Pinelis`. |
| Corollary 11 | [`unitSecond`](Challenge.lean#L157) | Exact unit-scale sampling with a dimension-independent second moment. |
| Theorem 2 | [`unitNumerical`](Challenge.lean#L154) | Mean at most 162.72 and a finite common second moment, under the four premises of Theorem 2. |
| Appendix I.3 | [`integerSigns`](Challenge.lean#L160), [`stableSigns`](Challenge.lean#L163), [`suffixBound`](Challenge.lean#L166) | Integer suffix recurrence, total variation bound and stability under input errors, with bounds on all rows. |
| Appendix I.3 | [`signProgram`](Challenge.lean#L169), [`signTape`](Challenge.lean#L172) | Fixed two-pass word program for the orientation draw. Its actual execution on a uniform tape has the stated error and linear tick count for fixed polynomial degree. |
| §1.3, pp. 2–3 and Appendix V, p. 54 | [`proximalKernel`](Challenge.lean#L175), [`proximalFinite`](Challenge.lean#L178) | Markov transition and endpoint, full exact path with a finite constant times the number of steps. |
| §1.3, pp. 2–3 and Appendix V, p. 54 | [`proximalSimulation`](Challenge.lean#L181) | Exact full path at strictly fewer than 164 expected queries per step, under the four premises of Theorem 2. |
| §1.3, pp. 2–3 and Appendix V, p. 54 | [`proximalGap`](Challenge.lean#L184), [`proximalRelaxation`](Challenge.lean#L187), [`proximalChi`](Challenge.lean#L190) | Stationarity, reversibility, positivity, gap bounds, relaxation time and χ² contraction, with no unproved literature premises. |
| §1.3, pp. 2–3 and Appendix V, p. 54 | [`proximalKL`](Challenge.lean#L193) | Convex KL bound, conditional on `Prox.ConvexStep`. |
| §1.3, pp. 2–3 and Appendix V, p. 54 | [`proximalCorollary`](Challenge.lean#L196) | Combined claim with KL and Rényi query bounds. It uses the four premises of Theorem 2, `Prox.ConvexStep` and `Prox.RenyiDecay`. |

## Theorem 2

The paper requires a mean strictly below 164 and a finite uniform second moment for one exact sampler. [`Paid`](GaussianTilts/Additional.lean#L1326) uses one output and one query count, with almost-sure agreement of the typed run and its scalar oracle implementation. The sampler is chosen before the potential. [`Explicit`](GaussianTilts/Additional.lean#L1336) quantifies the two bounds uniformly over all positive dimensions and all unit-Lipschitz potentials.

The Lean proof uses a different rational allocation schedule. In [BalancedEconomy.lean](GaussianTilts/BalancedEconomy.lean), the initial pool size is 240 and the first twelve positive levels use pairs. The tail uses exponent eight and a geometric price ratio of 1/6. [BalancedEconomyTotal.lean](GaussianTilts/BalancedEconomyTotal.lean) sums the costs and gives a rational majorant of 162.72. [BalancedExplicit.lean](GaussianTilts/BalancedExplicit.lean) applies the bound to the same sampler and transcript as the second-moment estimate. The numerical result does not establish the cost of every schedule discussed in the paper. The mean is a bound on expectation. It gives no deterministic cutoff for a draw.

The specification records direct scalar queries and column queries carrying the level, centre and perturbation vector. The map `Balanced.Wrapper.point` fixes the probe scale at that level. `Paid` requires agreement with the actual scalar transcript and `Arc.ScaleClaim` bounds the scale at every level. Gaussian generation of the columns is part of the construction. The public query datatype itself does not impose a distribution on a vector or a minimum number of column queries.

[`ScaleClaim`](GaussianTilts/Additional.lean#L1119) places the scale between 0.001/√d and 0.0016/√d and requires decreasing Brownian variances. [`RecordClaim`](GaussianTilts/Additional.lean#L1108) specifies the Gaussian forward record separately. For the concrete sampler, [BalancedExplicit.lean](GaussianTilts/BalancedExplicit.lean) instantiates [PoolSampler.lean](GaussianTilts/PoolSampler.lean) with the laws and routines in [BalancedReverse.lean](GaussianTilts/BalancedReverse.lean).

The supplementary statement [`GaussianFirst`](GaussianTilts/ProbeWitnessSpec.lean#L30) uses the observable event that the very first request is a column at level i. Every level has positive probability. Conditional on this event the entire matrix of columns has the standard Gaussian law independently of the centre. The requests through the end of the block agree for every possible reply history, including on runs that later fail. [`GaussianProbeClaim`](GaussianTilts/ProbeWitnessSpec.lean#L41) requires this property of the same sampler as the exact output, mean and second moment guarantees. This statement does not specify the distribution of later adaptive blocks.

The separate challenge [`gaussianTrace`](GaussianTilts/TraceChallenge.lean#L16) addresses later blocks. Read the [trial law](GaussianTilts/ProbeTraceSpecTape.lean#L125), the [ordered request construction](GaussianTilts/ProbeTraceSpec.lean#L32) and the [joint claim](GaussianTilts/ProbeTraceSpec.lean#L149). A single decoding of the seed supplies an independent sequence of trials for all input potentials. The specification describes the forward projection, the reverse draw and sign bias, the pool screen, and the optional partner and additional records. For each admissible potential the actual run agrees almost surely, request by request, with a finite prefix of these trials. The same sampler satisfies the exact output law and both cost bounds. Conditioning on the decision to continue can affect the distribution of later columns.

The claim quantifies over [selection and filtering rules](GaussianTilts/ProbeTraceSpecTape.lean#L98) with fixed observable inputs. Pool selection sees the seventeen replies and an independent uniform variate. The filter sees the level, residual and two scores. The [proof](GaussianTilts/ProbeTrace.lean#L54) supplies concrete rules. This allows the cost proof to choose its allocation schedule while keeping the Gaussian sources, projections and sign distribution explicit in the statement.

## Theorem 17

The appendix fixes a moment order r ≥ 1, a budget B = max(1, ⌈L²⌉), a dimension d, an error tolerance 0 < ε ≤ 1/2 and output precision b. Write T(B) = (1 + √B) exp(B/8). The following distinctions are essential.

| Requirement | Formal coverage |
| --- | --- |
| External input and reply width of order 1 + log(d + 1) + log(1 + L) + log(1/ε), including sign and integer bits | [`ExternalWordClaim`](GaussianTilts/Additional.lean#L1159) supplies finite alphabets, rounded TV accuracy, an Lʳ query bound of order T(B) and a cap of order T(B) ε^(−1/r). It permits a continuous seed and unrestricted internal computation. |
| Orientation sampling with finite words | `integerSigns`, `stableSigns`, `suffixBound`, `signProgram` and `signTape` treat the suffix recurrence, stability, two-pass execution and sampling error. |
| Internal width of order 1 + B + log(d + 1) + log(1/ε) + b and Lʳ bit work bounded by T(B) times a polynomial in d and this width | Open for the full sampler. The bound must include address arithmetic, random choices, recursive calls, rounding, overflow and the resulting TV and cost guarantees for a single program. |

[`RAM.UniformBits`](GaussianTilts/Additional.lean#L1802) defines a proposed uniform finite arithmetic specification. It is a definition only. Neither the challenge nor the solution claims a proof of it.

## Mathematical premises

The exact predicates below are hypotheses in the challenge. References identify the mathematical inputs. The implications proved here do not certify those inputs independently.

| Predicate | Meaning | Targets that use it |
| --- | --- | --- |
| [`Balanced.Ehrhard`](GaussianTilts/Additional.lean#L760) | Increasing Gaussian rearrangement | `theorem2`, `theorem21`, `fastForward`, `unitNumerical`, `gaussianFirstBlock`, `gaussianTrace`, `proximalSimulation`, `proximalCorollary` |
| [`Balanced.Pinelis`](GaussianTilts/Additional.lean#L644) | Gaussian convex comparison for Lipschitz maps | `theorem2`, `lemma23`, `fastForward`, `unitNumerical`, `gaussianFirstBlock`, `gaussianTrace`, `proximalSimulation`, `proximalCorollary` |
| [`Balanced.Caffarelli`](GaussianTilts/Additional.lean#L772) | One-dimensional Gaussian contraction | `theorem2`, `theorem21`, `unitNumerical`, `gaussianFirstBlock`, `gaussianTrace`, `proximalSimulation`, `proximalCorollary` |
| [`Balanced.Gross`](GaussianTilts/Additional.lean#L783) | Gaussian logarithmic Sobolev inequality | `theorem2`, `theorem21`, `unitNumerical`, `gaussianFirstBlock`, `gaussianTrace`, `proximalSimulation`, `proximalCorollary` |
| [`Prox.ConvexStep`](GaussianTilts/Additional.lean#L1497) | One-step Wasserstein and entropy inequalities | `proximalKL`, `proximalCorollary` |
| [`Prox.RenyiDecay`](GaussianTilts/Additional.lean#L1508) | Rényi contraction after the initial iterations | `proximalCorollary` |

The three hypotheses of Theorem 21, including the laws, normalization and regularity assumptions, are in the `Balanced` namespace in [Additional.lean](GaussianTilts/Additional.lean).

* `Ehrhard` is increasing Gaussian rearrangement, including the reflected concavity case. See [Lemma 2.2](https://arxiv.org/pdf/1706.09446#page=4).
* `Caffarelli` is the one-dimensional contraction of the Gaussian onto a measure with a log-concave density relative to it. See [Fathi, Gozlan and Prod’homme](https://arxiv.org/abs/1904.06053).
* `Gross` is the Gaussian logarithmic Sobolev inequality in density form, with twice the entropy bounded by the Fisher information. See [Gross, 1975](https://doi.org/10.2307/2373688).

The premise of Lemma 23 quantifies over finite-dimensional real Hilbert spaces. For a 1-Lipschitz map of a standard Gaussian, it compares the expectation of every convex Lipschitz test function to that of a standard Gaussian translated by the map's mean. This is the vector comparison attributed to Pinelis in [Bobkov's discussion following equation (6)](https://www-users.cse.umn.edu/~bobko001/papers/2002_TVP_Eng2003.pdf#page=3). The definition and its use as an implication are visible in the specification and challenge. The premise has no proof in this archive. A check of the axiom list alone cannot detect mathematical premises in the type of a theorem.

## Proximal sampling

Section 1.3 summarizes the application on pages 2–3. Appendix V gives the argument on page 54. The unconditional claims include the exact path with a finite uniform expected cost per step, stationarity, reversibility, positivity, spectral gap, relaxation time and χ² contraction. A numerical bound below 164 per step invokes the four comparison results in Theorem 2.

`History` contains the initial point and every auxiliary point and updated point. `pathLaw` characterizes the joint distribution by all bounded measurable observables. The product with a fresh Gaussian at each step is part of this law. For the spectral claim, the Poincaré constant is optimal and positive, and the variational infimum covers real L² functions. The proof of χ² contraction includes initial laws with infinite divergence.

The two additional literature premises are stated in the `Prox` namespace. `ConvexStep` uses Wasserstein nonexpansion and the reciprocal entropy inequality in [Chen, Chewi, Salim and Wibisono, Theorem 2](https://proceedings.mlr.press/v178/chen22c/chen22c.pdf#page=5) and [Appendix A.3](https://proceedings.mlr.press/v178/chen22c/chen22c.pdf#page=22). `RenyiDecay` is the late-iteration consequence of [their Theorem 4](https://proceedings.mlr.press/v178/chen22c/chen22c.pdf#page=6). Both are stated for general positive step sizes. The proofs specialize to step size 1/G². The work bounds take supplied upper bounds on the initial squared Wasserstein distance or Rényi divergence, respectively.

The bounds in [`KLWork`](GaussianTilts/Additional.lean#L1526) and [`RenyiWork`](GaussianTilts/Additional.lean#L1534) are 164(1 + G²W/ε) and 820(qG²/α)(D + log(1/ε)), respectively. Here W bounds the initial squared Wasserstein distance and D bounds the initial Rényi divergence.

## Proof notes

A finite transcript is witnessed by the actual sequence of queries. The algorithm sees a seed and scalar replies. A theorem can use an alternative construction that proves its stated conclusion. The transport inequality uses continuously differentiable test functions of finite gradient energy. The local allocation interface projects the full record onto the state and score. The reverse-step claim takes the local record identity as a premise and proves the mixed joint law with the failure atom. Concrete identities appear in `Local.Full.joint_law` and `Step.Full.displayed_law`.

The proof of Proposition 16 uses one independent reply per visited cell of a countable grid. Given the table, the robust sampler proposes from its exact tilted law. At the proposal, a fresh independent reply and one uniform draw correct the likelihood. No evaluation of the effective potential is needed. The proof establishes the law of a cell conditional on any history insensitive to its value, counts even repeated cache accesses and charges every failed attempt.

Lemma 18 includes proofs of the bounds 1.6 and 159 for the first schedule, 1.404 for the thinned schedule and 258.08, 95.91, 2.014, 0.963 and 0.333 for its five sums of extra records. These inequalities do not by themselves establish the complete mean-cost guarantee in Theorem 2.

Proposition 20 specifies the score as a finite recursion using balanced signs, Gaussian columns and independent Brownian increments. Each fixed pair of endpoints determines a finite cutoff. The proof verifies positivity, log integrability and the conditional inequality after averaging over all sixteen anchors and the initial interval. It uses explicit inequalities on subintervals to control the scalar remainder. The probe bounds cover the second schedule as well. The separate fast forward claim treats the second schedule. It uses an eight-knot certificate with polynomial bounds and integer comparisons.

Theorem 24 has no analytic continuation premise. The proof first rotates away each adaptive measurement, averaging over Euclidean balls with a common measurable response. Differentiation of these ball masses recovers the response at each interior radius. A polynomial approximation in the reciprocal squared radius is controlled using a second radial weight. The maximum modulus principle applied with an explicit rational barrier gives the propagation estimate. The normalizer has an exact complex zero. The family parameters, smoothness, Hessian bound, Gaussian response on the fixed half-space and the actual terminating transcript are all included. Corollary 25 stops just before query n+1 and compares the laws on the same tape.

Proposition 28 supplies the correction used in the upper half of Theorem 3. The proof of Theorem 3 constructs the trial on a sum of two random input spaces and charges every rejected trial. The reported outcome and query count belong to a single run. Its lower bound uses Theorem 24.

For the upper half of Theorem 29, a median of capped pilots estimates the offset. Starting from a fresh Gaussian, the program counts successful labels and restarts from an independent Gaussian on failure. A direct second-moment contraction controls the ideal visits. A separate bound controls the error when the program stops after a prescribed number of rounds. Each posterior transition uses the exact unit-scale sampler of Theorem 3. Its conditional exponential cost bound holds even at a bad pilot value. A final deterministic cutoff returns a fallback point when another query would exceed the budget.

The lower half of Theorem 29 uses independent directions on disjoint coordinate blocks. An additive sum of hyperbolic cosine increments inside the logarithm gives the required Lipschitz bound and an additive normalizer. The alternating target sum is evaluated via a Laplace integral. A first-reveal bound controls adaptive observations.

Lemma 27 uses a first-return rule for the cumulative number of ones. An independent uniform draw at the return gives the exact output probability. Its continuation condition is stronger than the one in the statement. The proof is independent of Proposition 16.

## Further consequences

The supplementary challenge selects five claims. The first four use no literature premises. The last uses the four Gaussian inequalities in the [assumption table](#mathematical-premises).

| Location | Lean declaration | Claim |
| --- | --- | --- |
| Section 1.1 and Appendix B, pp. 2 and 11 | [`dimensionOrder`](GaussianTilts/ConsequencesChallenge.lean#L17) | For fixed 0 ≤ ε < 1 and c > 0, the optimal expected cost at L = √(c log d) has order √(log d) d^(c/8) as d grows. |
| Section 1.1, p. 2 | [`linearBudget`](GaussianTilts/ConsequencesChallenge.lean#L20) | A linear expected budget suffices precisely for c < 8. At c = 8 the lower bound still contains √(log d). |
| Appendix T.2, p. 52 | [`growingTail`](GaussianTilts/ConsequencesChallenge.lean#L23) | For each admissible integer k, there is a dimension in which every exact sampler has an input with probability strictly greater than 2^(−15k) of exceeding 2⁻¹⁷ W(k) queries. |
| Appendix T.2, p. 52 | [`growingMoment`](GaussianTilts/ConsequencesChallenge.lean#L26) | For L ≥ 4 and every real order 1 ≤ r ≤ exp(L²/2), the minimax Lʳ query norm for exact sampling is at least 2⁻³³ W(r). |
| Theorem 2 and Appendices K and N | [`gaussianFirstBlock`](GaussianTilts/ConsequencesChallenge.lean#L29) | Joint law of the first paid block when the first request is a column, with the cost and exactness guarantees [described above](#theorem-2). |

The [dimension cost](GaussianTilts/FixedSpec.lean#L14) fixes d before the infimum over algorithms. The proof obtains a finite-dimensional cap bound in [FixedRadius.lean](GaussianTilts/FixedRadius.lean) before passing to a limit. The [scale W(t)](GaussianTilts/GrowingSpec.lean#L13) is (1 + L) exp(L²/8) √t exp((log t)²/(2L²)). The tail statement uses 1 ≤ k ≤ exp(L²/2) and L ≥ 4. Its proof couples the finite transcript to a capped algorithm. The moment proof takes k = ⌊r⌋.
