module

public import GaussianTilts.LocalBuild

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Local

/-! Literal norm and constant formulation of the local proposal lemma.
The same real nonnegative P* is valid pointwise in the endpoint and for
all outer moments q ≥ 1. It measures exactly the nonlatent work. -/

open Allocation

def cStar : ℝ := 1 / 1000000000000
def CStar : ℝ := max logCost (max reverseCap (momentCap^(1/order)))
def reverseConstant (r : ℝ) := 2+reverseFactor r

theorem cStar_pos : 0 < cStar := by norm_num [cStar]
theorem CStar_pos : 0 < CStar := logCost_pos.trans_le (le_max_left _ _)
theorem reverseConstant_pos (r : ℝ) : 0 < reverseConstant r :=
  add_pos_of_pos_of_nonneg (by norm_num) (reverseFactor_nonneg r)

theorem tolerance_eq (d : ℕ) (δ : ℝ) :
    tol d δ = cStar * δ / (1+(d:ℝ))^2 := by
  rw [tol,cStar,div_mul_eq_div_div]
  ring

variable {d : ℕ} {F R : Type*} [MeasurableSpace F] [MeasurableSpace R]
  {μF : Measure F} {μR : Measure R} {M : Operations (Space d) F R}
  {G : Space d → ℝ} {r B : ℝ}

theorem Estimate.norm (h : Estimate M μF μR G r B) :
    eLpNorm (Function.uncurry M.S) (ENNReal.ofReal (9/4)) ((gaussian d).prod μF) ≤
      ENNReal.ofReal CStar := by
  have hp := order_pos
  have hi : Integrable (fun z => M.S z.1 z.2 ^ order) ((gaussian d).prod μF) := h.integrable
  have hn : 0 ≤ᵐ[(gaussian d).prod μF] (fun z => M.S z.1 z.2 ^ order) :=
    Eventually.of_forall (fun z => Real.rpow_nonneg (M.sPos _ _).le _)
  change eLpNorm _ (ENNReal.ofReal order) _ ≤ _
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp).ne'
    ENNReal.ofReal_ne_top M.measurableS.aestronglyMeasurable, ENNReal.toReal_ofReal hp.le]
  have he (z : Space d × F) :
      ‖Function.uncurry M.S z‖ₑ ^ order = ENNReal.ofReal (M.S z.1 z.2 ^ order) := by
    change ‖M.S z.1 z.2‖ₑ ^ order = _
    rw [Real.eNorm_eq_ofReal (M.sPos _ _).le, ENNReal.ofReal_rpow_of_nonneg (M.sPos _ _).le hp.le]
  simp_rw [he]
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn]
  refine le_trans (ENNReal.rpow_le_rpow (ENNReal.ofReal_mono h.moment) (by positivity)) ?_
  rw [ENNReal.ofReal_rpow_of_nonneg (zero_le_one.trans momentCap_ge) (by positivity)]
  exact ENNReal.ofReal_mono ((le_max_right _ _).trans (le_max_right _ _))

theorem Estimate.reverse_cost (h : Estimate M μF μR G r B) (hB : 0 ≤ B) :
    queryCost μR M.reverseWork r ≤ ENNReal.ofReal (reverseConstant r * (1+B)) := by
  refine h.reverse.trans (ENNReal.ofReal_mono ?_)
  unfold reverseConstant
  nlinarith [mul_nonneg (reverseFactor_nonneg r) hB]

/-- The local conclusions in the paper's notation. A single constant C*
bounds the logarithmic loss, the score norm and the mass. -/
structure PaperBound (M : Operations (Space d) F R) (μF : Measure F) (μR : Measure R)
    (G : Space d → ℝ) (r B : ℝ) (P : Space d → ℝ) : Prop where
  law : M.ReverseLaw (gaussian d) μF μR
  mass : M.K ≤ CStar
  log : ∀ x, Integrable (fun t => Real.log (M.S x t)) μF ∧
    G x - CStar ≤ ∫ t, Real.log (M.S x t) ∂μF
  score : eLpNorm (Function.uncurry M.S) (ENNReal.ofReal (9/4)) ((gaussian d).prod μF) ≤
    ENNReal.ofReal CStar
  reverse : queryCost μR M.reverseWork r ≤ ENNReal.ofReal (reverseConstant r * (1+B))
  forward : ∀ x, M.forwardCost μF r x ≤ ENNReal.ofReal (B + P x)
  measurable : Measurable P
  nonneg : ∀ x, 0 ≤ P x
  moments : ∀ q : ℝ, 1 ≤ q → eLpNorm P (ENNReal.ofReal q) (gaussian d) ≤
    ENNReal.ofReal (forwardFactor r q)

namespace Source
variable {β T : Type*} [MeasurableSpace β] [MeasurableSpace T]
    {ν : Measure β} {μ : Measure T} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    {l l₀ : Space d → β → ℝ} {δ ξ : ℝ}
    (D : Source d β T)

def PStar (μ : Measure T) (l : Space d → β → ℝ) (δ r : ℝ) (x : Space d) :=
  (D.extra μ l δ r x).toReal

theorem extra_finite (l : Space d → β → ℝ) (δ : ℝ) (hr : 0 < r) (x : Space d) :
    D.extra μ l δ r x ≠ ∞ := by
  let N := ∑ i ∈ Finset.range (lastLevel d+1), workCap i
  have hb (t : ForwardTape d T) : D.forwardOtherWork l δ x t ≤ N := by
    rw [forwardOtherWork]
    split
    · exact Finset.single_le_sum (f := workCap) (fun i _ => Nat.zero_le _)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le (D.interiorLevel_le _ _ _ _)))
    · exact Nat.zero_le _
  exact ne_of_lt ((queryCost_mono (forwardLaw d μ) (d := fun _ => N) hb r).trans_lt
    ((queryCost_const _ N hr).trans_lt (ENNReal.natCast_lt_top N)))

variable {D}

/-- Lemma 10 for a specified latent source. The reverse experiment is a
single trial with failures. Its reference law is independent of l. -/
theorem proposal (hd : 0 < d) (H : Regular ν l l₀ δ ξ)
    (hξ : ξ ≤ cStar*δ/(1+(d:ℝ))^2) (hD : D.Exact ν μ l)
    (hr : 1 ≤ r) (hB : 0 ≤ B) (hC : ∀ u, queryCost μ (D.work u) r ≤ ENNReal.ofReal B) :
    PaperBound (D.ops ν δ H.measurable) (forwardLaw d μ) (reverseLaw d μ)
      (normalizedLog ν l δ) r B (D.PStar μ l δ r) := by
  rw [← tolerance_eq] at hξ
  have h := estimate hd H hξ hD hr hB hC
  have hr' := zero_lt_one.trans_le hr
  have hP (x : Space d) : 0 ≤ D.PStar μ l δ r x := ENNReal.toReal_nonneg
  have he (x : Space d) : ENNReal.ofReal (D.PStar μ l δ r x) = D.extra μ l δ r x :=
    ENNReal.ofReal_toReal (D.extra_finite l δ hr' x)
  refine ⟨h.law, h.k.trans ((le_max_left _ _).trans (le_max_right _ _)), fun x =>
    ⟨(h.log x).1, (sub_le_sub_left (le_max_left _ _) _).trans (h.log x).2⟩,
    h.norm, h.reverse_cost hB, ?_, (D.extra_measurable H.measurable δ hr').ennreal_toReal,
    fun _ => ENNReal.toReal_nonneg, ?_⟩
  · intro x
    rw [ENNReal.ofReal_add hB (hP x),he]
    exact D.forward_cost_point H.measurable δ hr hC x
  · intro q hq
    have hm := D.extra_measurable (μ := μ) H.measurable δ hr'
    refine le_trans (eLpNorm_congr_eNorm_ae hm.ennreal_toReal.aestronglyMeasurable
      hm.aestronglyMeasurable ?_).le (extra_bound hd H hξ hD hr hq)
    refine Eventually.of_forall (fun x => ?_)
    rw [eNorm_eq_self,Real.eNorm_eq_ofReal ENNReal.toReal_nonneg]
    exact he x

end Source

/-- The same code works for every admissible scalar oracle and any exact
latent sampler satisfying the given uniform cost bound. -/
theorem proposal {A X β T : Type*} [MeasurableSpace A] [MeasurableSpace X]
    [MeasurableSpace β] [MeasurableSpace T] [Nonempty A] (hd : 0 < d)
    (δ : ℝ) (oracle : Program A (X × Space d × β) ℝ) (draw : Program A (X × Space d × T) β) :
    ∃ C : LocalCode A X d T,
      ∀ {ν : Measure β} {μ : Measure T} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
        {f : A → ℝ} {l : X → Space d → β → ℝ} {ξ r B : ℝ},
        Request oracle draw f ν μ l δ ξ r B →
        ∃ M : X → Operations (Space d) (ForwardTape d T) (ReverseTape d T),
        ∃ P : X → Space d → ℝ,
          Nonempty (Execution C f M (forwardLaw d μ) (reverseLaw d μ)) ∧
          Measurable (Function.uncurry P) ∧
          ∀ x, PaperBound (M x) (forwardLaw d μ) (reverseLaw d μ)
            (normalizedLog ν (l x) δ) r B (P x) := by
  refine ⟨Compile.code oracle draw δ, ?_⟩
  intro ν μ _ _ f l ξ r B D
  refine ⟨D.model,fun x => (D.source x).PStar μ (l x) δ r,⟨D.execution⟩,
    D.extra_measurable.ennreal_toReal,fun x => ?_⟩
  exact Source.proposal hd (D.regular x) ((tolerance_eq d δ) ▸ D.tolerance) (D.exact x)
    D.order D.nonneg (D.cost x)

end GaussianTilts.Local
