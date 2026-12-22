module

public import GaussianTilts.PaperLocalProofInput

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal GaussianTilts.Program
noncomputable section
set_option synthInstance.maxSize 4096
namespace GaussianTilts.Paper
namespace LocalVerification

variable {d : ℕ} {Q β T : Type} [MeasurableSpace Q] [MeasurableSpace β] [MeasurableSpace T]
  {μ : Measure T} {ν : Measure β} {δ ξ r D : ℝ} {l : E d × β → ℝ}

variable [Nonempty Q] [StandardBorelSpace β] [StandardBorelSpace T]
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {eval : Routine Q (E d × β) ℝ} {draw : Routine Q (E d × T) β} {f : Q → ℝ}

omit [StandardBorelSpace β] in
theorem valid (hd : 0 < d)
    (h : Local.Request (lift eval) (lift draw) f ν μ (field l) δ ξ r D) :
    (proposal μ eval draw δ).Valid f
      (fun x => localF ν l x - Real.log (Z (localF ν l))) δ (Local.mass d) Local.CStar
      r D (Local.reverseConstant r) (Local.forwardFactor r) := by
  have hb := Local.Source.proposal hd (h.regular ())
    ((Local.tolerance_eq d δ) ▸ h.tolerance) (h.exact ()) h.order h.nonneg (h.cost ())
  let M := h.model ()
  let F := h.execution
  refine ⟨Function.uncurry M.S,M.ok,M.exposed,Function.uncurry M.forwardWork,M.reverseWork,
    (h.source ()).PStar μ (field l ()) δ r,
    M.measurableS,M.measurableOK,M.measurableExposed,M.measurableForwardWork,
    M.measurableReverseWork,hb.measurable,fun z => M.sPos z.1 z.2,M.scorePos,hb.nonneg,
    ?_,?_,hb.law,hb.log,hb.score,hb.reverse,hb.forward,hb.moments⟩
  · intro x
    exact (F.forwardFull () x).mono fun u hu =>
      strip_runs (F.forward () x u hu)
  · exact (F.reverseFull ()).mono fun v hv => strip_runs (F.reverse () v hv)

end LocalVerification

/-- A latent conditional sampler and a one-query evaluator suffice for
the local proposal, uniformly over every admissible scalar oracle. -/
theorem lemma5 : LocalClaim := by
  refine ⟨Local.cStar/2,Local.CStar,Local.reverseConstant,Local.forwardFactor,
    half_pos Local.cStar_pos,Local.CStar_pos,Local.reverseConstant_pos,
    Local.forwardFactor_nonneg,?_⟩
  intro d hd
  refine ⟨Local.mass d,Local.mass_ge d,
    (Local.mass_le d).trans ((le_max_left _ _).trans (le_max_right _ _)),?_⟩
  intro δ hδ h₁ Q β T _ _ _ _ _ _ μ _ eval draw
  refine ⟨LocalVerification.proposal μ eval draw δ,?_⟩
  intro ν _ f l ξ r D hf hl hξ ht hr hD h₀ hi hq ha
  obtain ⟨h⟩ := LocalVerification.request hδ h₁ hf hl hξ ht hr hD h₀ hi hq ha
  have hF := (h.regular ()).energy_integrable_exp
  exact ⟨hF, Local.partition_pos hF, LocalVerification.valid hd h⟩

end GaussianTilts.Paper
