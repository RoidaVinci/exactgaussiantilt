module

public import GaussianTilts.PathSigned
public import GaussianTilts.NormalizerCost

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section

namespace GaussianTilts.FinalSampler

/-! Attach the independent oriented normalizer array. Its base law is
allowed to depend on the oracle. Only the fresh tape laws, programs and
public constants enter the compiled sampler. -/

open Allocation GaussianTilts.Path Normalizer

variable {d : ℕ} {U : Sampler d} {B ξ r D L C : ℝ} {f : Space d → ℝ}
  {Z F R : Type} [MeasurableSpace Z] [MeasurableSpace F] [MeasurableSpace R]
  {M : Operations Z F R} {E : Routines (Space d) Z F R}
  {P : Measure Z} {μ : Measure F} {ν : Measure R}

def combined (M : Operations Z F R) (U : Sampler d) (B : ℝ) (hf : Measurable f) :
    Operations (Z × Table B) (F × ForwardTape B) (R × ReverseTape B) :=
  M.merge (ops U B hf 7) 1 le_rfl (fun z => M.T z.1 * Real.exp (-A B z.2))
    (fun _ => mul_pos (M.tPos _) (Real.exp_pos _))
    ((M.measurableT.comp measurable_fst).mul ((A_measurable B).comp measurable_snd).neg.exp)

theorem combined_eq (M : Operations Z F R) (U : Sampler d) (B : ℝ) (hf : Measurable f)
    (z : Z × Table B) : (combined M U B hf).T z = Real.exp (Real.log (M.T z.1) + -A B z.2) := by
  rw [Real.exp_add, Real.exp_log (M.tPos _)]
  rfl

theorem combined_K (M : Operations Z F R) (U : Sampler d) (B : ℝ) (hf : Measurable f) :
    (combined M U B hf).K = M.K := by
  change 1 * (M.K * 1) = M.K
  ring

def attach (E : Routines (Space d) Z F R) (U : Sampler d) (B : ℝ) :
    Routines (Space d) (Z × Table B) (F × ForwardTape B) (R × ReverseTape B) :=
  let e : ScoreRoutines (Space d) Z F R := ⟨E.forward,E.reverse⟩
  (e.merge (routines U B) 1).assemble
    ((E.target.pre Prod.fst measurable_fst).map
      (fun t => t.2 * Real.exp (-A B t.1.2))
      (measurable_snd.mul ((A_measurable B).comp measurable_fst.snd).neg.exp))

variable [IsProbabilityMeasure P] [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem attach_exec (h : Assumptions U B ξ r D f)
    (hE : E.Implements f M P μ ν) :
    (attach E U B).Implements f (combined M U B h.observed.1)
      (P.prod (baseLaw U B f)) (μ.prod (forwardLaw B)) (ν.prod (reverseLaw B)) := by
  have := baseLaw_probability U B h.observed.1
  let e : ScoreRoutines (Space d) Z F R := ⟨E.forward,E.reverse⟩
  have h₁ : e.Exec f M P μ ν := ⟨hE.forward,hE.reverse⟩
  refine (h₁.merge (h.exec 7) le_rfl _ _).implements ?_
  filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae hE.target] with z hz
  exact (Program.RunsLE.pre (w := z) measurable_fst hz).map
    (measurable_snd.mul ((A_measurable B).comp measurable_fst.snd).neg.exp)

theorem combined_reverse (hR : M.ReverseLaw P μ ν) (U : Sampler d) (B : ℝ)
    (hf : Measurable f) :
    (combined M U B hf).ReverseLaw (P.prod (baseLaw U B f)) (μ.prod (forwardLaw B))
      (ν.prod (reverseLaw B)) := by
  have := baseLaw_probability U B hf
  exact hR.merge (ops_reverse U B hf 7) le_rfl _ _

omit [IsProbabilityMeasure ν] in
theorem combined_log (h : Assumptions U B ξ r D f)
    (hG : M.LogFloor P μ (fun z => Real.log (M.T z) - (logZ f + logZ (-f)) + 7)) :
    (combined M U B h.observed.1).LogLower (P.prod (baseLaw U B f)) (μ.prod (forwardLaw B)) := by
  have := baseLaw_probability U B h.observed.1
  have hN : (ops U B h.observed.1 7).LogFloor (baseLaw U B f) (forwardLaw B)
      (fun a => Normalizer.C f 1 - A B a - 7) := Eventually.of_forall h.log_score
  refine (hG.merge hN le_rfl _ _).lower ?_
  intro z
  change Real.log ((combined M U B h.observed.1).T z) ≤ _
  rw [combined_eq, Real.log_exp, Real.log_one, C_one]
  linarith

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem combined_normalizer (h : Assumptions U B ξ r D f)
    (hZ : M.normalizer P = Real.exp (logZ f + logZ (-f))) :
    Real.exp (-6) ≤ (combined M U B h.observed.1).normalizer (P.prod (baseLaw U B f)) := by
  have := baseLaw_probability U B h.observed.1
  rw [Operations.normalizer_product _ (u := fun z => Real.log (M.T z))
    (v := fun a => -A B a) (combined_eq _ _ _ _)]
  simp only [Real.exp_log (M.tPos _)]
  change Real.exp (-6) ≤ M.normalizer P * _
  rw [hZ,← C_one f,← integral_const_mul]
  refine h.exp_lower.trans_eq (integral_congr_ae (Eventually.of_forall fun a => ?_))
  exact (Real.exp_add (Normalizer.C f 1) (-A B a))

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem combined_endpoint (h : Assumptions U B ξ r D f)
    {e : Z → Space d} (he : Measurable e)
    (hE : (M.targetLaw P).map e = GaussianTilts.target f) :
    ((combined M U B h.observed.1).targetLaw (P.prod (baseLaw U B f))).map
      (e ∘ Prod.fst) = GaussianTilts.target f := by
  have := baseLaw_probability U B h.observed.1
  have hi : Integrable (fun a => Real.exp (-A B a)) (baseLaw U B f) := by
    simpa only [zero_sub] using exp_integrable (baseLaw U B f) 0
  rw [← Measure.map_map he measurable_fst,
    Operations.first_factor _ M.measurableT.log (A_measurable B).neg hi (combined_eq _ _ _ _),
    ← M.targetLaw_eq_tilted P]
  exact hE

end GaussianTilts.FinalSampler
