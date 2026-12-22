module

public import GaussianTilts.LocalReference

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Local

/-! Forward reach bounds. All previous tests may be dropped once we
condition on the last ancestor. Its test uses the same unconditioned
Gaussian representation as the fresh experiment. -/

open scoped Classical
variable {d i : ℕ} {β : Type*} [MeasurableSpace β]
  {ν : Measure β} [IsProbabilityMeasure ν]
  {l l₀ : Space d → β → ℝ} {δ ξ : ℝ}

def gate (i : ℕ) (t : ℝ) : ℝ≥0∞ := if 0.78*amp i < t then 1 else 0
def testGate (l : Space d → β → ℝ) (δ : ℝ) (i j : ℕ) (x : Joint d (rows i) β) :=
  gate i (statistic l δ (halfWidth d i) (center x.1 i j) x.2.1 x.2.2.1 x.2.2.2)

@[fun_prop] theorem gate_measurable (i : ℕ) : Measurable (gate i) :=
  Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const measurable_const

theorem testGate_measurable (hl : Measurable (Function.uncurry l)) (δ : ℝ) (i j : ℕ) :
    Measurable (testGate l δ i j) :=
  (gate_measurable i).comp (statistic_measurable hl δ (halfWidth d i)
    ((center_cont i j).measurable.comp measurable_fst) measurable_snd.fst
      measurable_snd.snd.fst measurable_snd.snd.snd)

theorem gate_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} (hf : Measurable f) (i : ℕ) :
    (∫⁻ x, gate i (f x) ∂μ) = μ {x | 0.78*amp i < f x} := by
  have he : (fun x => gate i (f x)) =
      {x | 0.78*amp i < f x}.indicator (fun _ => (1:ℝ≥0∞)) := by
    ext1 x
    simp only [gate, Set.indicator_apply, Set.mem_ofPred_eq]
  rw [he, lintegral_indicator_const (measurableSet_lt measurable_const hf), one_mul]

theorem pass_le_gate (hl : Measurable (Function.uncurry l))
    (δ : ℝ) (p : Pair d) (i j : ℕ) (v : β) :
    ENNReal.ofReal (pass l δ p i j v) ≤
    ∫⁻ ε, ∫⁻ G, gate i (arcTest l δ p i j v ε G)
      ∂columnLaw d (rows i) ∂fair (rows i) := by
  have hm : Measurable (fun x : Fresh d i => arcTest l δ p i j v x.1 x.2) :=
    arcTest_measurable hl δ i j measurable_const measurable_const measurable_fst measurable_snd
  rw [pass, ofReal_measureReal]
  have he : (∫⁻ x, gate i (arcTest l δ p i j v x.1 x.2) ∂freshLaw d i) =
      ∫⁻ ε, ∫⁻ G, gate i (arcTest l δ p i j v ε G)
        ∂columnLaw d (rows i) ∂fair (rows i) :=
    lintegral_prod _ ((gate_measurable i).comp hm).aemeasurable
  rw [← he, gate_integral hm]
  have hp : MeasurePreserving Prod.snd (trialLaw d i) (freshLaw d i) := measurePreserving_snd
  rw [← hp.map_eq, Measure.map_apply measurable_snd (measurableSet_lt measurable_const hm)]
  refine measure_mono (fun a ha => ?_)
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (threshold_bounds a.1).1 (amp_pos i).le) ha.2

namespace Regular
variable (H : Regular ν l l₀ δ ξ)
include H

omit [IsProbabilityMeasure ν] in
theorem raw_gate (hd : 0 < d) (hξ : ξ ≤ tol d δ) (hi : i ≤ lastLevel d)
    (U : Space d) (v : β) :
    (∫⁻ V, ∫⁻ ε, gate i (statistic l δ (halfWidth d i) U v ε V)
      ∂fair (rows i) ∂columnLaw d (rows i)) ≤ ENNReal.ofReal (Real.exp (-0.28*(amp i)^2)) := by
  have hm : Measurable (fun x : MatrixSample d (rows i) × Signs (rows i) =>
      statistic l δ (halfWidth d i) U v x.2 x.1) :=
    statistic_measurable H.measurable δ _ measurable_const measurable_const
      measurable_snd measurable_fst
  have hg : Measurable (fun x : MatrixSample d (rows i) × Signs (rows i) =>
      gate i (statistic l δ (halfWidth d i) U v x.2 x.1)) := (gate_measurable i).comp hm
  rw [lintegral_lintegral_swap hg.aemeasurable]
  refine lintegral_uniform (fun ε => ?_)
  have ht : Measurable (statistic l δ (halfWidth d i) U v ε) :=
    statistic_measurable H.measurable δ _ measurable_const measurable_const measurable_const
      measurable_id
  rw [gate_integral ht, ← ofReal_measureReal]
  exact ENNReal.ofReal_mono (H.independent_upper_tail hd hξ hi U v ε)

theorem reference_gate (hd : 0 < d) (hξ : ξ ≤ tol d δ) (hi : i ≤ lastLevel d) (j : ℕ) :
    reference ν l i j (testGate l δ i j) ≤ ENNReal.ofReal (Real.exp (-0.28*(amp i)^2)) := by
  refine lintegral_uniform (fun z => ?_)
  have : IsProbabilityMeasure (ν.tilted (currentPotential l i z)) :=
    isProbabilityMeasure_tilted (H.finite _)
  refine lintegral_uniform (fun v => ?_)
  simp only [testGate, center, recover_position]
  exact H.raw_gate hd hξ hi _ _

theorem pass_unconditional (hd : 0 < d) (hξ : ξ ≤ tol d δ) (hi : i ≤ lastLevel d) (j : ℕ) :
    (∫⁻ p, ∫⁻ v, ENNReal.ofReal (pass l δ p i j v) ∂latent ν l p i j ∂innerPairs d) ≤
      ENNReal.ofReal (Real.exp 2) * ENNReal.ofReal (Real.exp (-0.28*(amp i)^2)) := by
  refine le_trans ?_ ((H.compare_reference hd hξ i j (testGate_measurable H.measurable δ i j)).trans
    (mul_le_mul_right (H.reference_gate hd hξ hi j) _))
  exact lintegral_mono (fun p => lintegral_mono (fun v => pass_le_gate H.measurable δ p i j v))

theorem reach_unconditional (hd : 0 < d) (hξ : ξ ≤ tol d δ) (hi : i ≤ lastLevel d) (j : ℕ) :
    (∫⁻ p, ∫⁻ v, ENNReal.ofReal (reach l δ p (i+1) j v)
      ∂latent ν l p (i+1) j ∂innerPairs d) ≤
    ENNReal.ofReal (Real.exp 2) * ENNReal.ofReal (Real.exp (-0.07*(amp (i+1))^2)) := by
  rw [amp_succ, show -0.07*(2*amp i)^2 = -0.28*(amp i)^2 by ring]
  refine le_trans ?_ (H.pass_unconditional hd hξ hi (j/2))
  refine lintegral_mono (fun p => ?_)
  have he : latent ν l p (i+1) j = latent ν l p i (j/2) := by
    simp only [latent, initialPotential, initialCenter, ancestor_parent]
  rw [he]
  exact lintegral_mono (fun v => ENNReal.ofReal_mono (reach_succ_le _ _ _ _ _ _))

end Regular
end GaussianTilts.Local
