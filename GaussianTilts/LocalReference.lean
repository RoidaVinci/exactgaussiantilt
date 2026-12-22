module

public import GaussianTilts.LocalRecord

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Local

/-! Dropping radial and stopping restrictions without assuming independence
after reconstruction. First move the latent law on the interior, then apply
the unconditional Gaussian disintegration. -/

variable {d i j : ℕ} {β : Type*} [MeasurableSpace β]
  {ν : Measure β} [IsProbabilityMeasure ν]
  {l l₀ : Space d → β → ℝ} {δ ξ : ℝ}

def fixedForward (ν : Measure β) (l : Space d → β → ℝ) (i j : ℕ)
    (F : Joint d (rows i) β → ℝ≥0∞) :=
  ∫⁻ p, ∫⁻ v, ∫⁻ ε, ∫⁻ G, F (p,v,ε,fresh (angle d i j) p ε G)
    ∂columnLaw d (rows i) ∂fair (rows i) ∂latent ν l p i j ∂innerPairs d

def reference (ν : Measure β) (l : Space d → β → ℝ) (i j : ℕ)
    (F : Joint d (rows i) β → ℝ≥0∞) :=
  ∫⁻ z, ∫⁻ v, ∫⁻ V, ∫⁻ ε, F (recover (angle d i j) z ε V,v,ε,V) ∂fair (rows i)
    ∂columnLaw d (rows i) ∂ν.tilted (currentPotential l i z) ∂gaussian d

theorem lintegral_uniform {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {c : ℝ≥0∞} {f : Ω → ℝ≥0∞} (h : ∀ x, f x ≤ c) :
    (∫⁻ x, f x ∂μ) ≤ c :=
  (lintegral_mono (g := fun _ => c) h).trans_eq (by simp)

theorem reference_formula (l : Space d → β → ℝ) (hl : Measurable (Function.uncurry l)) (i j : ℕ)
    {F : Joint d (rows i) β → ℝ≥0∞} (hF : Measurable F) :
    reference ν l i j F = forwardRecord ν (angle d i j) (fun p => l (center p i j)) F :=
  fair_reverse (Q := currentPotential l i) (rows_pos i) (angle d i j)
    (currentPotential_measurable hl i) hF

namespace Regular
variable (H : Regular ν l l₀ δ ξ)
include H

theorem compare_reference (hd : 0 < d) (hξ : ξ ≤ tol d δ) (i j : ℕ)
    {F : Joint d (rows i) β → ℝ≥0∞} (hF : Measurable F) :
    fixedForward ν l i j F ≤ ENNReal.ofReal (Real.exp 2) * reference ν l i j F := by
  rw [reference_formula l H.measurable i j hF, forwardRecord, fixedForward,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine le_trans ?_ (setLIntegral_le_lintegral {p | inside p} _)
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_mem (μ := pairLaw d) (inside_measurable d)] with p hp
  have hc := centers_close H hd hξ hp i j
  simpa only [mul_one] using tilt_compare (p := initialPotential l i j p) (q := l (center p i j))
    (H.finite _) (H.finite _) hc (fun v => ∫⁻ ε, ∫⁻ G, F (p,v,ε,fresh (angle d i j) p ε G)
      ∂columnLaw d (rows i) ∂fair (rows i))

theorem reference_score (hd : 0 < d) (hξ : ξ ≤ tol d δ) (hi : i ≤ lastLevel d) (j : ℕ) :
    reference ν l i j (fun x => ENNReal.ofReal (jointScore l δ i j x ^ order)) ≤
      ENNReal.ofReal (scoreEnvelope i) := by
  refine lintegral_uniform (fun z => ?_)
  have : IsProbabilityMeasure (ν.tilted (currentPotential l i z)) := isProbabilityMeasure_tilted (H.finite _)
  refine lintegral_uniform (fun v => ?_)
  simp only [jointScore, center, recover_position]
  exact H.score_order_bound hd hξ hi _ _

theorem levelForward_score (hd : 0 < d) (hξ : ξ ≤ tol d δ) (hi : i ≤ lastLevel d) (j : ℕ) :
    levelForward ν l δ i j (fun x => ENNReal.ofReal (x.2 ^ order)) ≤
      ENNReal.ofReal (Real.exp 2) * ENNReal.ofReal (scoreEnvelope i) := by
  have hf : Measurable (fun x => ENNReal.ofReal (jointScore l δ i j x ^ order)) :=
    ((jointScore_measurable H.measurable δ i j).pow_const _).ennreal_ofReal
  refine le_trans ?_ ((H.compare_reference hd hξ i j hf).trans
    (mul_le_mul_right (H.reference_score hd hξ hi j) _))
  rw [← levelForward_formula, fixedForward]
  refine lintegral_mono (fun p => lintegral_mono (fun v => ?_))
  exact mul_le_of_le_one_left (bot_le) (ENNReal.ofReal_le_one.mpr
    (stopMass_le_one l δ p i j v))

end Regular

namespace Source
variable {T : Type*} [MeasurableSpace T] {μ : Measure T} [IsProbabilityMeasure μ]
  {D : Source d β T}

theorem interior_moment (hd : 0 < d) (H : Regular ν l l₀ δ ξ) (hξ : ξ ≤ tol d δ)
    (hD : D.Exact ν μ l) :
    (∫⁻ p, ∫⁻ x, ENNReal.ofReal (D.interiorScore l δ p x ^ order)
      ∂interiorLaw d μ ∂innerPairs d) ≤ ENNReal.ofReal interiorCost := by
  rw [inner_pairs_formula (f := fun _ x => ENNReal.ofReal (x.2 ^ order)) hD
    H.measurable δ (fun _ => by fun_prop), interiorCost, ENNReal.ofReal_mul (Real.exp_pos _).le]
  have hs := scoreEnvelope_summable.sum_le_tsum (Finset.range (lastLevel d+1))
    (fun i _ => (scoreEnvelope_pos i).le)
  refine le_trans ?_ (mul_le_mul_right (ENNReal.ofReal_mono hs) _)
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => (scoreEnvelope_pos _).le), Finset.mul_sum]
  exact Finset.sum_le_sum (fun i hi => lintegral_uniform
    (fun j => H.levelForward_score hd hξ (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) j))

end Source
end GaussianTilts.Local
