module

public import GaussianTilts.LocalPotential

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Local

/-! A telescoping argument for the stopping rule. Project onto a fixed
interval, charge the local loss, then average the two potential terms over
the next level. The last continuation term is exactly zero. -/

variable {d i : ℕ} {β : Type*} [MeasurableSpace β] {ν : Measure β} [IsProbabilityMeasure ν]
  {l l₀ : Space d → β → ℝ} {δ ξ : ℝ} {p : Pair d}

namespace Regular
variable (H : Regular ν l l₀ δ ξ)
include H

theorem latent_step (hd : 0 < d) (hξ : ξ ≤ tol d δ) (hp : inside p)
    (hi : i ≤ lastLevel d) (j : ℕ) :
    (∫ v, potential l l₀ δ p i j v ∂latent ν l p i j) ≤
    (∫ v, stopLog l δ p i j v ∂latent ν l p i j) +
      ((∫ v, potential l l₀ δ p (i+1) (2*j) v ∂latent ν l p (i+1) (2*j)) +
      (∫ v, potential l l₀ δ p (i+1) (2*j+1) v ∂latent ν l p (i+1) (2*j+1)))/2 + loss i := by
  have := H.latent_probability p i j
  have hA := stopLog_integrable (μ := latent ν l p i j) H.measurable δ p i j
  have hB := H.potential_integrable (μ := latent ν l p i j) hd hp (i+1) (2*j)
  have hC := H.potential_integrable (μ := latent ν l p i j) hd hp (i+1) (2*j+1)
  have hD := H.potential_integrable (μ := latent ν l p i j) hd hp i j
  have hs := integral_mono hD ((hA.add ((hB.add hC).div_const 2)).add (integrable_const (loss i)))
    (H.potential_step hd hξ hp hi j)
  rw [latent_even, latent_odd]
  simp only [Pi.add_apply] at hs
  rw [integral_add (f := fun v => stopLog l δ p i j v +
        (potential l l₀ δ p (i+1) (2*j) v + potential l l₀ δ p (i+1) (2*j+1) v)/2)
      (hA.add ((hB.add hC).div_const 2)) (integrable_const _),
    integral_add hA (g := fun v =>
      (potential l l₀ δ p (i+1) (2*j) v + potential l l₀ δ p (i+1) (2*j+1) v)/2)
      ((hB.add hC).div_const 2), integral_div, integral_add hB hC, integral_const,
      probReal_univ, one_smul] at hs
  exact hs

theorem stage_step (hd : 0 < d) (hξ : ξ ≤ tol d δ) (hp : inside p)
    (hi : i ≤ lastLevel d) :
    stageBound ν l l₀ δ p i ≤ stageLog ν l δ p i + stageBound ν l l₀ δ p (i+1) + loss i := by
  let A := fun j => ∫ v, stopLog l δ p i j v ∂latent ν l p i j
  let B := fun j => ∫ v, potential l l₀ δ p (i+1) j v ∂latent ν l p (i+1) j
  let C := fun j => (B (2*j)+B (2*j+1))/2
  have he : stageBound ν l l₀ δ p (i+1) = ∫ j, C j ∂intervalLaw d i :=
    interval_children d i B
  rw [he]
  change _ ≤ (∫ j, A j ∂intervalLaw d i) + _ + _
  rw [← integral_add (interval_integrable d i A) (interval_integrable d i C),
    show loss i = ∫ _j, loss i ∂intervalLaw d i by simp,
    ← integral_add (interval_integrable d i _) (interval_integrable d i _)]
  exact integral_mono (interval_integrable d i _) (interval_integrable d i _)
    (H.latent_step hd hξ hp hi)

theorem initial_bound (hd : 0 < d) (hξ : ξ ≤ tol d δ) (hp : inside p) :
    (energy ν (l p.1) - energy ν (l p.2))/δ - 1 - 0.02*(amp 0)^2 ≤
      stageBound ν l l₀ δ p 0 := by
  let A := fun j => ∫ v, arcSlope l₀ δ p 0 j v ∂ν.tilted (l (center p 0 j))
  have he (j : ℕ) : (∫ v, potential l l₀ δ p 0 j v ∂latent ν l p 0 j) =
      π/2 * A j - 0.02*(amp 0)^2 := by
    have := isProbabilityMeasure_tilted (H.finite (center p 0 j))
    simp only [potential, reach_initial, one_mul, bound, bias_zero, latent, initialPotential,
      initialCenter_zero]
    rw [integral_sub ((H.arcSlope_integrable hd hp 0 j).const_mul _) (integrable_const _),
      integral_const_mul, integral_const, probReal_univ, one_smul]
  rw [stageBound]
  simp_rw [he]
  rw [integral_sub (interval_integrable d 0 _) (integrable_const _), integral_const_mul,
    integral_const, probReal_univ, one_smul, interval_integral, count_zero hd]
  exact sub_le_sub_right (initial_rotation_slope H hd hξ hp) _

/-- The complete logarithmic guarantee conditional on the two interior endpoints. -/
theorem interiorLog_lower (hd : 0 < d) (hξ : ξ ≤ tol d δ) (hp : inside p) :
    (energy ν (l p.1) - energy ν (l p.2))/δ - logCost ≤ interiorLog ν l δ p := by
  have hs := Finset.sum_le_sum (s := Finset.range (lastLevel d+1)) (fun i hi =>
    show stageBound ν l l₀ δ p i - stageBound ν l l₀ δ p (i+1) ≤ stageLog ν l δ p i + loss i
      from by linarith [H.stage_step hd hξ hp (Nat.le_of_lt_succ (Finset.mem_range.mp hi))])
  rw [Finset.sum_range_sub', Finset.sum_add_distrib] at hs
  have hz : stageBound ν l l₀ δ p (lastLevel d+1) = 0 := by
    simp only [stageBound, potential, reach_last, zero_mul, integral_zero]
  rw [hz] at hs
  unfold logCost interiorLog
  linarith [H.initial_bound hd hξ hp, sum_loss_le d]

end Regular
end GaussianTilts.Local
