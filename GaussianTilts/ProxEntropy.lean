module

public import GaussianTilts.Additional
public import GaussianTilts.ProxEndpoint

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Paper.Prox

open Pilot
open scoped MeasureTheory

open InformationTheory
variable {G : ℝ}

theorem parameter (hG : 0 < G) : (√((G^2)⁻¹))⁻¹ = G := by
  rw [Real.sqrt_inv,Real.sqrt_sq hG.le,inv_inv]

theorem kl : ConvexStep → KLClaim := by
  intro ha d G hG V h hv K hM hK ρ hρ k hk
  let μ := equilibrium V
  let η := (G^2)⁻¹
  have ht : 0 < η := by unfold η;positivity
  have hh := ha d η ht V hv h.2 K hM (by rw [parameter hG];exact hK)
  have recBound (n : ℕ) : Wsq (iterateLaw K n ρ) μ ≤ Wsq ρ μ ∧
      ENNReal.ofReal (n*η) / Wsq ρ μ ≤ (klDiv (iterateLaw K n ρ) μ)⁻¹ := by
    induction n with
    | zero =>
      rw [Nat.cast_zero,zero_mul,ENNReal.ofReal_zero,ENNReal.zero_div]
      exact ⟨le_rfl,bot_le⟩
    | succ n ih =>
      have he := hh (iterateLaw K n ρ) inferInstance
      rw [show iterateLaw K (n+1) ρ = K ∘ₘ iterateLaw K n ρ from
        Function.iterate_succ_apply' _ _ _]
      refine ⟨he.1.trans ih.1,?_⟩
      rw [Nat.cast_succ,add_mul,one_mul,ENNReal.ofReal_add (by positivity) ht.le,
        ← ENNReal.div_add_div_same]
      exact (add_le_add ih.2 (ENNReal.div_le_div_left ih.1 _)).trans he.2
  have hp : 0 < (k:ℝ)*η := by positivity
  have h₁ := ENNReal.inv_le_inv.mpr (recBound k).2
  rw [inv_inv,ENNReal.inv_div (Or.inr ENNReal.ofReal_ne_top)
    (Or.inr (ENNReal.ofReal_pos.mpr hp).ne'),div_eq_mul_inv,
    ← ENNReal.ofReal_inv_of_pos hp, mul_comm,
    show ((k:ℝ)*η)⁻¹ = G^2/k by unfold η;field_simp] at h₁
  exact h₁

end GaussianTilts.Paper.Prox
