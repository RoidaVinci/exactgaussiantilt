module

public import GaussianTilts.ProxChiDual

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Paper.Prox

open Pilot
open scoped MeasureTheory

variable {d : ℕ} {V : E d → ℝ} {G α C : ℝ}
  {K : Kernel (E d) (E d)} [IsMarkovKernel K]
  {ρ : Measure (E d)} [IsProbabilityMeasure ρ]

theorem dual_step (hG : 0 < G) (h : admissible G V) (hK : Transition G V K)
    (ha : 0 < α) (hp : Poincare (equilibrium V) α⁻¹)
    (hd : dual ρ (equilibrium V) C) :
    dual (K ∘ₘ ρ) (equilibrium V) (C/(1+α/G^2)^2) := by
  intro v hv
  let a := (1+α/G^2)^2
  have hpos : 0 < a := by unfold a; positivity
  have hw := step_bm hG h.1 hv
  have hh := hd _ ((bm_const a).mul hw)
  rw [variance_const_mul,integral_const_mul,integral_const_mul,stationary hG h hv] at hh
  have h₁ : a * Var[step G V v; equilibrium V] ≤ Var[v; equilibrium V] :=
    (contraction hG h ha hp hv).1
  rw [compose_mean hK ρ hv]
  change _ ≤ C/a + _
  rw [← sub_le_iff_le_add,le_div_iff₀ hpos]
  linarith only [hh,mul_le_mul_of_nonneg_left h₁ hpos.le]

theorem dual_iterate (hG : 0 < G) (h : admissible G V) (hK : Transition G V K)
    (ha : 0 < α) (hp : Poincare (equilibrium V) α⁻¹)
    (hd : dual ρ (equilibrium V) C) (k : ℕ) :
    dual (iterateLaw K k ρ) (equilibrium V) (C/(1+α/G^2)^(2*k)) := by
  induction k with
  | zero => simpa [iterateLaw] using hd
  | succ n ih =>
    rw [Nat.mul_succ,pow_add,← div_div]
    rw [show iterateLaw K (n+1) ρ = K ∘ₘ iterateLaw K n ρ from
      Function.iterate_succ_apply' _ _ _]
    exact dual_step hG h hK ha hp ih

omit [IsMarkovKernel K] [IsProbabilityMeasure ρ] in
theorem ac_iterate {μ : Measure (E d)} (hK : K ∘ₘ μ = μ)
    (hρ : ρ ≪ μ) (k : ℕ) : iterateLaw K k ρ ≪ μ := by
  induction k with
  | zero => exact hρ
  | succ n ih =>
    have hh := ih.comp_right K
    rw [hK] at hh
    rw [show iterateLaw K (n+1) ρ = K ∘ₘ iterateLaw K n ρ from
      Function.iterate_succ_apply' _ _ _]
    exact hh

theorem chi_contraction : ChiClaim := by
  intro d G hG V h K hM hK α ha hp ρ hρ k
  have := equilibrium_prob h
  have ht : 0 < (1+α/G^2)^(2*k) := by positivity
  by_cases hf : ρ ≪ equilibrium V ∧ MemLp (imbalance ρ (equilibrium V)) 2 (equilibrium V)
  · have he := dual_iterate hG h hK ha hp (dual_of_finite hf.1 hf.2) k
    have h₀ : 0 ≤ ∫ x, (imbalance ρ (equilibrium V) x)^2 ∂equilibrium V :=
      integral_nonneg fun _ => sq_nonneg _
    have hac := ac_iterate (invariant hG h hK) hf.1 k
    obtain ⟨hi,hb⟩ := finite_of_dual hac (div_nonneg h₀ ht.le) he
    unfold chi
    rw [ite_eq_left hf,ite_eq_left ⟨hac,hi⟩,← ENNReal.ofReal_div_of_pos ht]
    exact ENNReal.ofReal_mono hb
  · unfold chi
    rw [ite_eq_right hf, ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top]
    exact le_top

end GaussianTilts.Paper.Prox
