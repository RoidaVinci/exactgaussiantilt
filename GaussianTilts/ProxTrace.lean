module

public import GaussianTilts.ProxDilation

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Paper.Prox

open Pilot
open scoped MeasureTheory

variable {d : ℕ} {G α : ℝ} {V : E d → ℝ} {μ : Measure (E d)} [IsProbabilityMeasure μ]

def coordinate (i : Fin d) : StrongDual ℝ (E d) := EuclideanSpace.proj i

theorem coordinate_norm (i : Fin d) : ‖coordinate i‖ = 1 := by
  let u := EuclideanSpace.single i (1:ℝ)
  have he : coordinate i = InnerProductSpace.toDual ℝ (E d) u := by
    ext x
    change x i = ⟪u,x⟫
    rw [EuclideanSpace.inner_single_left, map_one,one_mul]
  rw [he,LinearIsometryEquiv.norm_map]
  simp [u]

theorem coordinate_pi (hp : Poincare μ α⁻¹) (i : Fin d) :
    MemLp (coordinate i) 2 μ ∧ Var[coordinate i; μ] ≤ α⁻¹ := by
  have he : (fun x => ‖fderiv ℝ (coordinate i) x‖^2) = fun _ : E d => (1:ℝ) := by
    funext x
    rw [(coordinate i).hasFDerivAt.fderiv,coordinate_norm,one_pow]
  have ht := hp.2 _ ((coordinate i).contDiff) (by rw [he]; exact integrable_const _)
  simpa only [he,integral_const,probReal_univ,one_smul,mul_one] using ht

def center (μ : Measure (E d)) : E d :=
  WithLp.toLp 2 (fun i => ∫ x, coordinate i x ∂μ)

def centered (μ : Measure (E d)) (i : Fin d) (x : E d) :=
  coordinate i x - ∫ t, coordinate i t ∂μ

theorem centered_lp (hp : Poincare μ α⁻¹) (i : Fin d) : MemLp (centered μ i) 2 μ :=
  (coordinate_pi hp i).1.sub (memLp_const _)

omit [IsProbabilityMeasure μ] in
theorem centered_sq (i : Fin d) :
    (∫ x, (centered μ i x)^2 ∂μ) = Var[coordinate i; μ] :=
  (variance_eq_integral (coordinate i).continuous.measurable.aemeasurable).symm

theorem trace_identity (μ : Measure (E d)) (x : E d) :
    ‖x-center μ‖^2 = ∑ i, centered μ i x ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs,sq_abs]
  rfl

theorem trace_integrable (hp : Poincare μ α⁻¹) :
    MemLp (fun x => ‖x-center μ‖) 2 μ := by
  refine (memLp_two_iff_integrable_sq
    (measurable_id.sub_const (center μ)).norm.aestronglyMeasurable).mpr ?_
  simp_rw [trace_identity]
  exact integrable_finsetSum _ fun i _ => (centered_lp hp i).integrable_sq

theorem trace_lower (h : admissible G V)
    (hp : Poincare (equilibrium V) α⁻¹) :
    (d:ℝ)^2 ≤ G^2 * ∑ i : Fin d, Var[coordinate i; equilibrium V] := by
  have := equilibrium_prob h
  have hi := trace_integrable hp
  have he := pow_le_pow_left₀ (Nat.cast_nonneg d)
    (dimension_mean h _ (hi.integrable (by norm_num))) 2
  rw [mul_pow] at he
  have hv := variance_nonneg (fun x => ‖x-center (equilibrium V)‖) (equilibrium V)
  rw [variance_eq_sub hi] at hv
  refine he.trans (mul_le_mul_of_nonneg_left ((sub_nonneg.mp hv).trans_eq ?_) (sq_nonneg _))
  change (∫ x, ‖x-center (equilibrium V)‖^2 ∂equilibrium V) = _
  simp_rw [trace_identity]
  rw [integral_finsetSum _ (fun i _ => (centered_lp hp i).integrable_sq)]
  exact Finset.sum_congr rfl (fun i _ => centered_sq i)

theorem large_coordinate (hd : 0 < d) (h : admissible G V)
    (hp : Poincare (equilibrium V) α⁻¹) :
    ∃ i : Fin d, (d:ℝ) ≤ G^2 * Var[coordinate i; equilibrium V] := by
  by_contra! hh
  have : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  have h₁ := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => hh i)
  rw [← Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    ← sq] at h₁
  exact h₁.not_ge (trace_lower h hp)

theorem alpha_le (hd : 0 < d) (h : admissible G V) (ha : 0 < α)
    (hp : Poincare (equilibrium V) α⁻¹) : α ≤ G^2/d := by
  have := equilibrium_prob h
  obtain ⟨i,hi⟩ := large_coordinate hd h hp
  have he := hi.trans (mul_le_mul_of_nonneg_left (coordinate_pi hp i).2 (sq_nonneg _))
  rw [← div_eq_mul_inv,le_div_iff₀ ha] at he
  rw [le_div_iff₀ (by positivity : (0:ℝ) < d),mul_comm]
  exact he

end GaussianTilts.Paper.Prox
