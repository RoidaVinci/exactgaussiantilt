module

public import GaussianTilts.MissJointTarget

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Set Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Miss.Joint

open Paper

variable {k : ℕ} {c t : ℝ} {a : Fin k → ℝ}

def alt (f : Finset (Fin k) → ℝ) := ∑ S, (-1:ℝ)^S.card * f S

theorem alt_const (hk : 1 ≤ k) (v : ℝ) :
    alt (k := k) (fun _ => v) = 0 := by
  have h := Finset.prod_one_add (f := fun _ : Fin k => (-1:ℝ)) Finset.univ
  have hz : (∑ S : Finset (Fin k), (-1:ℝ)^S.card) = 0 := by
    simpa [show k ≠ 0 by omega] using h.symm
  rw [alt,← Finset.sum_mul,hz,zero_mul]

theorem alt_affine (hk : 1 ≤ k) (b u : ℝ) (f : Finset (Fin k) → ℝ) :
    alt (fun S => b+u*f S) = u*alt f := by
  rw [← zero_add (u*alt f),← alt_const hk b, alt,alt,alt,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun S _ => by ring

def factor (c : ℝ) (a : Fin k → ℝ) (t : ℝ) :=
  Real.exp (-c*t) * ∏ i, (1 - Real.exp (-(a i)*t))

theorem factor_expand (c : ℝ) (a : Fin k → ℝ) (t : ℝ) :
    factor c a t =
      ∑ S : Finset (Fin k), (-1:ℝ)^S.card * Real.exp (-(c+∑ i ∈ S, a i)*t) := by
  unfold factor
  simp_rw [sub_eq_add_neg]
  rw [Finset.prod_one_add,Finset.powerset_univ,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro S _
  rw [Finset.prod_neg,← Real.exp_sum]
  rw [show (-(c+∑ i ∈ S, a i))*t = -c*t + ∑ i ∈ S, -a i*t by
    rw [← Finset.sum_mul, Finset.sum_neg_distrib]
    ring,Real.exp_add]
  ring

theorem factor_nonneg (c : ℝ) (ha : ∀ i, 0 ≤ a i) (ht : 0 ≤ t) :
    0 ≤ factor c a t :=
  mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun i _ =>
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (ha i)) ht)))

theorem factor_int (hc : 0 < c) (ha : ∀ i, 0 ≤ a i) :
    IntegrableOn (factor c a) (Ioi 0) ∧
    (∫ t in Ioi (0:ℝ), factor c a t) =
      alt (fun S => 1 / (c+∑ i ∈ S, a i)) := by
  have hp (S : Finset (Fin k)) : -(c+∑ i ∈ S, a i) < 0 :=
    neg_neg_of_pos (add_pos_of_pos_of_nonneg hc (Finset.sum_nonneg fun i _ => ha i))
  have hi (S : Finset (Fin k)) (_ : S ∈ Finset.univ) :
      Integrable (fun t => (-1:ℝ)^S.card * Real.exp (-(c+∑ i ∈ S, a i)*t))
        (volume.restrict (Ioi 0)) :=
    (integrableOn_exp_mul_Ioi (hp S) 0).const_mul _
  rw [show factor c a = _ from funext (factor_expand c a)]
  refine ⟨integrable_finsetSum _ hi,?_⟩
  rw [integral_finsetSum _ hi,alt]
  exact Finset.sum_congr rfl fun S _ => by
    rw [integral_const_mul,integral_exp_mul_Ioi (hp S)]
    rw [mul_zero,Real.exp_zero,neg_div_neg_eq]

theorem factor_lower (hk : 1 ≤ k) (ha : ∀ i, 1 / (32*k:ℝ) ≤ a i)
    (hu : c ≤ 2) (ht : (k:ℝ)/2 ≤ t) :
    Real.exp (-2*t) * (1/65:ℝ)^k ≤ factor c a t := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have ht' : 0 ≤ t := by linarith
  apply mul_le_mul (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg hu) ht')) _ (by positivity) (by positivity)
  have he : (1/65:ℝ)^k = ∏ _ : Fin k, (1/65:ℝ) := by simp
  rw [he]
  refine Finset.prod_le_prod₀ (fun _ _ => by norm_num) (fun i _ => ?_)
  have hp : 1/64 ≤ a i * t := by
    have h' := mul_le_mul (ha i) ht (by positivity)
      ((by positivity : 0 ≤ 1/(32*k:ℝ)).trans (ha i))
    exact le_trans (le_of_eq (by field_simp; ring)) h'
  rw [neg_mul,Real.exp_neg,← one_div]
  have hx : 1/(Real.exp (a i*t)) ≤ 64/65 := by
    rw [div_le_iff₀ (Real.exp_pos _)]
    linarith [Real.add_one_le_exp (a i*t)]
  linarith

end GaussianTilts.Miss.Joint
