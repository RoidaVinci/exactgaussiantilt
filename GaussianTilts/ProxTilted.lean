module

public import GaussianTilts.ProxWeighted
public import GaussianTilts.ProxStationary

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Paper.Prox

open Pilot
open scoped MeasureTheory

open Interpolation

variable {d : ℕ}

theorem tilt_eq (f v : E d → ℝ) :
    (∫ x, v x ∂tilt f) = (∫ x, exp (f x) * v x ∂gaussian d) / Z f := by
  change (∫ x, v x ∂(gaussian d).tilted f) = _
  rw [integral_tilted,← integral_div]
  simp_rw [smul_eq_mul,div_mul_eq_mul_div]
  rfl

theorem center_exists (T H : Test d) :
    ∃ a : ℝ, (∫ x, weighted T H a x ∂gaussian d) = 0 := by
  let m := ∫ x, half H x ∂gaussian d
  have hm : 0 < m := integral_exp_pos (f := fun x => 1/2*H x) (half H).int
  refine ⟨(∫ x, T x * half H x ∂gaussian d) / m,?_⟩
  generalize ha : (∫ x, T x * half H x ∂gaussian d) / m = a
  change (∫ x, (T x-a) * half H x ∂gaussian d) = 0
  simp_rw [sub_mul]
  rw [integral_sub ((test_bm (half H)).int_mul T.int) ((half H).int.const_mul a),
    integral_const_mul]
  exact sub_eq_zero.mpr ((div_eq_iff hm.ne').mp ha)

theorem weighted_bound (T H : Test d) (hu : H.K = 1) {a : ℝ}
    (ha : (∫ x, weighted T H a x ∂gaussian d) = 0) :
    (∫ x, exp (H x) * (T x-a)^2 ∂gaussian d) ≤
      4 * ∫ x, exp (H x) * energy T.f x ∂gaussian d := by
  let U := weighted T H a
  have h₁ : Integrable (fun x => exp (H x)) (gaussian d) := by
    simpa only [Test.expTest,one_mul] using (H.expTest 1).int
  have h₂ := (energy_bm T).int_mul h₁
  have h₃ := (test_bm U).sq.int (gaussian d)
  have h₄ : Integrable (fun x => 2 * (exp (H x) * energy T.f x) + U x ^ 2 / 2)
      (gaussian d) := (h₂.const_mul 2).add (h₃.div_const 2)
  have he := (test_poincare U).trans
    (integral_mono_ae ((energy_bm U).int _) h₄ (weighted_gradient T H hu _))
  change (∫ x, U x ∂gaussian d) = 0 at ha
  rw [(test_bm U).variance,ha,integral_add (h₂.const_mul 2) (h₃.div_const 2),
    integral_const_mul,integral_div] at he
  simp_rw [← weighted_square T H a]
  change (∫ x, U x ^ 2 ∂gaussian d) ≤ _
  linarith

theorem bounded_tilt_pi (T H : Test d) (hu : H.K = 1) :
    Var[T.f; tilt H.f] ≤ 4 * ∫ x, energy T.f x ∂tilt H.f := by
  have hi : IsInput 1 H.f := by
    unfold IsInput
    rw [Real.toNNReal_one,← hu]
    exact H.lip
  have : IsProbabilityMeasure (tilt H.f) := hi.probability
  have hp : 0 < Z H.f := integral_exp_pos hi.integrable_exp
  obtain ⟨a,ha⟩ := center_exists T H
  have hb := (test_bm T).sub (bm_const a)
  rw [← variance_sub_const T.measurable.aestronglyMeasurable a, hb.variance]
  refine (sub_le_self _ (sq_nonneg _)).trans ?_
  rw [tilt_eq,tilt_eq,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (weighted_bound T H hu ha) hp.le

end GaussianTilts.Paper.Prox
