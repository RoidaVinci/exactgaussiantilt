module

public import GaussianTilts.BalancedInitial
public import GaussianTilts.BalancedResidual

@[expose] public section

/-! The complete conditional forward logarithmic guarantee.
The selected anchor, initial interval, every Gaussian refinement,
all sign draws, column queries and gates are included. -/

open MeasureTheory ProbabilityTheory Real
open scoped BigOperators NNReal
noncomputable section
namespace GaussianTilts.Paper.Balanced.Arc

variable {d : ℕ} {f : E d → ℝ}

theorem lip_one (hf : Lip 1 f) : LipschitzWith 1 f := by
  refine LipschitzWith.of_dist_le_mul (fun x y => ?_)
  rw [NNReal.coe_one,Real.dist_eq,dist_eq_norm]
  exact hf x y

theorem residual_record (hd : 0 < d) (hf : LipschitzWith 1 f)
    (x : E d) (y : Anchors d) {k : Fin 16 → ℕ}
    (hk : ∀ a, covers original (x,y a) (k a)) (hh : original.h < gap f x y) :
    log (exp (gap f x y) - exp original.h) ≤ expectedLog original f x y k := by
  refine (residual hh).trans (le_trans ?_ (initial_integral hd hf x y hk))
  have hs := (sigma_le hd original 0).trans (scale_hi original_basic hd 0)
  rw [le_div_iff₀ (by positivity)] at hs
  have h := mul_le_mul_of_nonneg_left (pool_slope hd hf original x y) factor_pos.le
  rw [← mul_assoc,factor_pi] at h
  linarith only [h,mul_le_mul_of_nonneg_left hs factor_pos.le,factor_bounds.2]

theorem proposition20 : RecordClaim original := by
  intro d hd f hf x y
  have hl := lip_one hf
  refine ⟨fun a => covered original_basic _,fun k hk => ⟨fun a j => ?_,?_⟩⟩
  · exact ⟨fun t => score_pos original_basic f (x,y a) t (k a+1) 0 j 0,
      score_log_integrable original_basic hl.continuous.measurable (x,y a) (k a+1) 0 j 0
        measurable_id⟩
  · exact residual_record hd hl x y hk

end GaussianTilts.Paper.Balanced.Arc
