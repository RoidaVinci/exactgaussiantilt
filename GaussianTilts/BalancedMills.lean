module
public import GaussianTilts.BalancedNormal

@[expose] public section

/-! Rational upper and lower Gaussian Mills ratio bounds by differential comparison. -/

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal BigOperators
noncomputable section
namespace GaussianTilts.Paper.Balanced.Wrapper

open Arc

variable {d : ℕ} {f : E d → ℝ}

open Set

def RU (x : ℝ) := (100+79*x+25*x^2)/(79+125*x+79*x^2+25*x^3)
def RL (x : ℝ) := (374+400*x+187*x^2+50*x^3)/(300+561*x+450*x^2+187*x^3+50*x^4)

theorem tail_derivative (x : ℝ) : HasDerivAt survival (-Miss.pdf x) x := by
  have he : survival = fun u => 1 - Phi u := funext tail_eq
  rw [he]
  exact (Miss.Phi_deriv x).const_sub _

theorem ratio_limit {R : ℝ → ℝ} (h : ∀ x, 0 ≤ x → 0 ≤ R x ∧ R x ≤ 2) :
    Tendsto (fun x => R x * Miss.pdf x - survival x) atTop (𝓝 0) := by
  have h₀ : Tendsto survival atTop (𝓝 0) := by
    have ht := (tendsto_const_nhds (x := (1:ℝ))).sub Phi_tendsto
    rw [sub_self] at ht
    exact ht.congr fun u => (tail_eq u).symm
  have h₁ : Tendsto (fun x => R x * Miss.pdf x) atTop (𝓝 0) := by
    have ht := pdf_limit.const_mul 2
    rw [mul_zero] at ht
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
    · filter_upwards [eventually_ge_atTop 0] with x hx
      exact mul_nonneg (h x hx).1 (Miss.pdf_pos x).le
    filter_upwards [eventually_ge_atTop 0] with x hx
    exact mul_le_mul_of_nonneg_right (h x hx).2 (Miss.pdf_pos x).le
  simpa only [sub_zero] using h₁.sub h₀

theorem ratio_upper {x : ℝ} (hx : 0 ≤ x) : survival x ≤ RU x * Miss.pdf x := by
  let D := fun u : ℝ => -(18+1250*u^2) / (79+125*u+79*u^2+25*u^3)^2 * Miss.pdf u
  have hd (y : ℝ) (hy : 0 ≤ y) :
      HasDerivAt (fun u => RU u * Miss.pdf u - survival u) (D y) y := by
    have h := hasDerivAt_id' y
    have hq : 0 < 79+125*y+79*y^2+25*y^3 := by positivity
    have hp := ((h.const_mul 79).const_add 100).add ((h.pow 2).const_mul 25)
    have hr := (((h.const_mul 125).const_add 79).add ((h.pow 2).const_mul 79)).add
      ((h.pow 3).const_mul 25)
    convert (((hp.div hr hq.ne').mul (Miss.pdf_deriv y)).sub (tail_derivative y)) using 1
    · rfl
    simp only [D,Pi.pow_apply,Pi.add_apply,Pi.div_apply]
    field_simp
    ring
  have hb (y : ℝ) (hy : 0 ≤ y) : 0 ≤ RU y ∧ RU y ≤ 2 := by
    unfold RU
    refine ⟨by positivity,(div_le_iff₀ (by positivity)).mpr ?_⟩
    linarith [sq_nonneg y,show 0 ≤ y^3 by positivity]
  have hm : AntitoneOn (fun u => RU u * Miss.pdf u - survival u) (Ici 0) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici _) (f' := D)
    · exact fun y hy => (hd y hy).continuousAt.continuousWithinAt
    · exact fun y hy => (hd y (interior_subset hy)).hasDerivWithinAt
    · intro y _
      exact mul_nonpos_of_nonpos_of_nonneg
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (sq_nonneg _))
        (Miss.pdf_pos _).le
  apply sub_nonneg.mp
  refine le_of_tendsto (ratio_limit hb) ?_
  filter_upwards [eventually_ge_atTop x] with y hy
  exact hm hx (hx.trans hy) hy

theorem ratio_lower {x : ℝ} (hx : 0 ≤ x) : RL x * Miss.pdf x ≤ survival x := by
  let D := fun u : ℝ => (186+15000*u^2) / (300+561*u+450*u^2+187*u^3+50*u^4)^2 * Miss.pdf u
  have hd (y : ℝ) (hy : 0 ≤ y) :
      HasDerivAt (fun u => RL u * Miss.pdf u - survival u) (D y) y := by
    have h := hasDerivAt_id' y
    have hq : 0 < 300+561*y+450*y^2+187*y^3+50*y^4 := by positivity
    have hp := (((h.const_mul 400).const_add 374).add ((h.pow 2).const_mul 187)).add
      ((h.pow 3).const_mul 50)
    have hr := ((((h.const_mul 561).const_add 300).add ((h.pow 2).const_mul 450)).add
      ((h.pow 3).const_mul 187)).add ((h.pow 4).const_mul 50)
    convert (((hp.div hr hq.ne').mul (Miss.pdf_deriv y)).sub (tail_derivative y)) using 1
    · rfl
    simp only [D,Pi.pow_apply,Pi.add_apply,Pi.div_apply]
    field_simp
    ring
  have hb (y : ℝ) (hy : 0 ≤ y) : 0 ≤ RL y ∧ RL y ≤ 2 := by
    unfold RL
    refine ⟨by positivity,(div_le_iff₀ (by positivity)).mpr ?_⟩
    linarith [sq_nonneg y,show 0 ≤ y^3 by positivity,show 0 ≤ y^4 by positivity]
  have hm : MonotoneOn (fun u => RL u * Miss.pdf u - survival u) (Ici 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _) (f' := D)
    · exact fun y hy => (hd y hy).continuousAt.continuousWithinAt
    · exact fun y hy => (hd y (interior_subset hy)).hasDerivWithinAt
    · intro y _
      exact mul_nonneg (by positivity) (Miss.pdf_pos _).le
  apply sub_nonpos.mp
  refine ge_of_tendsto (ratio_limit hb) ?_
  filter_upwards [eventually_ge_atTop x] with y hy
  exact hm hx (hx.trans hy) hy

end GaussianTilts.Paper.Balanced.Wrapper
