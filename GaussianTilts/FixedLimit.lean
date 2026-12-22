module

public import GaussianTilts.FixedMass
public import GaussianTilts.FixedRadius

@[expose] public section

open MeasureTheory Real Filter Topology
open scoped ENNReal
noncomputable section
namespace GaussianTilts.Fixed

variable {x ε : ℝ}

def bound (x ε L : ℝ) :=
  (1 - (Phi (critical x L) + err L) / mass L (critical x L) - ε) /
    (tail (critical (x*exp 1) L) + err L) - 1

theorem bound_limit (hx : 0 < x) (ε : ℝ) :
    Tendsto (fun L => bound x ε L / rate L) atTop
      (𝓝 ((x/(1+x)-ε) / √(2*(x*exp 1)/π))) := by
  have hq := (critical_tail_limit (mul_pos hx (exp_pos 1))).add expense_limit
  have hm := ((Phi_tendsto.comp (critical_atTop x)).add err_limit).div (mass_limit hx)
    (by positivity)
  have ht := ((((hm.const_sub 1).sub_const ε).div hq (by positivity))).sub
    ((tendsto_const_nhds (x := (1:ℝ))).div_atTop rate_atTop)
  rw [add_zero,add_zero,sub_zero,show 1-1/(1+x)=x/(1+x) by field_simp; ring] at ht
  refine ht.congr fun L => ?_
  simp only [Pi.div_apply,Function.comp_apply,bound,← mul_add]
  rw [sub_div _ (1:ℝ),div_div,mul_comm (rate L)]

theorem geometry (hx : 0 < x) :
    ∀ᶠ L : ℝ in atTop, ∀ D : ℝ, 27*L^3 ≤ D →
      critical (x*exp 1) L * (D+15*L) ≤ critical x L * (D-12*L) := by
  filter_upwards [eventually_gt_atTop (0:ℝ),
    (complement_critical_atTop x).eventually (eventually_ge_atTop 0)] with L hL h
  intro D hD
  have hh : critical x L ≤ L := by linarith
  have he : critical (x * exp 1) L = critical x L - 1/L := by
    rw [critical, critical,log_mul hx.ne' (exp_pos _).ne',log_exp,add_div]
    ring
  rw [he]
  have ht : 27*L^2 ≤ D/L := (le_div_iff₀ hL).mpr (by linarith)
  have hl : (1/L)*L = 1 := by field_simp
  rw [div_eq_inv_mul] at ht
  rw [one_div] at hl ⊢
  nlinarith [mul_le_mul_of_nonneg_right hh hL.le]

theorem lower (he : ε < 1) :
    ∃ a > (0:ℝ), ∀ᶠ L : ℝ in atTop, ∀ d : ℕ, 0 < d → 27*L^3 ≤ √d →
      ENNReal.ofReal (a * rate L) ≤ Paper.best (d:=d) L 1 (fun f => Paper.TV f ε) := by
  let x := 1 / (1-ε)
  have hx : 0 < x := one_div_pos.mpr (sub_pos.mpr he)
  have hfrac : ε < x/(1+x) := by
    rw [lt_div_iff₀ (by positivity)]
    unfold x
    have h := sub_pos.mpr he
    field_simp
    nlinarith [sq_pos_of_pos h]
  let c := (x/(1+x)-ε) / √(2*(x*exp 1)/π)
  have hc : 0 < c := div_pos (sub_pos.mpr hfrac) (by positivity)
  refine ⟨c/2,by positivity,?_⟩
  filter_upwards [finite_bound,geometry hx,eventually_gt_atTop (0:ℝ),
    (critical_atTop x).eventually (eventually_gt_atTop 0),
    (critical_atTop (x*exp 1)).eventually (eventually_gt_atTop 0),
    (mass_limit hx).eventually_const_lt (by positivity : 0 < 1+x),
    (bound_limit hx ε).eventually_const_lt (half_lt_self hc)] with L hf hg hL hh ht hm hb
  intro d hd hD
  refine (ENNReal.ofReal_mono ((lt_div_iff₀ (rate_pos hL)).mp hb).le).trans ?_
  rw [bound,ENNReal.ofReal_sub _ zero_le_one,ENNReal.ofReal_one,tsub_le_iff_right]
  exact hf d hd _ _ ε hh ht (hg _ hD) hm

end GaussianTilts.Fixed
