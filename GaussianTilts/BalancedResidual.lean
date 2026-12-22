module

public import GaussianTilts.BalancedNarrow

@[expose] public section

/-! A supporting-line certificate for the logarithm of the residual
tail weight. The offset accommodates the endpoint smoothing loss. -/

open Real
noncomputable section
namespace GaussianTilts.Paper.Balanced.Arc

theorem exp_support (u v : ℝ) : (u - v + 1) * exp v ≤ exp u := by
  have h := mul_le_mul_of_nonneg_right (add_one_le_exp (u-v)) (exp_pos v).le
  rwa [← exp_add,sub_add_cancel] at h

theorem residual_bound {q h B a b : ℝ} (hu : 1 < q) (ha : exp a ≤ q)
    (hb : (q-1) * exp b ≤ q) (hc : 0 ≤ B + a + (q-1)*(h+b))
    {H : ℝ} (hH : h < H) :
    log (exp H - exp h) ≤ q*H+B := by
  rw [log_le_iff_le_exp (sub_pos.mpr (exp_lt_exp.mpr hH)),sub_le_iff_le_add]
  apply le_of_mul_le_mul_left _ (zero_lt_one.trans hu)
  have hl := exp_support (q * H + B + a) H
  have hr := mul_le_mul_of_nonneg_left (exp_support (h+b) H) (sub_nonneg.mpr hu.le)
  rw [exp_add (q*H+B)] at hl
  rw [exp_add h] at hr
  linarith only [mul_nonneg hc (exp_pos H).le,hl,hr,
    mul_le_mul_of_nonneg_left ha (exp_pos (q*H+B)).le,
    mul_le_mul_of_nonneg_left hb (exp_pos h).le]

def factor : ℝ := 4.23 / π

theorem factor_bounds : 1.34645 ≤ factor ∧ factor ≤ 1.34646 := by
  unfold factor
  rw [le_div_iff₀ pi_pos,div_le_iff₀ pi_pos]
  constructor <;> linarith [pi_gt_d6,pi_lt_d6]

theorem factor_pos : 0 < factor := by linarith [factor_bounds.1]

theorem factor_pi : factor * (π/2) = 2.115 := by
  unfold factor
  field_simp
  norm_num

theorem residual {H : ℝ} (hH : original.h < H) :
    log (exp H - exp original.h) ≤ factor * H - 2.461 := by
  rw [sub_eq_add_neg (factor * H)]
  obtain ⟨hl,hu⟩ := factor_bounds
  apply residual_bound (a := 0.297) (b := 1.357) (by linarith)
    (exp_split_small.trans (by linarith)) _ _ hH
  · linarith only [hu,mul_le_mul_of_nonneg_left exp_split_large
      (by linarith : 0 ≤ factor - 1)]
  · unfold original
    dsimp only
    linarith

end GaussianTilts.Paper.Balanced.Arc
