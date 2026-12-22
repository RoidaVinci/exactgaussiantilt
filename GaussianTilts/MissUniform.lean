module

public import GaussianTilts.MissLimit
public import GaussianTilts.MissProduct

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Set Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Miss

theorem tail_ratio {a : ℝ} (ha : 1 < a) :
    Tendsto (fun u : ℝ => tail (a*u) / tail u) atTop (𝓝 0) := by
  have hp : 0 < a := zero_lt_one.trans ha
  have h := mills_limit.comp (tendsto_id.const_mul_atTop hp)
  have hr := (h.div mills_limit (by positivity)).div_const a
  have hz := Real.tendsto_exp_atBot.comp
    ((tendsto_pow_atTop (by norm_num : (2:ℕ) ≠ 0)).const_mul_atTop_of_neg
      (show (1-a^2)/2 < 0 by nlinarith))
  have ht := hr.mul hz
  rw [mul_zero] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with u hu
  simp only [Function.comp_apply,id_eq,Pi.div_apply]
  have h₁ := tail_pos u
  have he : Real.exp ((a*u)^2 / 2) * Real.exp ((1-a^2)/2 * u^2) =
      Real.exp (u^2/2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [← he]
  field_simp

/-- Uniformly over the number and arrangement of unit directions. The dimension
of the reference vector may be smaller than the number of directions. -/
theorem projected_orthant (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ u : ℝ in atTop, ∀ (d n : ℕ) (v : Fin n → Space d), (∀ i, ‖v i‖ = 1) →
      Real.exp (-((n:ℝ)*tail u)) - δ ≤ (gaussian d).real (orthant v u) := by
  let K := 1 + |Real.log δ|
  have hK : 0 < K := by unfold K; positivity
  let s := δ / (16*π*K^2)
  have hs : 0 < s := by unfold s; positivity
  have ht := tail_ratio (ratio_one hs)
  filter_upwards [eventually_gt_atTop 0,mills_lower,
    ht.eventually (gt_mem_nhds (show 0 < δ/(2*K) by positivity))]
    with u hu hl hq
  intro d n v hv
  by_cases h : K ≤ (n:ℝ)*tail u
  · refine le_trans (sub_nonpos.mpr ?_) measureReal_nonneg
    rw [← Real.le_log_iff_exp_le hδ]
    unfold K at h
    linarith [neg_le_abs (Real.log δ)]
  have h' := (not_le.mp h).le
  have hn : n * tail (ratio s * u) ≤ δ/2 := by
    have hp := tail_pos u
    change tail (ratio s * u) / tail u < δ/(2*K) at hq
    have he := (div_lt_iff₀ hp).mp hq
    calc
      _ ≤ n * (δ/(2*K)*tail u) :=
        mul_le_mul_of_nonneg_left he.le (Nat.cast_nonneg _)
      _ = δ/(2*K)*((n:ℝ)*tail u) := by ring
      _ ≤ δ/(2*K)*K := mul_le_mul_of_nonneg_left h' (by positivity)
      _ = δ/2 := by field_simp
  have he : s*(8*π*((n:ℝ)*tail u)^2) ≤ δ/2 := by
    calc
      _ ≤ s*(8*π*K^2) := by have := tail_pos u; gcongr
      _ = δ/2 := by unfold s; field_simp; ring
  linarith [remove_noise hv hu hl hs,smooth_lower hv hs u]

end GaussianTilts.Miss
