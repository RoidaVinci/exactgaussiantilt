module

public import GaussianTilts.BalancedTable
public import GaussianTilts.BalancedRefined

@[expose] public section

/-! Conditional bound for the initial mixture, including the continuation
charge above the last interpolation knot. -/

open MeasureTheory ProbabilityTheory Real
open scoped BigOperators
noncomputable section
namespace GaussianTilts.Paper.Balanced.Arc

variable {d : ℕ} {f : E d → ℝ}

theorem large_gain {x : ℝ} (hx : 9.7 ≤ x) :
    let c := log (mass original 0) - 0.675 * s original 0 ^2 + s original 0 * x
    log (floorPay original 0) ≤ c ∧
    2.115*x - 2.455 ≤ log (floorPay original 0) +
      (1 - exp (-2.6^2/2)) * (c - log (floorPay original 0)) := by
  simp only [floorPay,mass,s,original,pow_zero,mul_one]
  have hlog := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4.5)
  have h :
      log 4.5 ≤ log 0.0014 - 0.675 * 3.5^2 + 3.5 * x := by
    linarith only [hx,hlog,initial_mass]
  have he : exp (-2.6^2/2) ≤ 0.035 := by
    rw [show (-2.6^2/2:ℝ) = -3.38 by norm_num]
    exact exp_initial
  refine ⟨h,?_⟩
  linarith only [hx,initial_mass,initial_plain,mul_le_mul_of_nonneg_right he (sub_nonneg.mpr h)]

theorem initial_stage (hd : 0 < d) (hf : LipschitzWith 1 f) (p : Pair d)
    (k j : ℕ) (hk : covers original p k) :
    2.115 * rate original f p 0 j 0 - 2.455 ≤ stage original f p (k+1) 0 j 0 := by
  let v := rate original f p 0 j 0
  rcases le_total v 0 with hv|hv
  · have h := stage_floor original_basic hf.continuous.measurable p (k+1) 0 j 0
    refine le_trans ?_ h
    change 2.115 * v - 2.455 ≤ log 4.5
    linarith only [initial_plain,hv]
  rcases le_total v 9.7 with hu|hu
  · obtain ⟨t,ht,he⟩ := initial_table hv hu
    exact (sub_nonneg.mp he).trans (Tangent.valid_stage original_basic hd hf p (k+1)
      j 0 ht (by norm_num [original]) (by norm_num [original]))
  have hk' : covers original p (0+k) := by simpa
  have hfuture := fun j' b' => refined original_basic (by norm_num [original]) hd hf p k 0 j' b' hk'
  obtain ⟨hg,hb⟩ := large_gain hu
  refine hb.trans (stage_continue original_basic hd hf p k 0 j 0
    (r := 7.1) (u := 2.6) (by norm_num) ?_ (fun T hT => hT) hfuture hg)
  change 7.1 + 2.6 ≤ v
  linarith

theorem initial_integral (hd : 0 < d) (hf : LipschitzWith 1 f)
    (x : E d) (y : Anchors d) {k : Fin 16 → ℕ}
    (hk : ∀ a, covers original (x,y a) (k a)) :
    2.115 * (𝔼 a, 𝔼 j : Fin (intervals d), rate original f (x,y a) 0 j 0) - 2.455 ≤
      expectedLog original f x y k := by
  let : NeZero (intervals d) := ⟨(intervals_pos hd).ne'⟩
  have h := Finset.expect_le_expect (s := Finset.univ) (fun a _ =>
    Finset.expect_le_expect (s := Finset.univ) (fun j : Fin (intervals d) =>
      fun _ => initial_stage hd hf (x,y a) (k a) j (hk a)))
  simp only [Finset.expect_sub_distrib,← Finset.mul_expect,Fintype.expect_const] at h
  exact h

end GaussianTilts.Paper.Balanced.Arc
