module
public import GaussianTilts.BalancedFastInitial
public import GaussianTilts.BalancedRecord

@[expose] public section

/-! The 48-column forward record, including the residual-weight and scale estimates. -/

open MeasureTheory ProbabilityTheory Real
open scoped BigOperators
noncomputable section
namespace GaussianTilts.Paper.Balanced.Arc

variable {d : ℕ} {f : E d → ℝ}

def fastFactor : ℝ := 4.466 / π

theorem fastFactor_bounds : 1.42157 ≤ fastFactor ∧ fastFactor ≤ 1.42158 := by
  unfold fastFactor
  rw [le_div_iff₀ pi_pos,div_le_iff₀ pi_pos]
  constructor <;> linarith [pi_gt_d6,pi_lt_d6]

theorem fastFactor_pos : 0 < fastFactor := by linarith [fastFactor_bounds.1]

theorem fastFactor_pi : fastFactor * (π/2) = 2.233 := by
  unfold fastFactor
  field_simp
  norm_num

theorem fast_residual {H : ℝ} (hH : fast.h < H) :
    log (exp H - exp fast.h) ≤ fastFactor * H - 2.655 := by
  have ha : exp 0.3517 ≤ 1.4215 := by
    apply exp_reduce (y := 1.02222462) <;>
      norm_num [polynomial,Finset.sum_range_succ,Nat.factorial]
  have hb : exp 1.2154 ≤ 3.3718 := by
    apply exp_reduce (y := 1.07892212) <;>
      norm_num [polynomial,Finset.sum_range_succ,Nat.factorial]
  rw [sub_eq_add_neg (fastFactor * H)]
  obtain ⟨hl,hu⟩ := fastFactor_bounds
  apply residual_bound (a := 0.3517) (b := 1.2154) (by linarith)
    (ha.trans (by linarith)) _ _ hH
  · linarith only [hu,mul_le_mul_of_nonneg_left hb (by linarith : 0 ≤ fastFactor - 1)]
  · norm_num [fast]
    linarith

theorem fast_integral (rearrange : Ehrhard) (comparison : Pinelis)
    (hd : 0 < d) (hf : LipschitzWith 1 f) (x : E d) (y : Anchors d) {k : Fin 16 → ℕ}
    (hk : ∀ a, covers fast (x,y a) (k a)) :
    2.233 * (𝔼 a, 𝔼 j : Fin (intervals d), rate fast f (x,y a) 0 j 0) - 2.649 ≤
      expectedLog fast f x y k := by
  let : NeZero (intervals d) := ⟨(intervals_pos hd).ne'⟩
  have h := Finset.expect_le_expect (s := Finset.univ) (fun a _ =>
    Finset.expect_le_expect (s := Finset.univ) (fun j : Fin (intervals d) =>
      fun _ => fast_initial rearrange comparison hd hf (x,y a) (k a) j (hk a)))
  simp only [Finset.expect_sub_distrib,← Finset.mul_expect,Fintype.expect_const] at h
  exact h

theorem fast_record (rearrange : Ehrhard) (comparison : Pinelis)
    (hd : 0 < d) (hf : LipschitzWith 1 f) (x : E d) (y : Anchors d)
    {k : Fin 16 → ℕ} (hk : ∀ a, covers fast (x,y a) (k a)) (hh : fast.h < gap f x y) :
    log (exp (gap f x y) - exp fast.h) ≤ expectedLog fast f x y k := by
  refine (fast_residual hh).trans (le_trans ?_ (fast_integral rearrange comparison hd hf x y hk))
  have hs := (sigma_le hd fast 0).trans (scale_hi fast_basic hd 0)
  rw [le_div_iff₀ (by positivity)] at hs
  have h := mul_le_mul_of_nonneg_left (pool_slope hd hf fast x y) fastFactor_pos.le
  rw [← mul_assoc,fastFactor_pi] at h
  linarith only [h,mul_le_mul_of_nonneg_left hs fastFactor_pos.le,fastFactor_bounds.2]

theorem fast_forward (rearrange : Ehrhard) (comparison : Pinelis) : RecordClaim fast := by
  intro d hd f hf x y
  have hl := lip_one hf
  refine ⟨fun a => covered fast_basic _,fun k hk => ⟨fun a j => ?_,?_⟩⟩
  · exact ⟨fun t => score_pos fast_basic f (x,y a) t (k a+1) 0 j 0,
      score_log_integrable fast_basic hl.continuous.measurable (x,y a) (k a+1) 0 j 0
        measurable_id⟩
  · exact fast_record rearrange comparison hd hl x y hk

end GaussianTilts.Paper.Balanced.Arc
