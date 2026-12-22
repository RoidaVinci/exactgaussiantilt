module

public import GaussianTilts.LocalTestEvent

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Local

/-! Loss incurred by the noisy stopping rule. The continuation value only
uses the fair mean of the two child slopes. -/

def loss (i : ℕ) := 2*(1+(amp i)^2)*Real.exp (-(amp i)^2 / 100)
def childBound (i : ℕ) (D : ℝ) := 2*bias i*D - 0.08*(amp i)^2

variable {i : ℕ} {D M X Y P a s t : ℝ}
theorem loss_pos (i : ℕ) : 0 < loss i := by unfold loss; positivity

theorem child_mean (h : (X+Y)/2 = D) :
    (bound (i+1) X + bound (i+1) Y)/2 = childBound i D := by
  rw [← h, bound, bound, childBound, bias_succ, amp_succ]
  ring

theorem child_gain (i : ℕ) (D : ℝ) :
    childBound i D - bound i D = bias i * D - 0.06*(amp i)^2 := by
  rw [childBound, bound]
  ring

theorem child_good (h : 0.62*amp i ≤ D) : bound i D ≤ childBound i D := by
  have ha := amp_pos i
  have hd : 0 ≤ D := by linarith
  have h₁ := mul_le_mul_of_nonneg_right (bias_ge i) hd
  have h₂ := mul_le_mul_of_nonneg_left h ha.le
  linarith [child_gain i D, sq_nonneg (amp i)]

theorem rare_loss (hs : 0 ≤ s) (ht : 0.15 ≤ t)
    (hp : P ≤ Real.exp (-(t*amp i+s)^2/2)) :
    P*((amp i)^2+amp i*s) ≤ loss i := by
  have ha := amp_pos i
  have h₁ := mul_le_mul_of_nonneg_right ht ha.le
  have h₂ := pow_le_pow_left₀ (show 0 ≤ 0.15*amp i+s by positivity)
    (add_le_add h₁ (le_refl s)) 2
  have he : P ≤ Real.exp (-(amp i)^2/100) * Real.exp (-(s^2/2)) := by
    rw [← Real.exp_add]
    refine hp.trans (Real.exp_le_exp.mpr ?_)
    linarith [mul_nonneg ha.le hs, sq_nonneg (amp i)]
  have hexp : Real.exp (-(s^2/2)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [sq_nonneg s])
  have hsec : Real.exp (-(s^2/2))*s ≤ 1 := by
    rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _), mul_one]
    linarith [Real.add_one_le_exp (s^2/2), sq_nonneg (s-1)]
  have h₃ := mul_le_mul_of_nonneg_left hsec ha.le
  have h₄ := mul_le_mul_of_nonneg_left hexp (sq_nonneg (amp i))
  rw [loss, mul_comm _ (Real.exp _)]
  refine (mul_le_mul_of_nonneg_right he (by positivity)).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  linarith [sq_nonneg (amp i-1)]

theorem noisy_decision (hP : 0 ≤ P) (hP' : P ≤ 1)
    (hbase : -0.008*(amp i)^2 ≤ M) (hgood : D ≤ amp i → bound i D ≤ M)
    (hpass : D ≤ 0.62*amp i → P ≤ Real.exp (-(0.15*amp i+(0.62*amp i-D))^2/2))
    (hstop : amp i < D → 1-P ≤ Real.exp (-(0.17*amp i+(D-amp i))^2/2)) :
    bound i D ≤ (1-P)*M + P*childBound i D + loss i := by
  have hQ := sub_nonneg.mpr hP'
  have ha := amp_pos i
  have hb := bias_pos i
  rcases le_or_gt D (amp i) with hD|hD
  · have hm := mul_le_mul_of_nonneg_left (hgood hD) hQ
    rcases le_or_gt (0.62*amp i) D with h|h
    · linarith [mul_le_mul_of_nonneg_left (child_good h) hP, loss_pos i]
    · have hs := sub_nonneg.mpr h.le
      have hl := rare_loss hs (le_refl 0.15) (hpass h.le)
      have hgap : bound i D - childBound i D ≤ (amp i)^2 + amp i*(0.62*amp i-D) := by
        have hb' : bias i ≤ amp i := by linarith [bias_le i]
        linarith [child_gain i D, mul_le_mul_of_nonneg_right hb' hs,
          mul_pos ha hb, sq_nonneg (amp i)]
      linarith [mul_le_mul_of_nonneg_left hgap hP]
  · have hc := child_good (show 0.62*amp i ≤ D by linarith)
    have hs := sub_nonneg.mpr hD.le
    have hl := rare_loss hs (by norm_num : (0.15:ℝ) ≤ 0.17) (hstop hD)
    have hgap : bound i D - M ≤ (amp i)^2 + amp i*(D-amp i) := by
      have hb' : bias i ≤ amp i := by linarith [bias_le i]
      rw [bound]
      linarith [mul_le_mul_of_nonneg_right hb' (ha.le.trans hD.le), sq_nonneg (amp i)]
    linarith [mul_le_mul_of_nonneg_left hgap hQ, mul_le_mul_of_nonneg_left hc hP]

namespace Regular
variable {d : ℕ} {β : Type*} [MeasurableSpace β] {ν : Measure β}
  {l l₀ : Space d → β → ℝ} {δ ξ : ℝ} {p : Pair d}
  (H : Regular ν l l₀ δ ξ)
include H

theorem step_bound (hd : 0 < d) (hξ : ξ ≤ tol d δ) (hp : inside p)
    (hi : i ≤ lastLevel d) (j : ℕ) (v : β) :
    bound i (arcSlope l₀ δ p i j v) ≤
      (1-pass l δ p i j v)*freshLog l δ p i j v +
      pass l δ p i j v * ((bound (i+1) (arcSlope l₀ δ p (i+1) (2*j) v) +
        bound (i+1) (arcSlope l₀ δ p (i+1) (2*j+1) v))/2) + loss i := by
  rw [child_mean (arcSlope_children l₀ δ p i j v)]
  refine noisy_decision (pass_nonneg _ _ _ _ _ _) (pass_le_one _ _ _ _ _ _)
    (freshLog_bounds H.measurable _ _ _ _ _).1 (H.freshLog_lower hd hξ hp hi j v)
    (H.pass_rare hd hξ hp hi j v) (fun hD => ?_)
  have hi' : i < lastLevel d := by
    refine lt_of_le_of_ne hi (fun he => ?_)
    have hu := ((le_abs_self _).trans (arcSlope_bound H hd hp i j v)).trans (radius_le_last d)
    exact hD.not_ge (he.symm ▸ hu)
  exact H.stop_rare hd hξ hp hi' j v hD.le

end Regular
end GaussianTilts.Local
