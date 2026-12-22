module

public import GaussianTilts.HardLaw

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set Metric
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Paper.Hard

/-- Reciprocal radius squared is the complex variable. All constants
here are fixed independently of the dimension and the degree. -/
def window : Set ℂ := {z | 1/1000000 < z.re ∧ ‖z‖ < 5}
def cutSq : ℝ := 1/50000000
def ref : ℝ := 1/2000000
def growth : ℝ := 5/ref

theorem ref_pos : 0 < ref := by norm_num [ref]
theorem growth_ge : 1 ≤ growth := by norm_num [growth,ref]
theorem cut_pos : 0 < cutSq := by norm_num [cutSq]
theorem cut_lt : cutSq < 1 := by norm_num [cutSq]

theorem window_open : IsOpen window :=
  (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt continuous_norm continuous_const)

theorem window_convex : Convex ℝ window := by
  have h : Convex ℝ {z : ℂ | 1/1000000 < z.re} := by
    intro x hx y hy a b ha hb hab
    change 1/1000000 < x.re at hx
    change 1/1000000 < y.re at hy
    change 1/1000000 < (a • x + b • y).re
    simp only [Complex.add_re,Complex.real_smul,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,sub_zero]
    rcases ha.eq_or_lt with h|h
    · subst a
      rw [zero_add] at hab
      simpa [hab] using hy
    · nlinarith [mul_lt_mul_of_pos_left hx h,mul_le_mul_of_nonneg_left hy.le hb]
  have he : window = {z : ℂ | 1/1000000 < z.re} ∩ ball 0 5 := by
    ext z
    simp [window]
  rw [he]
  exact h.inter (convex_ball _ _)

theorem window_real {q : ℝ} (hq : q ∈ Icc (5/2:ℝ) (7/2)) : (q:ℂ) ∈ window := by
  have h : 0 < q := by linarith [hq.1]
  simp only [window,mem_ofPred_eq,Complex.ofReal_re,Complex.norm_real,Real.norm_of_nonneg h.le]
  constructor <;> linarith [hq.1,hq.2]

theorem window_norm {z : ℂ} (hz : z ∈ window) {r : ℝ} (hr : 0 ≤ r) (hc : r ≤ cutSq) :
    ‖1-z*r‖ ≤ max (1-ref*r) 0 := by
  have hz₂ := pow_le_pow_left₀ (norm_nonneg _) hz.2.le 2
  have h₁ : ‖1-z*r‖^2 = 1-2*z.re*r+‖z‖^2*r^2 := by
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.one_re,
      Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.sub_im,
      Complex.one_im,Complex.mul_im]
    ring
  have h₂ : ‖z‖^2*r ≤ 2*(z.re-ref) := by
    refine (mul_le_mul_of_nonneg_right hz₂ hr).trans ?_
    unfold ref
    unfold cutSq at hc
    linarith [hz.1]
  have h₃ : ‖1-z*r‖^2 ≤ (1-ref*r)^2 := by
    rw [h₁]
    nlinarith [mul_le_mul_of_nonneg_right h₂ hr,sq_nonneg (ref*r)]
  have h₄ : 0 ≤ 1-ref*r := by
    unfold ref
    unfold cutSq at hc
    linarith
  exact ((sq_le_sq₀ (norm_nonneg _) h₄).mp h₃).trans (le_max_left _ _)

theorem tail_weight (k : ℕ) {r q : ℝ} (hr : cutSq ≤ r) (hq : 5/2 ≤ q) :
    wt k q r ≤ (1-cutSq)^k * wt k ref r := by
  unfold wt
  rw [← mul_pow]
  apply pow_le_pow_left₀ (le_max_right _ _)
  apply max_le
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_left _ _) (sub_nonneg.mpr cut_lt.le))
    have h : 0 < r := cut_pos.trans_le hr
    unfold ref cutSq at *
    nlinarith [mul_le_mul_of_nonneg_right hq h.le]
  · exact mul_nonneg (sub_nonneg.mpr cut_lt.le) (le_max_right _ _)

theorem inner_weight (k : ℕ) {r q : ℝ} (hr : 0 ≤ r) (hc : r ≤ cutSq) (hq : q ≤ 7/2) :
    wt k q r = (1-q*r)^k := by
  have h : 0 ≤ 1-q*r := by
    unfold cutSq at hc
    nlinarith [mul_le_mul_of_nonneg_right hq hr]
  rw [wt,max_eq_left h]

end GaussianTilts.Paper.Hard
