module

public import GaussianTilts.BalancedMixture

@[expose] public section

/-! Quadratic portions of the initial-score bound. -/

open MeasureTheory ProbabilityTheory Real
noncomputable section
namespace GaussianTilts.Paper.Balanced.Arc

variable {d : ℕ} {P : Parameters} {f : E d → ℝ}

theorem lower_chord {n : ℕ} (hn : 0 < n) (l : ℝ) {x a b : ℝ} (ha : a ≤ x) (hb : x ≤ b) :
    (b-x) * lower n l a + (x-a) * lower n l b ≤ (b-a) * lower n l x := by
  have hd := effective_pos hn
  have hg : 0 ≤ l^2 / (2 * (effectiveSize n + l^2)) := by positivity
  have h := mul_nonneg hg (mul_nonneg (sub_nonneg.mpr (ha.trans hb))
    (mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)))
  unfold lower
  simp only [div_eq_mul_inv] at h ⊢
  linarith only [h]

def delta (P : Parameters) (t : Tangent) (x : ℝ) :=
  t.affine (lower (halfCount P 0) P.lambda₁ x) (lower (halfCount P 0) P.lambda₂ x) -
    (2.115*x - 2.455)

def Certified (P : Parameters) (a b : ℝ) : Prop :=
  ∃ t : Tangent, t.Valid P ∧ 0 ≤ delta P t a ∧ 0 ≤ delta P t b

theorem certify_segment {a b x : ℝ} (hab : a < b) (hc : Certified P a b)
    (ha : a ≤ x) (hb : x ≤ b) :
    ∃ t : Tangent, t.Valid P ∧ 0 ≤ delta P t x := by
  obtain ⟨t,ht,h₁,h₂⟩ := hc
  refine ⟨t,ht,le_of_mul_le_mul_left ?_ (sub_pos.mpr hab)⟩
  have hv := mul_le_mul_of_nonneg_left (lower_chord (halfCount_pos P 0) P.lambda₁ ha hb) ht.v
  have hw := mul_le_mul_of_nonneg_left (lower_chord (halfCount_pos P 0) P.lambda₂ ha hb) ht.w
  have he := mul_nonneg (sub_nonneg.mpr hb) h₁
  have hj := mul_nonneg (sub_nonneg.mpr ha) h₂
  unfold delta Tangent.affine at he hj ⊢
  linarith only [he,hj,hv,hw]

end GaussianTilts.Paper.Balanced.Arc
