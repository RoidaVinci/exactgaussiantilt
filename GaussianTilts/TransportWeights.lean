module

public import GaussianTilts.Inputs

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section

namespace GaussianTilts.Transport

/-! Scalar estimates along interpolating segments.

The formula below uses exp(max(v,0)) as a lower bound for the mixture
density, with v the lower Lipschitz bound for the log tilt plus offset.
Both factors are continuous in time even for a measurable perturbation.
-/

def s (t : ℝ) := t * (1 - t)

def shift (L b r u t : ℝ) := u + b - L*(1-t)*r - 2

def loss (L b r u t : ℝ) :=
  (t*u - s t*r^2/2 - max (shift L b r u t) 0)/2

def weight (L b r u t : ℝ) := r * Real.exp (loss L b r u t)

def dualWeight (L b r u t : ℝ) := r * Real.exp (-loss L b r u t)

def edge (L t : ℝ) :=
  (L + 2*(Real.sqrt t)⁻¹ + 2*(Real.sqrt (1-t))⁻¹) * Real.exp (1 + 3*L^2/64)

def middle (L b t : ℝ) :=
  9*L * Real.exp (1 + L^2/16 - b/8) *
    Real.exp (-((L/2)*(t-1/2))^2)

def fixedMiddle (L b r u t : ℝ) :=
  r * Real.exp (1 + L^2/16 - b/8) * Real.exp (-|shift L b r u t|/8)

def envelope (L b t : ℝ) := edge L t + middle L b t

variable {L b r u t : ℝ}

theorem weight_nonneg (hr : 0 ≤ r) : 0 ≤ weight L b r u t :=
  mul_nonneg hr (Real.exp_pos _).le

theorem dualWeight_nonneg (hr : 0 ≤ r) : 0 ≤ dualWeight L b r u t :=
  mul_nonneg hr (Real.exp_pos _).le

theorem edge_nonneg (hL : 1 ≤ L) : 0 ≤ edge L t := by
  have : 0 < L := by linarith
  unfold edge
  positivity

theorem middle_nonneg (hL : 1 ≤ L) : 0 ≤ middle L b t := by
  have : 0 < L := by linarith
  unfold middle
  positivity

theorem fixedMiddle_nonneg (hr : 0 ≤ r) : 0 ≤ fixedMiddle L b r u t := by
  unfold fixedMiddle
  positivity

theorem envelope_nonneg (hL : 1 ≤ L) : 0 ≤ envelope L b t :=
  add_nonneg (edge_nonneg hL) (middle_nonneg hL)

theorem loss_identity (L b r u t : ℝ) :
    loss L b r u t = s t/4*(L^2-(r-L)^2) - t*b/2 + t +
      (t*shift L b r u t - max (shift L b r u t) 0)/2 := by
  unfold loss s shift
  ring

theorem weight_mul_dual (L b r u t : ℝ) :
    weight L b r u t * dualWeight L b r u t = r^2 := by
  rw [weight, dualWeight, mul_mul_mul_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
    mul_one, sq]

theorem dualWeight_le {w : ℝ} (hr : 0 ≤ r) (hl : u - w ≤ L*(1-t)*r+2) :
    dualWeight L b r u t ≤ weight L b r u t * (1 + Real.exp (b+w)) *
      Real.exp (-t*u + s t*r^2/2) := by
  have h : Real.exp (max (shift L b r u t) 0) ≤ 1 + Real.exp (b+w) := by
    rcases le_total (shift L b r u t) 0 with h|h
    · rw [max_eq_right h, Real.exp_zero]
      exact le_add_of_nonneg_right (Real.exp_pos _).le
    · rw [max_eq_left h]
      exact le_add_of_nonneg_of_le zero_le_one
        (Real.exp_le_exp.mpr (by unfold shift; linarith))
  have he : -loss L b r u t =
      loss L b r u t + max (shift L b r u t) 0 + (-t*u + s t*r^2/2) := by
    unfold loss
    ring
  rw [dualWeight, he, Real.exp_add, Real.exp_add, ← mul_assoc, ← mul_assoc, ← weight]
  gcongr
  exact weight_nonneg hr

theorem shift_nonpos (v : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : t*v - max v 0 ≤ 0 := by
  rcases le_total v 0 with h|h
  · rw [max_eq_right h]
    exact sub_nonpos.mpr (mul_nonpos_of_nonneg_of_nonpos ht.1 h)
  · rw [max_eq_left h]
    exact sub_nonpos.mpr (mul_le_of_le_one_left h ht.2)

theorem shift_middle (v : ℝ) (ht : t ∈ Icc (1/4:ℝ) (3/4)) :
    t*v - max v 0 ≤ -|v|/4 := by
  rcases le_total v 0 with h|h
  · rw [max_eq_right h, abs_of_nonpos h]
    linarith [mul_le_mul_of_nonpos_right ht.1 h]
  · rw [max_eq_left h, abs_of_nonneg h]
    linarith [mul_le_mul_of_nonneg_right ht.2 h]

theorem s_le (t : ℝ) : s t ≤ 1/4 := by
  unfold s
  nlinarith [sq_nonneg (t-1/2)]

theorem s_pos (ht : t ∈ Ioo (0:ℝ) 1) : 0 < s t :=
  mul_pos ht.1 (sub_pos.mpr ht.2)

theorem mid_subset (ht : t ∈ Icc (1/4:ℝ) (3/4)) : t ∈ Ioo (0:ℝ) 1 := by
  constructor <;> linarith [ht.1, ht.2]

theorem fixed_middle_bound (hb : 0 ≤ b) (hr : 0 ≤ r)
    (ht : t ∈ Icc (1/4:ℝ) (3/4)) : weight L b r u t ≤ fixedMiddle L b r u t := by
  rw [weight, fixedMiddle, mul_assoc, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ hr
  rw [Real.exp_le_exp, loss_identity]
  linarith [shift_middle (shift L b r u t) ht, mul_le_mul_of_nonneg_right ht.1 hb,
    mul_le_mul_of_nonneg_right (s_le t) (sq_nonneg L),
    mul_nonneg (s_pos (mid_subset ht)).le (sq_nonneg (r-L)), ht.2]

theorem radial_penalty {z : ℝ} (hz : 0 < z) (hL : 0 ≤ L) :
    r * Real.exp (-(z*(r-L)^2/4)) ≤ L + 2 * (Real.sqrt z)⁻¹ := by
  let a := Real.sqrt z*(r-L)/2
  have hsq : a^2 = z*(r-L)^2/4 := by
    unfold a
    rw [div_pow, mul_pow, Real.sq_sqrt hz.le]
    ring
  have aux : a ≤ Real.exp (a^2) := by
    nlinarith [Real.add_one_le_exp (a^2), sq_nonneg (a-1/2)]
  rw [← hsq, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), add_mul]
  have h₁ : L ≤ L * Real.exp (a^2) :=
    le_mul_of_one_le_right hL (Real.one_le_exp (sq_nonneg _))
  have h₂ := mul_le_mul_of_nonneg_left aux (by positivity : 0 ≤ 2 * (Real.sqrt z)⁻¹)
  have he : 2 * (Real.sqrt z)⁻¹ * a = r-L := by
    have : 0 < Real.sqrt z := by positivity
    unfold a
    field_simp
  linarith

theorem weight_rough (hL : 1 ≤ L) (hr : 0 ≤ r) (ht : t ∈ Ioo (0:ℝ) 1) :
    weight L b r u t ≤ (L + 2*(Real.sqrt (s t))⁻¹) *
      Real.exp (1 + s t*L^2/4 - t*b/2) := by
  have h₁ := radial_penalty (r := r) (s_pos ht) (by linarith : 0 ≤ L)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h₁ (Real.exp_pos _).le)
  rw [weight, mul_assoc, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ hr
  rw [Real.exp_le_exp, loss_identity]
  linarith [shift_nonpos (shift L b r u t) (Ioo_subset_Icc_self ht), ht.2]

theorem middle_bound (hL : 1 ≤ L) (hb : 0 ≤ b) (hr : 0 ≤ r)
    (ht : t ∈ Icc (1/4:ℝ) (3/4)) : weight L b r u t ≤ middle L b t := by
  refine (weight_rough hL hr (mid_subset ht)).trans ?_
  have hs : 1/4 ≤ Real.sqrt (s t) := by
    apply Real.le_sqrt_of_sq_le
    unfold s
    nlinarith [ht.1, ht.2, mul_nonneg (sub_nonneg.mpr ht.1) (sub_nonneg.mpr ht.2)]
  have hi := (inv_le_inv₀ (by linarith) (by norm_num)).mpr hs
  rw [middle, mul_assoc (9*L), ← Real.exp_add]
  apply mul_le_mul _ _ (Real.exp_pos _).le (by linarith)
  · linarith
  · rw [Real.exp_le_exp, s]
    linarith [mul_le_mul_of_nonneg_right ht.1 hb]

theorem edge_bound (hL : 1 ≤ L) (hb : 0 ≤ b) (hr : 0 ≤ r)
    (ht : t ∈ Ioo (0:ℝ) 1) (he : t ∉ Icc (1/4:ℝ) (3/4)) :
    weight L b r u t ≤ edge L t := by
  have hs : s t ≤ 3/16 := by
    unfold s
    by_cases h : t < 1/4
    · nlinarith
    · have h' : 3/4 < t := lt_of_not_ge fun hl => he ⟨le_of_not_gt h,hl⟩
      nlinarith
  have hp := ht.1
  have hq := sub_pos.mpr ht.2
  have hsum : 1 ≤ Real.sqrt t + Real.sqrt (1-t) := by
    have h₁ : t ≤ Real.sqrt t := Real.le_sqrt_of_sq_le (by nlinarith)
    have h₂ : 1-t ≤ Real.sqrt (1-t) := Real.le_sqrt_of_sq_le (by nlinarith)
    linarith
  refine (weight_rough hL hr ht).trans ?_
  rw [edge, s, Real.sqrt_mul hp.le]
  have hLpos : 0 < L := by linarith
  apply mul_le_mul _ _ (Real.exp_pos _).le (by positivity)
  · have h₁ : 0 < Real.sqrt t := by positivity
    have h₂ : 0 < Real.sqrt (1-t) := by positivity
    field_simp
    nlinarith
  · rw [Real.exp_le_exp]
    unfold s at hs
    linarith [mul_le_mul_of_nonneg_right hs (sq_nonneg L), mul_nonneg hp.le hb]

theorem uniform_bound (hL : 1 ≤ L) (hb : 0 ≤ b) (hr : 0 ≤ r)
    (ht : t ∈ Ioo (0:ℝ) 1) : weight L b r u t ≤ envelope L b t := by
  rw [envelope]
  by_cases hm : t ∈ Icc (1/4:ℝ) (3/4)
  · exact le_add_of_nonneg_of_le (edge_nonneg hL) (middle_bound hL hb hr hm)
  · exact le_add_of_le_of_nonneg (edge_bound hL hb hr ht hm) (middle_nonneg hL)

theorem fixed_bound (hL : 1 ≤ L) (hb : 0 ≤ b) (hr : 0 ≤ r)
    (ht : t ∈ Ioo (0:ℝ) 1) : weight L b r u t ≤ edge L t + fixedMiddle L b r u t := by
  by_cases hm : t ∈ Icc (1/4:ℝ) (3/4)
  · exact le_add_of_nonneg_of_le (edge_nonneg hL) (fixed_middle_bound hb hr hm)
  · exact le_add_of_le_of_nonneg (edge_bound hL hb hr ht hm) (fixedMiddle_nonneg hr)

end GaussianTilts.Transport
