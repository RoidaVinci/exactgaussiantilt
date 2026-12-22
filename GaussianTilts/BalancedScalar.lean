module
public import GaussianTilts.BalancedMills
public import GaussianTilts.BalancedGateReference

@[expose] public section

/-! Certified scalar envelopes for the inverse Gaussian excess and the transport drift. -/

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal BigOperators
noncomputable section
namespace GaussianTilts.Paper.Balanced.Wrapper

open Arc

variable {d : ℕ} {f : E d → ℝ}

open Set

theorem psi_below (t : ℝ) : BddBelow (insert 1 (survival '' {z | excess z ≤ t})) := by
  refine ⟨0, fun x hx => ?_⟩
  rcases hx with rfl|⟨x,_,rfl⟩
  · exact zero_le_one
  · exact measureReal_nonneg

theorem psi_one (t : ℝ) : psi t ≤ 1 := csInf_le (psi_below t) (Set.mem_insert _ _)

theorem psi_anti : Antitone psi := by
  intro x y h
  exact csInf_le_csInf (psi_below _) (Set.insert_nonempty _ _)
    (insert_subset_insert (Set.image_mono fun _ hz => le_trans hz h))

theorem density_cap {z p : ℝ} (h : exp (-z^2/2) ≤ p) : Miss.pdf z ≤ 0.399*p :=
  mul_le_mul pdf_zero_upper h (exp_pos _).le (by norm_num)

theorem psi_cert {t z y p b : ℝ} (hz : 0 ≤ z)
    (hx : |(-z^2/2)/16| ≤ 1) (hy : polynomial ((-z^2/2)/16) ≤ y)
    (hp : 0.399*y^16 ≤ p) (hL : 0 ≤ 1-z*RL z) (ht : z + (1-z*RL z)*p ≤ t)
    (hb : RU z*p ≤ b) : psi t ≤ b := by
  have he := (density_cap (exp_reduce hx hy le_rfl)).trans hp
  refine le_trans (psi_le_survival (z := z) ?_) ((ratio_upper hz).trans
    ((mul_le_mul_of_nonneg_left he (by unfold RU; positivity)).trans hb))
  rw [excess_formula]
  refine le_trans ?_ (le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left he hL)) ht)
  nlinarith [mul_le_mul_of_nonneg_left (ratio_lower hz) hz]

theorem drift_at_most {n : ℕ} {l : ℝ} (hn : 0 < n) (hl : 0 ≤ l) :
    drift n l ≤ l := by
  apply mul_le_of_le_one_right hl
  rw [sqrt_le_iff]
  refine ⟨zero_le_one,?_⟩
  have hp := dimension_pos hn
  rw [one_pow,div_le_iff₀ (by positivity)]
  linarith [one_le_sqrt.mpr (show (1:ℝ) ≤ 1 + 4*l^2/(2*(n:ℝ)-1) by
    exact le_add_of_nonneg_right (by positivity))]

theorem drift_test {n : ℕ} {l m q : ℝ} (hm : 0 ≤ m)
    (hq : q^2 ≤ 1 + 4*l^2 / (2*(n:ℝ)-1)) (ht : l^2*2 ≤ m^2*(1+q)) :
    drift n l ≤ m := by
  refine le_of_sq_le_sq ?_ hm
  rw [drift,mul_pow,sq_sqrt (by positivity),← mul_div_assoc,div_le_iff₀ (by positivity)]
  exact ht.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl (le_sqrt_of_sq_le hq))
    (sq_nonneg _))

theorem first_drift : drift (halfCount fast 0) (tilt 0 false) ≤ 2.699 := by
  apply drift_test (q := 1.3098) <;> norm_num [halfCount,fast,tilt]

theorem second_drift : drift (halfCount fast 0) (tilt 0 true) ≤ 5.415 := by
  apply drift_test (q := 2.2476) <;> norm_num [halfCount,fast,tilt]

end GaussianTilts.Paper.Balanced.Wrapper
