module

public import GaussianTilts.ShortGuarantee
public import GaussianTilts.UnitComplete

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts

namespace ShortStep
open Step

def minimum := ⌈threshold Path.extraBound⌉₊

theorem minimum_ge : 24 ≤ minimum := by
  have h : (24:ℝ) ≤ (minimum:ℝ) :=
    (le_max_left (24:ℝ) ((2*(Path.extraBound+3))^2)).trans (Nat.le_ceil _)
  exact_mod_cast h

theorem minimum_le {n : ℕ} (hn : minimum ≤ n) : threshold Path.extraBound ≤ (n:ℝ) :=
  (Nat.le_ceil _).trans (Nat.cast_le.mpr hn)

/-- The distinguished increment and the other candidates together make n². -/
def count (n : ℕ) := n^2-1

theorem count_eq {n : ℕ} (hn : 24 ≤ n) : (count n : ℝ)+1 = (n:ℝ)^2 := by
  have h : 1 ≤ n^2 := one_le_pow₀ (by omega)
  unfold count
  rw [Nat.cast_sub h,Nat.cast_pow,Nat.cast_one]
  ring

/-- A uniform coefficient for the log loss, the reverse mass and the two
terms in the work bound. The budget of the recursive call is absent. -/
def allowance (r D₀ : ℝ) :=
  max (fee r) (max (fee r * Path.pairConstant D₀)
    (max logConst (kappaConst * Local.reverseCap)))

theorem allowance_ge (r D₀ : ℝ) : 1 ≤ allowance r D₀ :=
  (fee_ge r).trans (le_max_left _ _)

theorem log_le (r D₀ n : ℝ) : logConst/n^2 ≤ allowance r D₀/n^2 := by
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  exact (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))

theorem exp_le (r D₀ : ℝ) (d : ℕ) {n : ℝ} (hn : 0 < n) :
    mass d n ≤ Real.exp (allowance r D₀/n^2) := by
  refine (mass_bound d hn).trans (Real.exp_le_exp.mpr ?_)
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  exact (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))

theorem scale_le {a b : ℝ} (hle : a ≤ b) : scale a ≤ scale b := by
  unfold scale
  gcongr

theorem price_le (r D₀ : ℝ) {B s h D n : ℝ} {m : ℕ} (hm : (m:ℝ)+1 = n^2)
    (hd : 0 ≤ D) (hs : B-s-h ≤ B) :
    price m n r (Path.pairConstant D₀ * n^8 * scale (B-s)) (D*scale (B-s-h)) ≤
      allowance r D₀ * n^10 * scale (B-s) +
        allowance r D₀ * Real.exp (-√n/(256*r)) * (1+D*scale B) := by
  have hf : fee r ≤ allowance r D₀ := le_max_left _ _
  have hp : fee r * Path.pairConstant D₀ ≤ allowance r D₀ :=
    (le_max_left _ _).trans (le_max_right _ _)
  have ha : 0 < allowance r D₀ := zero_lt_one.trans_le (allowance_ge _ _)
  unfold price
  rw [hm]
  apply add_le_add
  · rw [show fee r * (n^2*(Path.pairConstant D₀ * n^8 * scale (B-s))) =
        fee r * Path.pairConstant D₀ * n^10 * scale (B-s) by ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp (by positivity))
      (scale_pos _).le
  · exact mul_le_mul (mul_le_mul_of_nonneg_right hf (Real.exp_pos _).le)
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (scale_le hs) hd))
      (add_nonneg zero_le_one (mul_nonneg hd (scale_pos _).le)) (by positivity)

end ShortStep
end GaussianTilts
