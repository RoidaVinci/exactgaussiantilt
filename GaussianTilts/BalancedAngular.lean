module
public import GaussianTilts.BalancedSector
public import GaussianTilts.BalancedScreenGap
public import GaussianTilts.BalancedScalar

@[expose] public section

/-! Reduction of the angular screen estimates to scalar inequalities at rational test points. -/

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal BigOperators
noncomputable section
namespace GaussianTilts.Paper.Balanced.Wrapper

open Arc

variable {d : ℕ} {f : E d → ℝ}

open scoped NNReal
set_option maxHeartbeats 500000

def directionCap (n : ℕ) (i : Fin 8) := cosCap i + if n = 16 then cosCap i.rev/16 else 0

def anglePrice (b : Bool) (n : ℕ) (i : Fin 8) :=
  psi ((height n - directionCap n i * drift (halfCount fast 0) (tilt 0 b)) / diameter n)

def angular (b : Bool) (n : ℕ) := 𝔼 i, anglePrice b n i

theorem directionCap_nonneg (n : ℕ) (i : Fin 8) : 0 ≤ directionCap n i := by
  have hc (j : Fin 8) : 0 ≤ cosCap j := by fin_cases j <;> norm_num [cosCap]
  exact add_nonneg (hc i) (by split <;> first | exact div_nonneg (hc _) (by norm_num) | exact le_rfl)

theorem directionCap_upper (hd : 0 < d) (n : ℕ) (j : Fin (intervals d)) :
    directional n (angle d 0 j) ≤ directionCap n (sector j) := by
  obtain ⟨⟨_,hc⟩,_,hs⟩ := sector_bounds hd j
  unfold directional directionCap
  refine add_le_add hc ?_
  split
  · exact div_le_div_of_nonneg_right hs (by norm_num)
  exact le_rfl

theorem height_cert {n : ℕ} {H : ℝ} (hn : 0 < n) (h : exp (H-4.25) ≤ n/16) :
    H ≤ height n := by
  have hp : 0 < (n:ℝ) := by positivity
  have hh : exp (log (16/(n:ℝ)) + (H - 4.25)) ≤ 1 := by
    rw [exp_add,exp_log (by positivity)]
    exact (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq (by field_simp)
  unfold height
  linarith [exp_le_one_iff.mp hh]

theorem diameter_cert {n : ℕ} {D : ℝ} (hD : 0 ≤ D) (h : 1 + 1/(n:ℝ) ≤ D^2) :
    (diameter n:ℝ) ≤ D := by rw [diameter_val]; exact sqrt_le_iff.mpr ⟨hD,h⟩

theorem angle_price_le {b : Bool} {n : ℕ} {i : Fin 8} {L H D t u : ℝ}
    (hl : drift (halfCount fast 0) (tilt 0 b) ≤ L)
    (hh : H ≤ height n) (hd : (diameter n:ℝ) ≤ D)
    (ht : 0 ≤ t) (hv : t*D ≤ H-directionCap n i * L) (hu : psi t ≤ u) :
    anglePrice b n i ≤ u := by
  unfold anglePrice
  refine le_trans (psi_anti ?_) hu
  rw [le_div_iff₀ (show (0:ℝ) < diameter n by exact_mod_cast diameter_pos n)]
  exact (mul_le_mul_of_nonneg_left hd ht).trans (hv.trans
    (sub_le_sub hh (mul_le_mul_of_nonneg_left hl (directionCap_nonneg n i))))

theorem angular_bound (b : Bool) (n : ℕ) (v : Fin 8 → ℝ) {B : ℝ}
    (h : ∀ i, anglePrice b n i ≤ v i) (hb : (∑ i, v i) / 8 ≤ B) :
    angular b n ≤ B := by
  refine (Finset.expect_le_expect (s := Finset.univ) (fun i _ => h i)).trans ?_
  rw [Fintype.expect_eq_sum_div_card,Fintype.card_fin,Nat.cast_ofNat]
  exact hb

end GaussianTilts.Paper.Balanced.Wrapper
