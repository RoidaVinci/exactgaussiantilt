module

public import GaussianTilts.LatencyReciprocal
public import GaussianTilts.LatencyPair
public import GaussianTilts.Additional

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Latency.Bounded

open Paper (E Search Lip)
open Paper.Search (H base budget)

abbrev Site (d : ℕ) := E d × E d
def threshold (a : ℝ) := 1 + 1000000000000/a
def pace (K : ℕ) (a : ℝ) := min (1/(8*K:ℝ)) (a/(20000000000*K:ℝ))
def stamina (K : ℕ) (a L : ℝ) := pace K a / (max 1 L)^2
def gain (a L y : ℝ) := a * ((⌈y⌉₊:ℝ)/(max 1 L)^2)

theorem threshold_pos {a : ℝ} (ha : 0 < a) : 0 < threshold a := by
  unfold threshold
  positivity

theorem pace_pos {a : ℝ} {K : ℕ} (hk : 0 < K) (ha : 0 < a) : 0 < pace K a := by
  unfold pace
  positivity

theorem stamina_pos {a L : ℝ} {K : ℕ} (hk : 0 < K) (ha : 0 < a) :
    0 < stamina K a L :=
  div_pos (pace_pos hk ha) (by have := le_max_left (1:ℝ) L; positivity)

theorem square_ge (L : ℝ) : 1 ≤ (max 1 L)^2 := one_le_pow₀ (le_max_left 1 L)

variable {d K : ℕ} {f : E d → ℝ} {a c L B : ℝ} {z : Site d} {S : Search d}

theorem H_large (ha : 0 < a) (hB : threshold a ≤ B) (hz : z ∈ Paper.Search.high L B f) :
    1 ≤ H f z := by
  have ht : 1 ≤ threshold a := le_add_of_nonneg_right (by positivity)
  exact (ht.trans hB).trans ((le_mul_of_one_le_right
    ((threshold_pos ha).le.trans hB) (square_ge L)).trans (le_of_lt hz))

theorem gain_large (ha : 0 < a) (hB : threshold a ≤ B) (hz : z ∈ Paper.Search.high L B f) :
    1000000000000 ≤ gain a L (H f z) := by
  have h : B ≤ (⌈H f z⌉₊:ℝ)/(max 1 L)^2 :=
    (le_div_iff₀ (zero_lt_one.trans_le (square_ge L))).mpr ((le_of_lt hz).trans (Nat.le_ceil _))
  unfold gain
  rw [mul_comm,← div_le_iff₀ ha]
  exact le_trans (le_add_of_nonneg_left zero_le_one) (hB.trans h)

theorem burst (hk : 0 < K) (ha : 0 < a) (hB : threshold a ≤ B)
    (hz : z ∈ Paper.Search.high L B f) (j : ℕ) :
    stamina K a L * budget K f z j ≤ priceCap (gain a L (H f z)) j := by
  have ht := pace_pos hk ha
  have hs := zero_lt_one.trans_le (square_ge L)
  have hw : (1:ℝ) ≤ ⌈H f z⌉₊ := (H_large ha hB hz).trans (Nat.le_ceil _)
  have hn : (0:ℝ) < K := by exact_mod_cast hk
  have h : (⌈H f z⌉₊:ℝ) + j + 1 ≤ 2*⌈H f z⌉₊*((j:ℝ)+1) := by
    nlinarith [Nat.cast_nonneg (α:=ℝ) j]
  have hp : pace K a ≤ a/(20000000000*K:ℝ) := min_le_right _ _
  unfold budget stamina
  push_cast
  refine (mul_le_mul (div_le_div_of_nonneg_right hp hs.le)
    (mul_le_mul_of_nonneg_left h hn.le) (by positivity) (by positivity)).trans_eq ?_
  unfold priceCap gain
  field_simp
  norm_num

theorem burst_mean (hk : 0 < K) (ha : 0 < a) (hB : threshold a ≤ B)
    (hz : z ∈ Paper.Search.high L B f) (j : ℕ) :
    stamina K a L * budget K f z j ≤ (H f z+j+2)/8 := by
  have ht := pace_pos hk ha
  have hs := square_ge L
  have hp : stamina K a L ≤ 1/(8*K:ℝ) :=
    (div_le_self ht.le hs).trans (min_le_left _ _)
  have h := Nat.ceil_lt_add_one (by linarith [H_large ha hB hz] : 0 ≤ H f z)
  unfold budget
  push_cast
  refine (mul_le_mul_of_nonneg_right hp (by positivity)).trans ?_
  have hn : (0:ℝ) < K := by exact_mod_cast hk
  rw [show (1/(8*K:ℝ))*(K*((⌈H f z⌉₊:ℝ)+j+1)) = ((⌈H f z⌉₊:ℝ)+j+1)/8 by field_simp]
  linarith

theorem geometric_bridge {h j w : ℝ} (hh : 0 ≤ h) (hj : 0 ≤ j)
    (hw : w ≤ (h+j+2)/8) :
    xp h * (xp w + 1) ≤ xp (4*h+2) + xp j := by
  have a : h + w ≤ (2*h+1)+j/2 := by linarith
  have b : h ≤ (2*h+1)+j/2 := by linarith
  rw [mul_add,mul_one,xp_mul]
  refine (add_le_add (xp_mono a) (xp_mono b)).trans ?_
  simp only [xp]
  rw [← ENNReal.ofReal_add (exp_pos _).le (exp_pos _).le,
      ← ENNReal.ofReal_add (exp_pos _).le (exp_pos _).le]
  apply ENNReal.ofReal_le_ofReal
  have e := sq_nonneg (exp (2*h+1)-exp (j/2))
  rw [sub_sq,mul_assoc 2,← exp_add,sq,sq,← exp_add,← exp_add,
    show (2*h+1)+(2*h+1) = 4*h+2 by ring, show j/2+j/2 = j by ring] at e
  linarith

end GaussianTilts.Latency.Bounded
