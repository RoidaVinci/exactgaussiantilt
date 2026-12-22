module

public import GaussianTilts.LatencyGrid
public import GaussianTilts.LocalSigns

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Latency

open Local (sign Signs Columns mix reconstruct)

abbrev Index (l : Lot) := Option (Option (Fin l.m))
abbrev Cloud (l : Lot) (E : Type) := Columns (Index l) E

def scatter (l : Lot) (i : Fin l.N) := √(1-mid l i)
def bridge (l : Lot) (i : Fin l.N) := l.M * gap l i / scatter l i

theorem scatter_pos (l : Lot) (i : Fin l.N) : 0 < scatter l i :=
  sqrt_pos.mpr (sub_pos.mpr (mid_lt l i))
theorem scatter_sq (l : Lot) (i : Fin l.N) : scatter l i ^ 2 = 1-mid l i :=
  sq_sqrt (sub_nonneg.mpr (mid_lt l i).le)
theorem bridge_pos (l : Lot) (i : Fin l.N) : 0 < bridge l i :=
  div_pos (mul_pos (by exact_mod_cast l.Mpos) (gap_pos l i)) (scatter_pos l i)
theorem bridge_le (l : Lot) (i : Fin l.N) : bridge l i ≤ scatter l i := by
  rw [bridge, div_le_iff₀ (scatter_pos _ _), ← sq, scatter_sq]
  exact gap_bound _ _
theorem bridge_sq (l : Lot) (i : Fin l.N) : 0 ≤ 1-mid l i - bridge l i ^ 2 := by
  rw [← scatter_sq]
  exact sub_nonneg.mpr (pow_le_pow_left₀ (bridge_pos l i).le (bridge_le l i) _)

/-- Unit row reconstructing the proposed point. -/
def mode (l : Lot) (i : Fin l.N) (s : Signs l.m) : Index l → ℝ
  | none => √(mid l i)
  | some none => 0
  | some (some t) => scatter l i / l.M * sign (s t)

/-- For each column query both signs, then choose the preferred signs
from the replies. The column query points are independent of the signs. -/
def readout (l : Lot) (i : Fin l.N) (t : Fin l.m) (b : Bool) : Index l → ℝ
  | none => √(mid l i)
  | some none => √(1-mid l i - bridge l i ^ 2)
  | some (some u) => if t = u then sign b * bridge l i else 0

theorem mode_unit (l : Lot) (i : Fin l.N) (s : Signs l.m) :
    ∑ n, mode l i s n ^ 2 = 1 := by
  have a : (0:ℝ) < l.M := by exact_mod_cast l.Mpos
  rw [Fintype.sum_option, Fintype.sum_option]
  simp only [mode, sq_sqrt (mid_nonneg _ _), mul_pow, Local.sign_sq, mul_one,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    div_pow, scatter_sq, Lot.cm]
  field_simp
  ring

theorem readout_unit (l : Lot) (i : Fin l.N) (t : Fin l.m) (b : Bool) :
    ∑ n, readout l i t b n ^ 2 = 1 := by
  rw [Fintype.sum_option, Fintype.sum_option]
  simp [readout, sq_sqrt (mid_nonneg _ _), sq_sqrt (bridge_sq _ _),
    ite_pow, mul_pow]

def correlation (l : Lot) (i : Fin l.N) (s : Signs l.m) (t : Fin l.m) (b : Bool) :=
  if s t = b then right l i else left l i

theorem correlation_dot (l : Lot) (i : Fin l.N) (s : Signs l.m) (t : Fin l.m) (b : Bool) :
    ∑ n, readout l i t b n * mode l i s n = correlation l i s t b := by
  have a : (0:ℝ) < l.M := by exact_mod_cast l.Mpos
  have d := scatter_pos l i
  have w : bridge l i * (scatter l i / l.M) = gap l i := by unfold bridge; field_simp
  rw [Fintype.sum_option, Fintype.sum_option]
  simp [readout, mode, ← sq, sq_sqrt (mid_nonneg _ _), ite_mul]
  unfold correlation
  cases b <;> cases s t <;>
    simp only [Local.sign_false, Local.sign_true, Bool.false_eq_true, Bool.true_eq_false,
      ite_true, ite_false, one_mul, neg_mul, mul_one, mul_neg, neg_neg, w] <;>
    unfold mid gap <;> ring

theorem correlation_range (l : Lot) (i : Fin l.N) (s : Signs l.m) (t : Fin l.m) (b : Bool) :
    corr l.j ≤ correlation l i s t b ∧ correlation l i s t b < 1 := by
  unfold correlation
  split <;> constructor <;>
    linarith [left_bound l i, right_bound l i, corr_lt (l.j+1), ordered l i]

end GaussianTilts.Latency
