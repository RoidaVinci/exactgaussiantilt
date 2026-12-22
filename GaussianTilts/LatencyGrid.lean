module

public import GaussianTilts.LatencySize

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Latency

def chance (i : ℕ) := (1/2:ℝ)^(i+1)
theorem chance_pos (i : ℕ) : 0 < chance i := by unfold chance; positivity
def Lot.offer (l : Lot) := chance l.k * chance l.j / l.N
theorem Lot.offer_pos (l : Lot) : 0 < l.offer :=
  div_pos (mul_pos (chance_pos _) (chance_pos _)) (by exact_mod_cast l.Npos)

theorem Lot.enough (l : Lot) {H : ℝ} (hH : H ≤ l.k) :
    exp H ≤ exp ((l.m:ℝ)/4) * l.offer := by
  have m : (1024:ℝ) ≤ l.m := by exact_mod_cast (by have := l.mlo; have := l.pos; omega :
    1024 ≤ l.m)
  have a : (l.N:ℝ) ≤ 8 * l.m := by
    have b : (l.N:ℝ)^2 = 65536 * (l.m:ℝ) := by exact_mod_cast l.Nsq
    nlinarith only [b, m]
  have b : (l.N:ℝ) ≤ exp (l.m / 5) := by
    rw [show (l.m:ℝ)/5 = l.m/10 + l.m/10 by ring, exp_add]
    nlinarith [add_one_le_exp (l.m/10:ℝ)]
  have c : exp H ≤ exp ((l.k:ℝ)) := exp_le_exp.mpr hH
  have d (n : ℕ) : (2:ℝ)^(n+1) ≤ exp ((n:ℝ)+1) := by
    convert pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2)
      (by linarith [add_one_le_exp 1] : 2 ≤ exp 1) (n+1) using 1
    rw [← exp_natCast_mul]; simp
  have n : (0:ℝ) < l.N := by exact_mod_cast l.Npos
  have w : (1024:ℝ)*((l.k:ℝ)+l.j+1) ≤ l.m := by rw [← l.cLen]; exact_mod_cast l.mlo
  unfold offer chance
  rw [div_pow, div_pow, one_pow, one_pow]
  field_simp
  have u := mul_le_mul (mul_le_mul c (d l.k) (by positivity) (by positivity))
    (mul_le_mul (d l.j) b (by positivity) (by positivity)) (by positivity) (by positivity)
  rw [← exp_add, ← exp_add, ← exp_add] at u
  convert u.trans (exp_le_exp.mpr (by linarith : _ ≤ (l.m:ℝ)/4)) using 1
  ring

/-- Equally spaced correlations between adjacent coarse levels. -/
def vertex (l : Lot) (i : ℕ) := corr l.j + i * ((corr (l.j+1) - corr l.j)/l.N)
def left (l : Lot) (i : Fin l.N) := vertex l i.val
def right (l : Lot) (i : Fin l.N) := vertex l (i.val+1)
def mid (l : Lot) (i : Fin l.N) := (left l i + right l i)/2
def gap (l : Lot) (i : Fin l.N) := (right l i - left l i)/2

theorem vertex_zero (l : Lot) : vertex l 0 = corr l.j := by simp [vertex]
theorem vertex_end (l : Lot) : vertex l l.N = corr (l.j+1) := by
  rw [vertex, mul_div_cancel₀ _ (by exact_mod_cast l.Npos.ne')]
  ring
theorem vertex_strict (l : Lot) : StrictMono (vertex l) := by
  have a := div_pos (sub_pos.mpr (corr_step l.j)) (show (0:ℝ)<l.N by exact_mod_cast l.Npos)
  intro i j h
  exact add_lt_add_right (mul_lt_mul_of_pos_right (by exact_mod_cast h) a) _
theorem vertex_range (l : Lot) {i : ℕ} (hi : i ≤ l.N) :
    corr l.j ≤ vertex l i ∧ vertex l i ≤ corr (l.j+1) := by
  rw [← vertex_zero, ← vertex_end]
  exact ⟨(vertex_strict l).monotone (Nat.zero_le _), (vertex_strict l).monotone hi⟩
theorem left_bound (l : Lot) (i : Fin l.N) : corr l.j ≤ left l i :=
  (vertex_range l i.isLt.le).1
theorem right_bound (l : Lot) (i : Fin l.N) : right l i ≤ corr (l.j+1) :=
  (vertex_range l i.isLt).2
theorem ordered (l : Lot) (i : Fin l.N) : left l i < right l i :=
  vertex_strict l (Nat.lt_succ_self i.val)
theorem mid_nonneg (l : Lot) (i : Fin l.N) : 0 ≤ mid l i := by
  unfold mid
  linarith [left_bound l i, corr_nonneg l.j, ordered l i]
theorem mid_lt (l : Lot) (i : Fin l.N) : mid l i < 1 := by
  unfold mid
  linarith [right_bound l i, corr_lt (l.j+1), ordered l i]
theorem gap_pos (l : Lot) (i : Fin l.N) : 0 < gap l i :=
  div_pos (sub_pos.mpr (ordered l i)) (by norm_num)
theorem gap_bound (l : Lot) (i : Fin l.N) : l.M * gap l i ≤ 1 - mid l i := by
  have n : (0:ℝ) < l.N := by exact_mod_cast l.Npos
  have u : (l.N:ℝ)*(right l i - left l i) = corr (l.j+1)-corr l.j := by
    unfold left right vertex
    push_cast
    field_simp
    ring
  rw [l.cN] at u
  have w : corr (l.j+1)-corr l.j ≤ 512*(1-corr (l.j+1)) := by
    unfold corr
    rw [decay_step]
    linarith [decay_pos l.j]
  unfold gap mid
  linarith [ordered l i, right_bound l i]

end GaussianTilts.Latency
