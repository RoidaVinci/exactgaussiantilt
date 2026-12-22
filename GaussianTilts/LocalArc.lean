module

public import GaussianTilts.LocalHilbert
public import GaussianTilts.LocalScale

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Local

/-! Intervals in the refining tree are indexed from the left, starting at zero.
The ordered pair is (x,y), with y at angle zero and x at π/2. -/

abbrev Pair (d : ℕ) := Space d × Space d
abbrev pairLaw (d : ℕ) := (gaussian d).prod (gaussian d)
variable {d i j : ℕ} {p : Pair d}

def inside (p : Pair d) : Prop := ‖p.1‖^2 + ‖p.2‖^2 ≤ radius d ^ 2
def position (t : ℝ) (p : Pair d) := Real.sin t • p.1 + Real.cos t • p.2
def speed (t : ℝ) (p : Pair d) := Real.cos t • p.1 - Real.sin t • p.2
def rotate (t : ℝ) (p : Pair d) := (position t p, speed t p)
def edge (d i j : ℕ) := (2:ℝ)*j*halfWidth d i
def angle (d i j : ℕ) := edge d i j + halfWidth d i
def node (p : Pair d) (i j : ℕ) := position (edge d i j) p
def center (p : Pair d) (i j : ℕ) := Real.cos (halfWidth d i) • position (angle d i j) p
def velocity (p : Pair d) (i j : ℕ) := speed (angle d i j) p
def ancestor (i j : ℕ) := j / 2^i

theorem inside_measurable (d : ℕ) : MeasurableSet {p : Pair d | inside p} := by
  unfold inside
  measurability

@[fun_prop] theorem position_cont (t : ℝ) : Continuous (position (d := d) t) := by
  unfold position
  fun_prop

@[fun_prop] theorem speed_cont (t : ℝ) : Continuous (speed (d := d) t) := by
  unfold speed
  fun_prop

@[fun_prop] theorem rotate_cont (t : ℝ) : Continuous (rotate (d := d) t) := by
  unfold rotate
  fun_prop

@[fun_prop] theorem center_cont (i j : ℕ) : Continuous (fun p : Pair d => center p i j) := by
  unfold center
  fun_prop

theorem rotate_inv (t : ℝ) : Function.Involutive (rotate (d := d) t) := by
  intro p
  ext1
  · simp only [rotate, position, speed]
    linear_combination (norm := module) (Real.sin_sq_add_cos_sq t) • p.1
  · simp only [rotate, position, speed]
    linear_combination (norm := module) (Real.sin_sq_add_cos_sq t) • p.2

theorem rotate_sq (t : ℝ) (p : Pair d) :
    ‖position t p‖^2 + ‖speed t p‖^2 = ‖p.1‖^2 + ‖p.2‖^2 := by
  rw [position, speed, norm_add_sq_real, norm_sub_sq_real]
  simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    real_inner_smul_left, real_inner_smul_right]
  linear_combination (‖p.1‖^2 + ‖p.2‖^2) * (Real.sin_sq_add_cos_sq t)

theorem rotation_law (t : ℝ) : MeasurePreserving (rotate t) (pairLaw d) (pairLaw d) := by
  refine orthogonal_involution ?_ ?_ (rotate_sq t) (rotate_inv t)
  · intro x y
    ext1 <;> simp only [rotate, position, speed, Prod.fst_add, Prod.snd_add, smul_add] <;> abel
  · intro s x
    ext1 <;> simp [rotate, position, speed, smul_add, smul_sub, smul_smul, mul_comm s]

theorem speed_bound (hp : inside p) (t : ℝ) : ‖speed t p‖ ≤ radius d := by
  have h : 0 ≤ radius d := by unfold radius; positivity
  exact le_of_sq_le_sq (by unfold inside at hp; linarith [rotate_sq t p, sq_nonneg ‖position t p‖]) h

theorem position_lip (hp : inside p) (s t : ℝ) :
    dist (position s p) (position t p) ≤ |s-t| * radius d := by
  have he : position s p - position t p =
      (2 * Real.sin ((s-t)/2)) • speed ((s+t)/2) p := by
    unfold position speed
    rw [add_sub_add_comm, ← sub_smul, ← sub_smul, Real.sin_sub_sin, Real.cos_sub_cos]
    module
  rw [dist_eq_norm, he, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
  have h := Real.abs_sin_le_abs (x := (s-t)/2)
  rw [abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)] at h
  exact mul_le_mul (by linarith) (speed_bound hp _) (norm_nonneg _) (abs_nonneg _)

theorem node_left (p : Pair d) (i j : ℕ) :
    node p i j = center p i j - Real.sin (halfWidth d i) • velocity p i j := by
  have he : edge d i j = angle d i j - halfWidth d i := by simp [angle]
  rw [node, he, center, velocity]
  unfold position speed
  rw [Real.sin_sub, Real.cos_sub]
  module

theorem node_right (p : Pair d) (i j : ℕ) :
    node p i (j+1) = center p i j + Real.sin (halfWidth d i) • velocity p i j := by
  have he : edge d i (j+1) = angle d i j + halfWidth d i := by
    simp only [edge, angle, Nat.cast_add, Nat.cast_one]
    ring
  rw [node, he, center, velocity]
  unfold position speed
  rw [Real.sin_add, Real.cos_add]
  module

theorem left_dist (hd : 0 < d) (hp : inside p) (i j : ℕ) :
    dist (node p i j) (center p i j) ≤ halfWidth d i * radius d := by
  rw [node_left, dist_eq_norm, sub_right_comm, sub_self, zero_sub, norm_neg, norm_smul,
    Real.norm_eq_abs]
  have h := Real.abs_sin_le_abs (x := halfWidth d i)
  rw [abs_of_pos (halfWidth_pos hd i)] at h
  exact mul_le_mul h (speed_bound hp _) (norm_nonneg _) (halfWidth_pos hd i).le

theorem right_dist (hd : 0 < d) (hp : inside p) (i j : ℕ) :
    dist (node p i (j+1)) (center p i j) ≤ halfWidth d i * radius d := by
  rw [node_right, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
  have h := Real.abs_sin_le_abs (x := halfWidth d i)
  rw [abs_of_pos (halfWidth_pos hd i)] at h
  exact mul_le_mul h (speed_bound hp _) (norm_nonneg _) (halfWidth_pos hd i).le

theorem node_first (p : Pair d) : node p 0 0 = p.2 := by simp [node, position, edge]

theorem node_last (hd : 0 < d) (p : Pair d) : node p 0 (coarseCount d) = p.1 := by
  have he : edge d 0 (coarseCount d) = π/2 := by
    unfold edge
    linarith [halfWidth_count hd]
  simp [node, position, he]

theorem node_child_left (p : Pair d) (i j : ℕ) : node p (i+1) (2*j) = node p i j := by
  rw [node, node, edge, edge, halfWidth_succ]
  push_cast
  congr 1
  ring

theorem node_child_right (p : Pair d) (i j : ℕ) :
    node p (i+1) (2*j+1+1) = node p i (j+1) := by
  rw [show 2*j+1+1 = 2*(j+1) by omega, node_child_left]

theorem edge_ancestor (hd : 0 < d) (i j : ℕ) :
    |edge d i j - edge d 0 (ancestor i j)| ≤ 2*halfWidth d 0 - 2*halfWidth d i := by
  have h₁ : (ancestor i j:ℝ)*2^i ≤ (j:ℝ) := by
    unfold ancestor
    exact_mod_cast Nat.div_mul_le_self j (2^i)
  have h₂ : (j:ℝ)+1 ≤ (ancestor i j:ℝ)*2^i + 2^i := by
    unfold ancestor
    exact_mod_cast Nat.lt_div_mul_add (a := j) (b := 2^i) (by positivity)
  have hh := halfWidth_pos hd i
  have hw : halfWidth d 0 = 2^i * halfWidth d i := by
    simp [halfWidth]
    field_simp
  unfold edge
  rw [hw]
  have hk : halfWidth d i ≤ 2^i * halfWidth d i :=
    le_mul_of_one_le_left hh.le (one_le_pow₀ (by norm_num))
  exact abs_le.mpr ⟨by linarith [mul_le_mul_of_nonneg_left h₁ hh.le],
    by linarith [mul_le_mul_of_nonneg_left h₂ hh.le]⟩

theorem center_distance (hd : 0 < d) (hp : inside p) (i j : ℕ) :
    dist (center p 0 (ancestor i j)) (center p i j) ≤ 3*radius d*halfWidth d 0 := by
  have hr : 0 ≤ radius d := by unfold radius; positivity
  have h₁ : dist (node p i j) (node p 0 (ancestor i j)) ≤
      (2*halfWidth d 0 - 2*halfWidth d i)*radius d :=
    (position_lip hp _ _).trans (mul_le_mul_of_nonneg_right (edge_ancestor hd i j) hr)
  have h₂ := left_dist hd hp i j
  have h₃ := left_dist hd hp 0 (ancestor i j)
  rw [dist_comm] at h₂
  rw [dist_comm]
  refine (dist_triangle _ (node p i j) _).trans ?_
  refine (add_le_add h₂ (dist_triangle _ (node p 0 (ancestor i j)) _)).trans ?_
  linarith [mul_nonneg (halfWidth_pos hd i).le hr]

variable {β : Type*} [MeasurableSpace β] {ν : Measure β} [IsProbabilityMeasure ν]
  {l l₀ : Space d → β → ℝ} {δ ξ : ℝ}

def arcSlope (l₀ : Space d → β → ℝ) (δ : ℝ) (p : Pair d) (i j : ℕ) (v : β) :=
  slope l₀ δ (sigma d) (halfWidth d i) (node p i j) (node p i (j+1)) v

omit [MeasurableSpace β] in
theorem arcSlope_children (l₀ : Space d → β → ℝ) (δ : ℝ) (p : Pair d) (i j : ℕ) (v : β) :
    (arcSlope l₀ δ p (i+1) (2*j) v + arcSlope l₀ δ p (i+1) (2*j+1) v)/2 =
      arcSlope l₀ δ p i j v := by
  unfold arcSlope
  rw [node_child_left, node_child_right, halfWidth_succ, child_slopes]

omit [IsProbabilityMeasure ν] in
theorem arcSlope_bound (H : Regular ν l l₀ δ ξ) (hd : 0 < d) (hp : inside p)
    (i j : ℕ) (v : β) : |arcSlope l₀ δ p i j v| ≤ radius d := by
  refine H.slope_bound (halfWidth_pos hd i) (sigma d) ?_ v
  have h₁ := left_dist hd hp i j
  have h₂ := right_dist hd hp i j
  rw [dist_comm] at h₂
  refine (dist_triangle _ (center p i j) _).trans ?_
  linarith

omit [IsProbabilityMeasure ν] in
theorem centers_close (H : Regular ν l l₀ δ ξ) (hd : 0 < d) (hξ : ξ ≤ tol d δ)
    (hp : inside p) (i j : ℕ) (v : β) :
    |l (center p 0 (ancestor i j)) v - l (center p i j) v| ≤ 1 := by
  refine (H.observed_lip _ _ v).trans ?_
  have h₁ := mul_le_mul_of_nonneg_right H.δle
    (dist_nonneg (x := center p 0 (ancestor i j)) (y := center p i j))
  have h₂ := mul_le_mul_of_nonneg_right H.δle (halfWidth_pos hd 0).le
  linarith [tol_initial hd H.δpos hξ, halfWidth_small hd, halfWidth_radius hd,
    center_distance hd hp i j]

/-- The initial slope estimate in Appendix D.2 for the actual Gaussian arc and average over the initial interval. -/
theorem initial_rotation_slope (H : Regular ν l l₀ δ ξ) (hd : 0 < d) (hξ : ξ ≤ tol d δ)
    (hp : inside p) :
    (energy ν (l p.1) - energy ν (l p.2)) / δ - 1 ≤
      (π/2) * ((∑ j ∈ Finset.range (coarseCount d),
        ∫ v, arcSlope l₀ δ p 0 j v ∂ν.tilted (l (center p 0 j))) / (coarseCount d:ℝ)) := by
  have h := initial_slope H hd hξ (node p 0) (center p 0)
    (fun j _ => left_dist hd hp 0 j) (fun j _ => right_dist hd hp 0 j)
  rw [node_last hd, node_first] at h
  exact h

end GaussianTilts.Local
