module

public import Mathlib.Analysis.Real.Pi.Bounds
public import GaussianTilts.LocalInitial

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Local

/-! Numerical scale choices for the local construction in positive dimension. -/

def radius (d : ℕ) := 16 * Real.sqrt d
def coarseCount (d : ℕ) := 25600000*d
def halfWidth (d i : ℕ) := π / (4*(coarseCount d:ℝ)) / (2:ℝ)^i
def sigma (d : ℕ) := 16*Real.sqrt 2*halfWidth d 0
def amp (i : ℕ) := 16*(2:ℝ)^i
def rows (i : ℕ) : ℕ := 1 + 2*(16*2^i)^2
def bias (i : ℕ) := π*amp i/32
def coeff (i : ℕ) := Real.exp (-(amp i)^2 / 125)
def tol (d : ℕ) (δ : ℝ) := δ / (1000000000000*(1+(d:ℝ))^2)

variable {d i : ℕ} {δ ξ : ℝ}
theorem amp_ge (i : ℕ) : 16 ≤ amp i := by
  unfold amp
  exact le_mul_of_one_le_right (by norm_num) (one_le_pow₀ (by norm_num))

theorem amp_pos (i : ℕ) : 0 < amp i := lt_of_lt_of_le (by norm_num) (amp_ge _)

theorem amp_succ (i : ℕ) : amp (i+1) = 2*amp i := by
  unfold amp
  rw [pow_succ]
  ring

theorem bias_zero : bias 0 = π/2 := by
  unfold bias amp
  ring

theorem bias_succ (i : ℕ) : bias (i+1) = 2*bias i := by
  rw [bias, bias, amp_succ]
  ring

theorem rows_real (i : ℕ) : (rows i : ℝ) = 1+2*(amp i)^2 := by
  simp [rows, amp]

theorem rows_ge (i : ℕ) : 1 < rows i := by unfold rows; exact lt_add_of_pos_right _ (by positivity)

theorem rows_pos (i : ℕ) : 0 < rows i := lt_trans Nat.zero_lt_one (rows_ge i)

theorem rows_mono : Monotone rows := by
  intro i j hij
  unfold rows
  gcongr

theorem rt_ge (hd : 0 < d) : 1 ≤ Real.sqrt d :=
  Real.one_le_sqrt.mpr (by exact_mod_cast hd)

theorem rt_le (hd : 0 < d) : Real.sqrt d ≤ (d:ℝ) := by
  have h : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩

theorem radius_ge (hd : 0 < d) : 16 ≤ radius d := by
  unfold radius
  linarith [rt_ge hd]

theorem radius_sq (d : ℕ) : (radius d)^2 = 256*(d:ℝ) := by
  rw [radius, mul_pow, Real.sq_sqrt (by positivity)]
  ring

theorem coarseCount_pos (hd : 0 < d) : 0 < coarseCount d := by
  unfold coarseCount
  positivity

theorem halfWidth_pos (hd : 0 < d) (i : ℕ) : 0 < halfWidth d i := by
  have := coarseCount_pos hd
  unfold halfWidth
  positivity

theorem halfWidth_succ (d i : ℕ) : halfWidth d (i+1) = halfWidth d i / 2 := by
  rw [halfWidth, pow_succ, halfWidth, ← div_div]

theorem halfWidth_le (d i : ℕ) : halfWidth d i ≤ halfWidth d 0 := by
  have hn : 0 ≤ π / (4*(coarseCount d : ℝ)) := by positivity
  rw [halfWidth, halfWidth, pow_zero, div_one]
  exact div_le_self hn (one_le_pow₀ (by norm_num))

theorem halfWidth_count (hd : 0 < d) :
    π/2 = 2*halfWidth d 0*(coarseCount d:ℝ) := by
  have h := coarseCount_pos hd
  unfold halfWidth
  field_simp
  ring

theorem halfWidth_mul (hd : 0 < d) :
    halfWidth d 0 * (d:ℝ) = π/102400000 := by
  simp [halfWidth, coarseCount]
  field_simp
  ring

theorem halfWidth_radius (hd : 0 < d) : halfWidth d 0 * radius d ≤ 1/1000000 := by
  have h := mul_le_mul_of_nonneg_left (rt_le hd) (halfWidth_pos hd 0).le
  rw [radius]
  linarith [halfWidth_mul hd, Real.pi_lt_four]

theorem halfWidth_small (hd : 0 < d) : halfWidth d 0 ≤ 1/1000000 := by
  have h := mul_le_mul_of_nonneg_left (rt_ge hd) (halfWidth_pos hd 0).le
  have h' := halfWidth_radius hd
  unfold radius at h'
  linarith

theorem sigma_pos (hd : 0 < d) : 0 < sigma d := by
  have := halfWidth_pos hd 0
  unfold sigma
  positivity

theorem width_rows (d i : ℕ) : halfWidth d i * Real.sqrt ((rows i:ℝ)-1) = sigma d := by
  rw [rows_real, add_sub_cancel_left, Real.sqrt_mul (by norm_num), Real.sqrt_sq (amp_pos i).le]
  simp only [halfWidth, sigma, pow_zero, div_one, amp]
  field_simp

theorem exists_level (d : ℕ) : ∃ i : ℕ, Real.sqrt d ≤ (2:ℝ)^i := by
  obtain ⟨i,h⟩ := pow_unbounded_of_one_lt (Real.sqrt d) (by norm_num : (1:ℝ) < 2)
  exact ⟨i,h.le⟩

def lastLevel (d : ℕ) := Nat.find (exists_level d)

theorem radius_le_last (d : ℕ) : radius d ≤ amp (lastLevel d) :=
  mul_le_mul_of_nonneg_left (Nat.find_spec (exists_level d)) (by norm_num)

theorem amp_lt_radius (hi : i < lastLevel d) : amp i < radius d :=
  mul_lt_mul_of_pos_left (lt_of_not_ge (Nat.find_min (exists_level d) hi)) (by norm_num)

theorem levels_le (hd : 0 < d) (hi : i ≤ lastLevel d) :
    (2:ℝ)^i ≤ 2*Real.sqrt d := by
  refine (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hi).trans ?_
  cases h : lastLevel d with
  | zero => rw [pow_zero]; linarith [rt_ge hd]
  | succ j =>
    have hj : j < lastLevel d := by omega
    rw [pow_succ]
    have hb : (2:ℝ)^j < Real.sqrt d := lt_of_not_ge (Nat.find_min (exists_level d) hj)
    linarith

theorem tol_step (hd : 0 < d) (hδ : 0 < δ) (hξ : ξ ≤ tol d δ) (hi : i ≤ lastLevel d) :
    ξ ≤ δ*halfWidth d i / (100*(1 + radius d)) := by
  have hrt := rt_ge hd
  have hc := coarseCount_pos hd
  have hN : 100 * (1 + radius d) * (2:ℝ)^i ≤ 3400*(d:ℝ) := by
    have hb : 1 + radius d ≤ 17*Real.sqrt d := by unfold radius; linarith
    refine (mul_le_mul (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 100))
      (levels_le hd hi) (by positivity) (by positivity)).trans_eq ?_
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg d)]
  have hR : 0 < radius d := by linarith [radius_ge hd]
  refine hξ.trans ?_
  unfold tol
  rw [show halfWidth d i = halfWidth d 0 / 2^i by simp [halfWidth]]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  rw [← mul_div_assoc, div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < (2:ℝ)^i)]
  have ha : 3400*(d:ℝ) ≤ halfWidth d 0 * (1000000000000*(1+(d:ℝ))^2) := by
    have hb : (d:ℝ)^2 ≤ (1+(d:ℝ))^2 := by gcongr; linarith
    have hπ := mul_lt_mul_of_pos_right Real.pi_gt_three (by positivity : 0 < (d:ℝ))
    have h' := congrArg (fun z => z*(d:ℝ)) (halfWidth_mul hd)
    linarith [mul_le_mul_of_nonneg_left hb (halfWidth_pos hd 0).le]
  linarith [mul_le_mul_of_nonneg_left (hN.trans ha) hδ.le]

theorem tol_initial (hd : 0 < d) (hδ : 0 < δ) (hξ : ξ ≤ tol d δ) :
    ξ ≤ δ*halfWidth d 0 / 100 := by
  refine (tol_step hd hδ hξ (Nat.zero_le _)).trans ?_
  have hR := radius_ge hd
  have hh := halfWidth_pos hd 0
  exact div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)

theorem arcBound_le (hd : 0 < d) (hδ : 0 < δ) (hξ : ξ ≤ tol d δ) :
    arcBound d δ ξ (sigma d) (halfWidth d 0) (radius d) ≤ 39*δ*halfWidth d 0*Real.sqrt d := by
  have hs : Real.sqrt 2 ≤ (1.42:ℝ) := Real.sqrt_le_iff.mpr (by norm_num)
  have hh := halfWidth_pos hd 0
  unfold arcBound radius sigma
  linarith [tol_initial hd hδ hξ, mul_pos hδ hh,
    mul_le_mul_of_nonneg_left (rt_ge hd) (mul_pos hδ hh).le,
    mul_le_mul_of_nonneg_left hs
      (show 0 ≤ δ*halfWidth d 0*Real.sqrt d by positivity)]

/-- The complete dimension-free numerical loss in (11). -/
theorem initial_loss_le (hd : 0 < d) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hξ₀ : 0 ≤ ξ) (hξ : ξ ≤ tol d δ) :
    2*sigma d*Real.sqrt d + 2*ξ/δ +
      (π/2)*(arcBound d δ ξ (sigma d) (halfWidth d 0) (radius d))^2 /
      (4*halfWidth d 0*δ) ≤ (0.000021:ℝ) := by
  have hh := halfWidth_pos hd 0
  have hs := sigma_pos hd
  have hR : 0 ≤ radius d := by linarith [radius_ge hd]
  have hb := arcBound_le hd hδ hξ
  have hn : 0 ≤ arcBound d δ ξ (sigma d) (halfWidth d 0) (radius d) := by
    unfold arcBound
    positivity
  have hb₂ := pow_le_pow_left₀ hn hb 2
  have hsq : (39*δ*halfWidth d 0*Real.sqrt d)^2 =
      1521*δ^2*(halfWidth d 0)^2*d := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    ring
  rw [hsq] at hb₂
  have h₁ : (π/2)*(arcBound d δ ξ (sigma d) (halfWidth d 0) (radius d))^2 /
      (4*halfWidth d 0*δ) ≤ 600 * halfWidth d 0 * (d:ℝ) := by
    rw [div_le_iff₀ (by positivity : 0 < 4*halfWidth d 0*δ)]
    have h₁ := mul_le_mul (show π/2 ≤ (3.15:ℝ)/2 by linarith [Real.pi_lt_d2]) hb₂
      (sq_nonneg _) (by norm_num)
    have h₂ := mul_le_mul_of_nonneg_right (show δ^2 ≤ δ by nlinarith)
      (show 0 ≤ (halfWidth d 0)^2 * (d:ℝ) by positivity)
    linarith [show 0 ≤ δ*(halfWidth d 0)^2*(d:ℝ) by positivity]
  have h₂ : 2*ξ/δ ≤ halfWidth d 0/50 := by
    rw [div_le_iff₀ hδ]
    linarith [tol_initial hd hδ hξ]
  have h₃ : 2*sigma d*Real.sqrt d ≤ 46 * halfWidth d 0 * (d:ℝ) := by
    have hb : Real.sqrt 2 ≤ (1.42:ℝ) := Real.sqrt_le_iff.mpr (by norm_num)
    have hm := mul_le_mul hb (rt_le hd) (Real.sqrt_nonneg _) (by norm_num)
    unfold sigma
    linarith [mul_le_mul_of_nonneg_left hm hh.le, mul_pos hh (by positivity : 0 < (d:ℝ))]
  have h₄ : halfWidth d 0 ≤ halfWidth d 0*(d:ℝ) :=
    le_mul_of_one_le_right hh.le (by exact_mod_cast hd)
  linarith [halfWidth_mul hd, Real.pi_lt_d2]

variable {β : Type*} [MeasurableSpace β] {ν : Measure β} [IsProbabilityMeasure ν]
  {l l₀ : Space d → β → ℝ}

/-- The initial slope estimate in Appendix D.2 for adjacent arcs of the prescribed width and radius.
The stronger numerical comparison also follows by replacing 1 with 0.000021. -/
theorem initial_slope (H : Regular ν l l₀ δ ξ) (hd : 0 < d) (hξ : ξ ≤ tol d δ)
    (z u : ℕ → Space d)
    (ha : ∀ i < coarseCount d, dist (z i) (u i) ≤ halfWidth d 0 * radius d)
    (hb : ∀ i < coarseCount d, dist (z (i+1)) (u i) ≤ halfWidth d 0 * radius d) :
    (energy ν (l (z (coarseCount d))) - energy ν (l (z 0))) / δ - 1 ≤
      (π/2) * ((∑ i ∈ Finset.range (coarseCount d),
        averageSlope ν l l₀ δ (sigma d) (halfWidth d 0) (z i) (z (i+1)) (u i)) /
          (coarseCount d : ℝ)) := by
  have hsum := H.initial_average (sigma_pos hd).le (halfWidth_pos hd 0) (coarseCount_pos hd)
    z u ha hb (halfWidth_count hd)
  exact le_trans (sub_le_sub_left ((initial_loss_le hd H.δpos H.δle H.ξnonneg hξ).trans
    (by norm_num : (0.000021:ℝ) ≤ 1)) _) hsum

end GaussianTilts.Local
