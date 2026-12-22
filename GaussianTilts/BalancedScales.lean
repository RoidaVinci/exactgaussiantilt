module

public import GaussianTilts.Additional
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

/-! Uniform scale bounds and the strict increase of the discrete Brownian clock. -/

open MeasureTheory ProbabilityTheory Real
noncomputable section
namespace GaussianTilts.Paper.Balanced.Arc

variable {d : ℕ} {P : Parameters}

structure Basic (P : Parameters) : Prop where
  lower : 22 ≤ P.halfBase
  upper : P.halfBase ≤ 30
  plain : 0 < P.plain
  first : 0 < P.first
  second : 0 < P.second
  initial : 3.5 ≤ P.initial
  mass : 0 < P.κ

theorem original_basic : Basic original := by constructor <;> norm_num [original]
theorem fast_basic : Basic fast := by constructor <;> norm_num [fast]

theorem intervals_pos (hd : 0 < d) : 0 < intervals d := by
  unfold intervals
  positivity

theorem intervals_lo (d : ℕ) : 4096 * √(d:ℝ) ≤ intervals d := by
  unfold intervals
  push_cast
  linarith [Nat.le_ceil (32 * √(d:ℝ))]

theorem sqrt_ge_one (hd : 0 < d) : 1 ≤ √(d:ℝ) :=
  one_le_sqrt.mpr (by exact_mod_cast hd)

theorem intervals_hi (hd : 0 < d) : (intervals d:ℝ) ≤ 4224 * √(d:ℝ) := by
  unfold intervals
  push_cast
  linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ 32 * √(d:ℝ)),sqrt_ge_one hd]

theorem width_pos (hd : 0 < d) (i : ℕ) : 0 < width d i := by
  have := intervals_pos hd
  unfold width
  positivity

theorem width_succ (d i : ℕ) : width d (i+1) = width d i / 2 := by
  rw [width,width,pow_succ,div_div,mul_assoc (4 * (intervals d:ℝ))]

theorem width_mul (hd : 0 < d) : 2 * width d 0 * intervals d = π/2 := by
  have := intervals_pos hd
  unfold width
  field_simp
  norm_num

theorem width_small (hd : 0 < d) (i : ℕ) : width d i ≤ 0.001 := by
  have hi : (4096:ℝ) ≤ intervals d := by linarith [intervals_lo d,sqrt_ge_one hd]
  have h := intervals_pos hd
  rw [width,div_le_iff₀ (by positivity)]
  have hb := le_mul_of_one_le_right (by positivity : (0:ℝ) ≤ 4 * intervals d)
    (one_le_pow₀ (n := i) (by norm_num : (1:ℝ) ≤ 2))
  linarith only [hb,hi,Real.pi_lt_d2]

theorem sin_lo (hd : 0 < d) (i : ℕ) : 0.99 * width d i ≤ sin (width d i) := by
  have ha := (width_pos hd i).le
  have hb := width_small hd i
  have hc := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hb 2) ha
  linarith only [ha,hc,Real.sin_ge_sub_cube ha]

theorem sin_pos (hd : 0 < d) (i : ℕ) : 0 < sin (width d i) :=
  lt_of_lt_of_le (mul_pos (by norm_num) (width_pos hd i)) (sin_lo hd i)

theorem halfCount_pos (P : Parameters) (i : ℕ) : 0 < halfCount P i := by
  unfold halfCount
  omega

theorem size_ge (P : Parameters) (i : ℕ) : 4 ≤ size P i := by
  unfold size halfCount
  omega

theorem size_pos (P : Parameters) (i : ℕ) : 0 < size P i :=
  lt_of_lt_of_le (by decide) (size_ge P i)

theorem size_formula (P : Parameters) (i : ℕ) :
    (size P i:ℝ) = 2 * P.halfBase * ((2:ℝ)^i)^2 + 4 := by
  unfold size halfCount
  push_cast
  rw [← pow_mul, mul_comm i 2,pow_mul]
  ring

theorem size_next (P : Parameters) (i : ℕ) :
    (size P (i+1):ℝ) = 4 * size P i - 12 := by
  rw [size_formula,size_formula,pow_succ]
  ring

theorem size_lo (hp : Basic P) (i : ℕ) :
    6.6 * (2:ℝ)^i ≤ √(size P i:ℝ) := by
  apply Real.le_sqrt_of_sq_le
  rw [size_formula]
  have he : (22:ℝ) ≤ P.halfBase := by exact_mod_cast hp.lower
  linarith [mul_le_mul_of_nonneg_right he (sq_nonneg ((2:ℝ)^i)),sq_nonneg ((2:ℝ)^i)]

theorem size_hi (hp : Basic P) (i : ℕ) :
    √(size P i:ℝ) ≤ 8 * (2:ℝ)^i := by
  refine sqrt_le_iff.mpr ⟨by positivity,?_⟩
  rw [size_formula]
  have he : (P.halfBase:ℝ) ≤ 30 := by exact_mod_cast hp.upper
  linarith [mul_le_mul_of_nonneg_right he (sq_nonneg ((2:ℝ)^i)),
    one_le_pow₀ (n := 2) (one_le_pow₀ (n := i) (by norm_num : (1:ℝ) ≤ 2))]

theorem scale_lo (hp : Basic P) (hd : 0 < d) (i : ℕ) :
    0.001 / √(d:ℝ) ≤ scale P d i := by
  have hi := intervals_pos hd
  have hw := width_pos hd i
  have hx := mul_le_mul (size_lo hp i) (sin_lo hd i) (by positivity) (by positivity)
  refine le_trans ?_ hx
  unfold width
  field_simp
  linarith only [intervals_hi hd,mul_le_mul_of_nonneg_right pi_gt_d2.le
    (sqrt_nonneg (d:ℝ)),Real.sqrt_pos.mpr (by positivity : 0 < (d:ℝ))]

theorem scale_hi (hp : Basic P) (hd : 0 < d) (i : ℕ) :
    scale P d i ≤ 0.0016 / √(d:ℝ) := by
  have hi := intervals_pos hd
  have hw := width_pos hd i
  have hx := mul_le_mul (size_hi hp i) (Real.sin_le hw.le) (sin_pos hd i).le (by positivity)
  refine le_trans hx ?_
  unfold width
  field_simp
  linarith only [intervals_lo d,mul_le_mul_of_nonneg_right pi_lt_d2.le
    (sqrt_nonneg (d:ℝ)),Real.sqrt_pos.mpr (by positivity : 0 < (d:ℝ))]

theorem sigma_le (hd : 0 < d) (P : Parameters) (i : ℕ) :
    sigma P d i ≤ scale P d i :=
  mul_le_mul_of_nonneg_right (sqrt_le_sqrt (sub_le_self _ zero_le_one)) (sin_pos hd i).le

theorem sigma_sq (P : Parameters) (d i : ℕ) :
    sigma P d i ^ 2 = ((size P i:ℝ) - 1) * sin (width d i) ^ 2 := by
  have hi : (4:ℝ) ≤ size P i := by exact_mod_cast size_ge P i
  rw [sigma,mul_pow,sq_sqrt (by linarith)]

theorem clock_identity (P : Parameters) (d i : ℕ) :
    sigma P d i ^2 - sigma P d (i+1)^2 =
      sin (width d (i+1))^2 * (9 - 4*(size P i - (1:ℝ))*sin (width d (i+1))^2) := by
  have h : width d i = 2 * width d (i+1) := by rw [width_succ]; ring
  rw [sigma_sq,sigma_sq,size_next,h,sin_two_mul]
  have he := sin_sq_add_cos_sq (width d (i+1))
  rw [mul_pow,← sub_eq_iff_eq_add'.mpr he.symm]
  ring

theorem clock (hp : Basic P) (hd : 0 < d) (i : ℕ) :
    sigma P d (i+1)^2 < sigma P d i ^2 := by
  rw [← sub_pos,clock_identity]
  apply mul_pos (sq_pos_of_pos (sin_pos hd _))
  have h : scale P d (i+1) ≤ 0.0016 :=
    (scale_hi hp hd _).trans (div_le_self (by norm_num) (sqrt_ge_one hd))
  have hn : 0 ≤ scale P d (i+1) := mul_nonneg (sqrt_nonneg _) (sin_pos hd _).le
  have he := pow_le_pow_left₀ hn h 2
  rw [scale,mul_pow,sq_sqrt (by positivity)] at he
  have hx : (size P i:ℝ) - 1 ≤ size P (i+1) := by
    have hi : (4:ℝ) ≤ size P i := by exact_mod_cast size_ge P i
    rw [size_next]
    linarith
  linarith only [he,mul_le_mul_of_nonneg_right hx (sq_nonneg (sin (width d (i+1))))]

theorem scale_claim (hp : Basic P) : ScaleClaim P :=
  fun _ hd i => ⟨scale_lo hp hd i,scale_hi hp hd i,clock hp hd i⟩

theorem scales : ScaleClaim original ∧ ScaleClaim fast :=
  ⟨scale_claim original_basic,scale_claim fast_basic⟩

end GaussianTilts.Paper.Balanced.Arc
