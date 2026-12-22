module

public import GaussianTilts.Basic

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Latency

/-- Public reverse label. The forward experiment derives the same label
from the rounded height and the first coarse threshold crossing. -/
structure Lot where
  k : ℕ
  j : ℕ
  deriving Countable, DecidableEq

namespace Lot

instance : MeasurableSpace Lot := ⊤
instance : MeasurableSingletonClass Lot := ⟨fun _ => trivial⟩

def len (l : Lot) := l.k + l.j + 1
def M (l : Lot) := 32 * ⌈√(l.len : ℝ)⌉₊
def m (l : Lot) := l.M ^ 2
def N (l : Lot) := 256 * l.M

theorem pos (l : Lot) : 0 < l.len := Nat.zero_lt_succ _
theorem Mpos (l : Lot) : 0 < l.M := by
  unfold M
  exact Nat.mul_pos (by decide) (Nat.ceil_pos.mpr (sqrt_pos.mpr (by exact_mod_cast l.pos)))
theorem mpos (l : Lot) : 0 < l.m := pow_pos l.Mpos 2
theorem Npos (l : Lot) : 0 < l.N := Nat.mul_pos (by decide) l.Mpos

instance (l : Lot) : NeZero l.N := ⟨l.Npos.ne'⟩
instance (l : Lot) : NeZero l.m := ⟨l.mpos.ne'⟩

theorem cLen (l : Lot) : (l.len : ℝ) = l.k + (l.j:ℝ) + 1 := by simp [len]
theorem cm (l : Lot) : (l.m : ℝ) = (l.M : ℝ)^2 := by simp [m]
theorem cN (l : Lot) : (l.N : ℝ) = 256 * (l.M : ℝ) := by simp [N]

theorem mlo (l : Lot) : 1024 * l.len ≤ l.m := by
  have h := Nat.le_ceil (√(l.len : ℝ))
  have : 1024 * (l.len:ℝ) ≤ l.m := by
    rw [cm, M]
    push_cast
    nlinarith [sq_sqrt (Nat.cast_nonneg (α := ℝ) l.len), sqrt_nonneg (l.len:ℝ)]
  exact_mod_cast this

theorem mhi (l : Lot) : l.m ≤ 4096 * l.len := by
  have h := Nat.ceil_lt_add_one (sqrt_nonneg (l.len:ℝ))
  have : (l.m:ℝ) ≤ 4096 * (l.len:ℝ) := by
    rw [cm, M]
    push_cast
    have hu : 1 ≤ √(l.len:ℝ) :=
      le_sqrt_of_sq_le (by rw [one_pow]; exact_mod_cast l.pos)
    nlinarith [sq_sqrt (Nat.cast_nonneg (α := ℝ) l.len),
      Nat.cast_nonneg (α := ℝ) ⌈√(l.len:ℝ)⌉₊]
  exact_mod_cast this

theorem Nsq (l : Lot) : l.N^2 = 65536 * l.m := by unfold N m; ring

theorem Nhi (l : Lot) : (l.N:ℝ)^2 ≤ 268435456 * (l.len:ℝ) := by
  have : l.N^2 ≤ 268435456 * l.len := by rw [Nsq]; have := l.mhi; omega
  exact_mod_cast this

/-- Number of oracle calls including checks at labels which eventually fail. -/
def charge (l : Lot) := 2 + 2*(l.j+1) + 2*((l.N+1)*l.N) + 4*l.m

theorem charge_bound (l : Lot) : l.charge ≤ 1100000000 * l.len := by
  have a : l.N ≤ l.N^2 := by nlinarith [l.Npos]
  have b := l.Nsq
  have c := l.mhi
  have d : l.j+1 ≤ l.len := by unfold len; omega
  unfold charge
  rw [Nat.add_mul, one_mul, ← sq]
  omega

end Lot

def decay (j : ℕ) := (1/512:ℝ)^j
def corr (j : ℕ) := 1 - decay j
def width (j : ℕ) := (1/2:ℝ)^j
def margin (h : ℝ) (j : ℕ) := h * width j / 64
def err (l : Lot) (h : ℝ) := margin h l.j / l.N
def exponent (l : Lot) (h : ℝ) := err l h ^ 2 / (8 * decay l.j)

theorem decay_pos (j : ℕ) : 0 < decay j := by unfold decay; positivity
theorem decay_le (j : ℕ) : decay j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
theorem decay_step (j : ℕ) : decay (j+1) = decay j / 512 := by
  simp [decay, pow_succ, div_eq_mul_inv]
theorem decay_bound (j : ℕ) : decay j * (j+1:ℝ) ≤ 1 := by
  have a : (j:ℝ) + 1 ≤ 512^j := by
    calc
      (j:ℝ)+1 ≤ (2:ℝ)^j := by exact_mod_cast Nat.lt_two_pow_self (n:=j)
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) (by norm_num) _
  unfold decay
  rw [div_pow, one_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  simpa only [one_mul] using a
theorem corr_nonneg (j : ℕ) : 0 ≤ corr j := sub_nonneg.mpr (decay_le j)
theorem corr_lt (j : ℕ) : corr j < 1 := sub_lt_self _ (decay_pos j)
theorem corr_step (j : ℕ) : corr j < corr (j+1) := by
  unfold corr
  rw [decay_step]
  linarith [decay_pos j]
theorem width_pos (j : ℕ) : 0 < width j := by unfold width; positivity
theorem margin_pos {h : ℝ} (hh : 0 < h) (j : ℕ) : 0 < margin h j :=
  div_pos (mul_pos hh (width_pos j)) (by norm_num)
theorem err_pos (l : Lot) {h : ℝ} (hh : 0 < h) : 0 < err l h :=
  div_pos (margin_pos hh _) (by exact_mod_cast l.Npos)
theorem err_mul (l : Lot) (h : ℝ) : err l h * l.N = margin h l.j :=
  div_mul_cancel₀ _ (by exact_mod_cast l.Npos.ne')
theorem err_le (l : Lot) {h : ℝ} (hh : 0 < h) : err l h ≤ margin h l.j :=
  div_le_self (margin_pos hh _).le (by exact_mod_cast l.Npos)

theorem growth (j : ℕ) : (j+1:ℝ)^7 * decay j ≤ width j ^ 2 := by
  have a : (j:ℝ)+1 ≤ 2^j := by exact_mod_cast Nat.lt_two_pow_self (n:=j)
  refine le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) a 7)
    (decay_pos j).le) ?_
  unfold decay width
  rw [← pow_mul, mul_comm j 7, pow_mul, ← mul_pow, ← pow_mul, mul_comm j 2, pow_mul]
  norm_num

/-- Fixed positive rate in the simultaneous bound on all bad levels. -/
def rate : ℝ := 1 / 1000000000000000
def burden (l : Lot) (s : ℝ) := rate * (l.k / s^2) * ((l.j:ℝ)+1)^6

theorem rate_pos : 0 < rate := by norm_num [rate]

theorem exponent_ge (l : Lot) {s h : ℝ} (hs : 1 ≤ s) (hh : 1 ≤ 2*s*h)
    (hk : l.k = ⌈2*s*h⌉₊) : 2 * burden l s ≤ exponent l h := by
  have a : 0 < s := by linarith
  have b : (1:ℝ) ≤ l.k := hh.trans (hk.symm ▸ Nat.le_ceil _)
  have c : (l.k:ℝ) ≤ 4*s*h := by
    rw [hk]; linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ 2*s*h)]
  have c' : (l.k:ℝ)^2 ≤ 16*s^2*h^2 := by
    convert pow_le_pow_left₀ (Nat.cast_nonneg _) c 2 using 1
    ring
  have d : (l.N:ℝ)^2 ≤ 536870912 * l.k * ((l.j:ℝ)+1) := by
    refine l.Nhi.trans ?_
    rw [Lot.cLen]
    nlinarith [Nat.cast_nonneg (α := ℝ) l.j]
  have b' : 0 < (l.k:ℝ) := by linarith
  have n : 0 < (l.N:ℝ) := by exact_mod_cast l.Npos
  have v := decay_pos l.j
  unfold burden rate exponent err margin
  field_simp
  have w := growth l.j
  have e := mul_le_mul_of_nonneg_left d
    (show 0 ≤ 2*(l.k:ℝ)*((l.j:ℝ)+1)^6*64^2*8*decay l.j by positivity)
  have f := mul_le_mul c' w (by positivity) (by positivity)
  linarith only [e, f, show 0 ≤ s^2*h^2*width l.j^2 by positivity]

theorem burden_ge (l : Lot) {s : ℝ} (hs : 1 ≤ s)
    (hh : 100000000000000000*s^2 ≤ (l.k:ℝ)) : 100 ≤ burden l s := by
  have a : 0 < s := by linarith
  have b : (100000000000000000:ℝ) ≤ l.k / s^2 := (le_div_iff₀ (by positivity)).mpr hh
  unfold burden
  have c : 1 ≤ ((l.j:ℝ)+1)^6 := one_le_pow₀ (by simp)
  convert mul_le_mul (mul_le_mul_of_nonneg_left b rate_pos.le) c (by simp)
    (by have := rate_pos; positivity) using 1
  norm_num [rate]

theorem absorb (l : Lot) {s h : ℝ} (ha : 100 ≤ burden l s)
    (hb : 2 * burden l s ≤ exponent l h) :
    4*exp (-exponent l h) + 2*((l.N:ℝ)+1)*exp (-(l.N:ℝ)*exponent l h)
      + 32*exp (-exponent l h) ≤ exp (-burden l s) := by
  have n : (1:ℝ) ≤ l.N := by exact_mod_cast l.Npos
  have a : (l.N:ℝ)+1 ≤ 2*exp ((l.N-1:ℝ)*exponent l h) := by
    nlinarith [add_one_le_exp ((l.N-1:ℝ)*exponent l h)]
  have b : exp ((l.N-1:ℝ)*exponent l h) * exp (-(l.N:ℝ)*exponent l h)
      = exp (-exponent l h) := by rw [← exp_add]; ring_nf
  have c : 40 ≤ exp (exponent l h - burden l s) := by
    linarith [add_one_le_exp (exponent l h - burden l s)]
  have d : exp (exponent l h - burden l s) * exp (-exponent l h) = exp (-burden l s) := by
    rw [← exp_add]; ring_nf
  linarith [mul_le_mul_of_nonneg_right a (exp_pos (-(l.N:ℝ)*exponent l h)).le,
    mul_le_mul_of_nonneg_right c (exp_pos (-exponent l h)).le]

end GaussianTilts.Latency
