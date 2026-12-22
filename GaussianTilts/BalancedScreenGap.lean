module
public import GaussianTilts.BalancedPoolGap

@[expose] public section

/-! A partial sum which survives the screen forces a large Gaussian contrast, with a smaller directional coefficient before the last slot is tested. -/

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal BigOperators
noncomputable section
namespace GaussianTilts.Paper.Balanced.Wrapper

open Arc

variable {d : ℕ} {f : E d → ℝ}

open Finset
open scoped NNReal
set_option maxHeartbeats 560000

def height (n : ℕ) := 4.25 - log (16 / (n:ℝ))

theorem screen_gap (f : E d → ℝ) (x : Scene d) {n : ℕ} (hn : 0 < n) (hn' : n ≤ 16)
    (h : examine f x n) : height n < contrastPool f x.2.1 n x.1 := by
  let s := initialSet x.2.1 n
  let m := (∑ i ∈ s, f (x.1.2 i)) / n
  have hm : (∑ i ∈ s, f (x.1.2 i)) = m*n := (div_mul_cancel₀ _
    (by positivity : (n:ℝ) ≠ 0)).symm
  have he : (∑ i ∈ s, (f (x.1.2 i)-m+1)) ≤
      ∑ i ∈ s, exp (f (x.1.2 i)-m) := sum_le_sum fun _ _ => add_one_le_exp _
  have hc : s.card = n := initialSet_card _ hn'
  simp only [exp_sub,← sum_div,sum_add_distrib,sum_sub_distrib,hm,sum_const,hc,
    nsmul_eq_mul,mul_one] at he
  have hs : (n:ℝ)*exp m ≤ subtotal f x.1 x.2.1 n := by
    change (n:ℝ) * exp m ≤ ∑ i ∈ s, exp (f (x.1.2 i))
    exact (le_div_iff₀ (exp_pos _)).mp (by linarith)
  have ht : m < log (16/(n:ℝ)) + (f x.1.1-4.25) := by
    rw [← exp_lt_exp,exp_add,exp_log (by positivity),div_mul_eq_mul_div,lt_div_iff₀' (by positivity)]
    exact hs.trans_lt h
  change 4.25-log (16/(n:ℝ)) < f x.1.1 - m
  linarith

def displaced (f : E d → ℝ) (a : Fin 16) (θ : ℝ) (n : ℕ)
    (p : E (poolDim d) × E d) :=
  contrastPool f a n (place a θ (unpack p.1) p.2)

theorem displaced_joint (hl : Lip 1 f) (a : Fin 16) (θ : ℝ) {n : ℕ}
    (hn : 0 < n) (hn' : n ≤ 16) :
    jointLip (diameter n) (displaced f a θ n) := by
  intro u w v y
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [sq_abs,mul_pow,sq_sqrt (by positivity)]
  refine (contrast_sq hl a hn hn' _ _).trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  rw [← unpack_dist]
  exact place_dist a θ _ _ _ _

theorem displaced_mean (hl : Lip 1 f) (a : Fin 16) (θ : ℝ) {n : ℕ}
    (hn : 0 < n) (hn' : n ≤ 16) :
    (∫ u, ∫ w, displaced f a θ n (u,w) ∂stdGaussian (E d) ∂stdGaussian (E (poolDim d))) = 0 := by
  have hp : MeasurePreserving (fun p : E (poolDim d) × E d => place a θ (unpack p.1) p.2)
      ((stdGaussian (E (poolDim d))).prod (stdGaussian (E d))) (poolLaw d) :=
    (place_law (d := d) a θ).comp ((unpack_law (d := d)).prod
      (MeasurePreserving.id (stdGaussian (E d))))
  have hi : Integrable (displaced f a θ n)
      ((stdGaussian (E (poolDim d))).prod (stdGaussian (E d))) :=
    hp.integrable_comp_of_integrable (contrast_integrable hl a n)
  rw [← integral_prod _ hi]
  exact (integral_mp hp (contrast_meas (lip_one hl).continuous.measurable a n)).trans
    (contrast_mean hl a hn hn')

theorem sum_change (f : E d → ℝ) (a : Fin 16) (θ : ℝ) (z : Pool d) (w v : E d)
    (n : ℕ) (hn : n ≤ 16) :
    (∑ i ∈ initialSet a n, f ((place a θ z w).2 i)) -
      (∑ i ∈ initialSet a n, f ((place a θ z v).2 i)) =
      if n = 16 then f (Local.speed θ (z.1,w)) - f (Local.speed θ (z.1,v)) else 0 := by
  rw [← sum_sub_distrib]
  have h (i : Fin 16) (hi : i ≠ a) :
      f ((place a θ z w).2 i) - f ((place a θ z v).2 i) = 0 := by
    simp [place,Function.update_of_ne hi]
  split
  next he =>
    subst n
    rw [initialSet_full,sum_eq_single_of_mem a (mem_univ a) (fun i _ => h i)]
    simp [place,Local.rotate]
  next he => exact sum_eq_zero fun i hi => h i fun e =>
    initialSet_avoid a (lt_of_le_of_ne hn he) (e ▸ hi)

def directional (n : ℕ) (θ : ℝ) : ℝ :=
  cos θ + if n = 16 then sin θ / 16 else 0

theorem displaced_direction (hl : Lip 1 f) (a : Fin 16) {θ : ℝ}
    (hc : 0 ≤ cos θ) (hs : 0 ≤ sin θ) {n : ℕ} (hn : n ≤ 16)
    {r : ℝ≥0} (hr : directional n θ ≤ r) (u : E (poolDim d)) :
    LipschitzWith r (fun w => displaced f a θ n (u,w)) := by
  refine LipschitzWith.of_dist_le_mul fun w v => ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hr dist_nonneg)
  let z := unpack u
  have h₁ : |f (place a θ z w).1 - f (place a θ z v).1| ≤ cos θ * dist w v := by
    have h := (lip_one hl).dist_le_mul (place a θ z w).1 (place a θ z v).1
    simpa only [NNReal.coe_one,one_mul,Real.dist_eq,place,Local.rotate,Local.position,
      dist_eq_norm,add_sub_add_left_eq_sub,← smul_sub,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg hc] using h
  have h₂ : |f (Local.speed θ (z.1,w)) - f (Local.speed θ (z.1,v))| ≤ sin θ * dist w v := by
    have h := (lip_one hl).dist_le_mul (Local.speed θ (z.1,w)) (Local.speed θ (z.1,v))
    simpa only [NNReal.coe_one,one_mul,Real.dist_eq,Local.speed,dist_eq_norm,
      sub_sub_sub_cancel_left,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg hs,norm_sub_rev]
      using h
  rw [Real.dist_eq,displaced,displaced,contrastPool,contrastPool,sub_sub_sub_comm,← sub_div,
    sum_change _ _ _ _ _ _ _ hn,directional,add_mul]
  refine (abs_sub _ _).trans (add_le_add h₁ ?_)
  dsimp only [z] at h₂
  split
  next he =>
    subst n
    rw [abs_div,abs_of_nonneg (by positivity : 0 ≤ ((16:ℕ):ℝ)),Nat.cast_ofNat,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right h₂ (by norm_num)
  simp

end GaussianTilts.Paper.Balanced.Wrapper
