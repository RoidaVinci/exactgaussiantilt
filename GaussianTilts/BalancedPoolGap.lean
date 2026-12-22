module
public import GaussianTilts.BalancedPoolSpace

@[expose] public section

/-! Linear contrast with an arbitrary positive number of anchor slots. -/

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal BigOperators
noncomputable section
namespace GaussianTilts.Paper.Balanced.Wrapper

open Arc

variable {d : ℕ} {f : E d → ℝ}

open Finset
open scoped NNReal
set_option maxHeartbeats 560000

def contrastPool (f : E d → ℝ) (a : Fin 16) (n : ℕ) (z : Pool d) :=
  f z.1 - (∑ i ∈ initialSet a n, f (z.2 i))/(n:ℝ)

def diameter (n : ℕ) := (√(1+1/(n:ℝ))).toNNReal

theorem diameter_val (n : ℕ) : (diameter n:ℝ) = √(1+1/(n:ℝ)) :=
  Real.coe_toNNReal _ (sqrt_nonneg _)

theorem diameter_pos (n : ℕ) : 0 < diameter n := Real.toNNReal_pos.mpr (by positivity)

theorem contrast_meas (hf : Measurable f) (a : Fin 16) (n : ℕ) :
    Measurable (contrastPool f a n) :=
  (hf.comp measurable_fst).sub ((Finset.measurable_sum _ (fun i _ =>
    hf.comp ((measurable_pi_apply i).comp measurable_snd))).div_const _)

theorem anchor_law (i : Fin 16) :
    MeasurePreserving (fun z : Pool d => z.2 i) (poolLaw d) (stdGaussian (E d)) :=
  (measurePreserving_eval (fun _ : Fin 16 => stdGaussian (E d)) i).comp measurePreserving_snd

theorem contrast_integrable (hl : Lip 1 f) (a : Fin 16) (n : ℕ) :
    Integrable (contrastPool f a n) (poolLaw d) := by
  have hi := lipschitz_integrable (lip_one hl)
  have hx : Integrable (fun z : Pool d => f z.1) (poolLaw d) :=
    measurePreserving_fst.integrable_comp_of_integrable hi
  have hj (i) : Integrable (fun z : Pool d => f (z.2 i)) (poolLaw d) :=
    (anchor_law i).integrable_comp_of_integrable hi
  exact hx.sub' ((integrable_finsetSum _ (fun i _ => hj i)).div_const _)

theorem contrast_mean (hl : Lip 1 f) (a : Fin 16) {n : ℕ} (hn : 0 < n) (hn' : n ≤ 16) :
    (∫ z, contrastPool f a n z ∂poolLaw d) = 0 := by
  have hm := (lip_one hl).continuous.measurable
  have hi := lipschitz_integrable (lip_one hl)
  have hp : MeasurePreserving Prod.fst (poolLaw d) (stdGaussian (E d)) := measurePreserving_fst
  have hj (i) : Integrable (fun z : Pool d => f (z.2 i)) (poolLaw d) :=
    (anchor_law i).integrable_comp_of_integrable hi
  have ha := integrable_finsetSum (initialSet a n) (fun i _ => hj i)
  have h₀ : Integrable (fun z : Pool d => f z.1) (poolLaw d) := hp.integrable_comp_of_integrable hi
  unfold contrastPool
  rw [integral_sub h₀ (ha.div_const _),
    integral_mp hp hm,integral_div,integral_finsetSum _ (fun i _ => hj i)]
  simp only [integral_mp (anchor_law _) hm,sum_const,initialSet_card _ hn',nsmul_eq_mul]
  field_simp
  ring

theorem contrast_scalar {x y A B m : ℝ} (hm : 0 < m) (hx : x^2 ≤ A) (hy : y^2 ≤ m*B) :
    (x-y/m)^2 ≤ (1+1/m)*(A+B) := by
  have he : (1+1/m)*(x^2 + y^2/m) - (x-y/m)^2 = (x+y)^2/m := by field_simp; ring
  refine le_trans (b := (1+1/m)*(x^2+y^2/m)) ?_
    (mul_le_mul_of_nonneg_left (add_le_add hx ((div_le_iff₀' hm).mpr hy)) (by positivity))
  apply sub_nonneg.mp
  rw [he]
  positivity

theorem contrast_sq (hl : Lip 1 f) (a : Fin 16) {n : ℕ} (hn : 0 < n) (hn' : n ≤ 16)
    (z y : Pool d) :
    (contrastPool f a n z - contrastPool f a n y)^2 ≤
      (diameter n:ℝ)^2 * poolDist z y := by
  have hL (u v : E d) : (f u - f v)^2 ≤ dist u v^2 := by
    have h := (lip_one hl).dist_le_mul u v
    rw [NNReal.coe_one,one_mul,Real.dist_eq] at h
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h _
  let D := fun i => f (z.2 i) - f (y.2 i)
  have h₀ : (∑ i ∈ initialSet a n, D i)^2 ≤
      (n:ℝ) * ∑ i ∈ initialSet a n, D i ^ 2 := by
    simpa only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,initialSet_card a hn'] using
      sum_mul_sq_le_sq_mul_sq (initialSet a n) (fun _ => (1:ℝ)) D
  have h₁ : (∑ i ∈ initialSet a n, D i ^ 2) ≤ ∑ i, dist (z.2 i) (y.2 i)^2 := by
    refine le_trans (sum_le_sum (s := initialSet a n)
      (fun i _ => hL (z.2 i) (y.2 i))) ?_
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
  have he : contrastPool f a n z - contrastPool f a n y =
      (f z.1 - f y.1) - (∑ i ∈ initialSet a n, D i) / n := by
    simp only [contrastPool,D,sum_sub_distrib]
    ring
  rw [he,diameter_val,sq_sqrt (by positivity),poolDist]
  exact contrast_scalar (by positivity) (hL _ _) (h₀.trans
    (mul_le_mul_of_nonneg_left h₁ (by positivity)))

theorem contrast_lip (hl : Lip 1 f) (a : Fin 16) {n : ℕ} (hn : 0 < n) (hn' : n ≤ 16) :
    LipschitzWith (diameter n) (fun u => contrastPool f a n (unpack u)) := by
  refine LipschitzWith.of_dist_le_mul fun u v => ?_
  rw [Real.dist_eq]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [sq_abs,mul_pow,← unpack_dist]
  exact contrast_sq hl a hn hn' _ _

theorem H_contrast (f : E d → ℝ) (z : Pool d) (a : Fin 16) :
    H f z ≤ contrastPool f a 16 z := by
  refine (anchor_mean f z.1 z.2).trans_eq ?_
  rw [contrastPool,initialSet_full,Fintype.expect_eq_sum_div_card,Fintype.card_fin]

end GaussianTilts.Paper.Balanced.Wrapper
