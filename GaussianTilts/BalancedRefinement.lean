module

public import GaussianTilts.BalancedGeometry
public import GaussianTilts.BalancedRefresh

@[expose] public section

/-! The cancellation at the midpoint is exact after integrating the new
Gaussian jitter. The endpoint smoothing error is paid only twice. -/

open MeasureTheory ProbabilityTheory Real Finset
open scoped NNReal BigOperators
noncomputable section
namespace GaussianTilts.Paper.Balanced.Arc

variable {d : ℕ} {P : Parameters} {f : E d → ℝ}

theorem next_potential (hp : Basic P) (hd : 0 < d) (hf : LipschitzWith 1 f)
    (p : Pair d) (i j : ℕ) (b : E d) :
    (∫ z, potential P f p (i+1) (2*j) (jitter P i b z) ∂stdGaussian (E d)) =
      potential P f p i j b := by
  have he : point p (i+1) (2*j) = point p i j := by
    unfold point
    rw [width_succ]
    push_cast
    congr 1
    ring
  unfold potential
  rw [he]
  exact smooth_step hp hd hf _ _ _

theorem next_integrable (hf : LipschitzWith 1 f)
    (P : Parameters) (p : Pair d) (i j : ℕ) (b : E d) :
    Integrable (fun z => potential P f p (i+1) j (jitter P i b z)) (stdGaussian (E d)) := by
  unfold potential jitter
  simp only [← add_assoc]
  exact lipschitz_integrable (affine_lip (smooth_lip hf _) _ _)

def nextRate (P : Parameters) (f : E d → ℝ) (p : Pair d) (i j : ℕ) (b : E d) (x : Next d) :=
  rate P f p (i+1) (child j x.1) (jitter P i b x.2)

theorem nextRate_measurable (hf : LipschitzWith 1 f) (P : Parameters) (p : Pair d)
    (i j : ℕ) (b : E d) : Measurable (nextRate P f p i j b) := by
  have h := (smooth_lip hf (sigma P d (i+1))).continuous
  have hm : Measurable (fun t : Bool => point p (i+1) (child j t)) := measurable_of_countable _
  have hn : Measurable (fun t : Bool => point p (i+1) (child j t+1)) := measurable_of_countable _
  unfold nextRate rate potential jitter
  exact ((h.measurable.comp ((hn.comp measurable_fst).add (by fun_prop))).sub
    (h.measurable.comp ((hm.comp measurable_fst).add (by fun_prop)))).div_const _

theorem nextRate_integrable (hd : 0 < d) (hf : LipschitzWith 1 f)
    (P : Parameters) (p : Pair d) (i j : ℕ) (b : E d) :
    Integrable (nextRate P f p i j b) (nextLaw d) :=
  (integrable_const (radius p)).mono' (nextRate_measurable hf P p i j b).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]; exact rate_bound hd hf P p _ _ _)

theorem refinement (hp : Basic P) (hd : 0 < d) (hf : LipschitzWith 1 f)
    (p : Pair d) (i j : ℕ) (b : E d) :
    (∫ x, nextRate P f p i j b x ∂nextLaw d) = rate P f p i j b := by
  rw [integral_prod _ (nextRate_integrable hd hf P p i j b),fair_bit]
  simp only [nextRate,child,Bool.false_eq_true,ite_false,ite_true,rate,integral_div,
    integral_sub (next_integrable hf _ _ _ _ _) (next_integrable hf _ _ _ _ _),
    show 2*j+1+1 = 2*(j+1) by omega,next_potential hp hd hf,width_succ]
  ring

theorem initial_mean (hd : 0 < d) (P : Parameters) (f : E d → ℝ) (p : Pair d) :
    π/2 * (𝔼 j : Fin (intervals d), rate P f p 0 j 0) =
      smooth f (sigma P d 0) p.1 - smooth f (sigma P d 0) p.2 := by
  have hi := intervals_pos hd
  have hw := width_pos hd 0
  have he (j : ℕ) : rate P f p 0 j 0 =
      (potential P f p 0 (j+1) 0 - potential P f p 0 j 0) / (2*width d 0) := rfl
  have hlast : point p 0 (intervals d) = p.1 := by
    have ht : 2 * (intervals d:ℝ) * width d 0 = π/2 := by
      linarith [width_mul hd]
    simp [point,ht,position]
  have hzero : point p 0 0 = p.2 := by simp [point,position]
  rw [Fintype.expect_eq_sum_div_card,Fintype.card_fin,
    Fin.sum_univ_eq_sum_range (fun j => rate P f p 0 j 0)]
  simp only [he,← sum_div,sum_range_sub (f := fun j => potential P f p 0 j 0)]
  simp only [potential,hlast,hzero,add_zero]
  rw [← width_mul hd]
  field_simp

theorem initial_slope (hd : 0 < d) (hf : LipschitzWith 1 f) (P : Parameters) (p : Pair d) :
    f p.1 - f p.2 - 2 * sigma P d 0 * √(d:ℝ) ≤
      π/2 * (𝔼 j : Fin (intervals d), rate P f p 0 j 0) := by
  rw [initial_mean hd]
  have h := smooth_close hf (sigma_pos hd P 0).le
  linarith [(abs_le.mp (h p.1)).1,(abs_le.mp (h p.2)).2]

theorem anchor_mean (f : E d → ℝ) (x : E d) (y : Anchors d) :
    gap f x y ≤ f x - 𝔼 a, f (y a) := by
  unfold gap
  suffices h : (𝔼 a, f (y a)) ≤ log (𝔼 a, exp (f (y a))) from sub_le_sub_left h _
  let b := 𝔼 a, f (y a)
  have h : (𝔼 a, (f (y a) - b + 1)) ≤ 𝔼 a, exp (f (y a) - b) :=
    expect_le_expect fun _ _ => add_one_le_exp _
  simp only [expect_add_distrib,expect_sub_distrib,Fintype.expect_const,exp_sub,
    ← expect_div,show (𝔼 a, f (y a)) = b from rfl,sub_self,zero_add] at h
  have ht := (le_div_iff₀ (exp_pos b)).mp h
  rw [one_mul] at ht
  exact (le_log_iff_exp_le ((exp_pos b).trans_le ht)).mpr ht

theorem pool_slope (hd : 0 < d) (hf : LipschitzWith 1 f) (P : Parameters)
    (x : E d) (y : Anchors d) :
    gap f x y - 2 * sigma P d 0 * √(d:ℝ) ≤
      π/2 * (𝔼 a, 𝔼 j : Fin (intervals d), rate P f (x,y a) 0 j 0) := by
  have h := expect_le_expect (s := univ) (fun a _ => initial_slope hd hf P (x,y a))
  simp only [expect_sub_distrib,Fintype.expect_const,← mul_expect] at h
  exact le_trans (sub_le_sub_right (anchor_mean f x y) _) h

end GaussianTilts.Paper.Balanced.Arc
