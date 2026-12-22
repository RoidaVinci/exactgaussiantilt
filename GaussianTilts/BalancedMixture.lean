module

public import GaussianTilts.BalancedTrial
public import GaussianTilts.BalancedNarrow

@[expose] public section

/-! A finite collection of entropy tangents certifies the log-sum-exp
inequality. Each tangent gives a concave quadratic lower bound on one
interval. Only the two endpoint comparisons are needed. -/

open MeasureTheory ProbabilityTheory Real
noncomputable section
namespace GaussianTilts.Paper.Balanced.Arc

variable {d : ℕ} {P : Parameters} {f : E d → ℝ}

structure Tangent where
  u : ℝ
  v : ℝ
  w : ℝ
  a : ℝ
  b : ℝ
  c : ℝ

namespace Tangent

structure Valid (t : Tangent) (P : Parameters) : Prop where
  u : 0 ≤ t.u
  v : 0 ≤ t.v
  w : 0 ≤ t.w
  sum : t.u+t.v+t.w = 1
  left : t.u * exp t.a ≤ P.plain
  middle : t.v * exp t.b ≤ P.first
  right : t.w * exp t.c ≤ P.second

variable {t : Tangent}

def affine (t : Tangent) (x y : ℝ) := t.u*t.a + t.v*(t.b+x) + t.w*(t.c+y)

theorem affine_mono (ht : t.Valid P) {x y x' y' : ℝ} (hx : x ≤ x') (hy : y ≤ y') :
    t.affine x y ≤ t.affine x' y' := by
  unfold affine
  have := ht.v
  have := ht.w
  gcongr

theorem supporting {b k u L : ℝ} (hu : 0 ≤ u) (hb : u * exp b ≤ k)
    {z : ℝ} (hz : 0 < z) :
    u * (b + log z - L + 1) ≤ k * z / exp L := by
  refine (mul_le_mul_of_nonneg_left (add_one_le_exp _) hu).trans ?_
  rw [exp_sub,exp_add,exp_log hz,← mul_div_assoc,← mul_assoc]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hb hz.le) (exp_pos _).le

theorem lower (hp : Basic P) (ht : t.Valid P) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    t.affine (log x) (log y) ≤ log (P.plain + P.first*x + P.second*y) := by
  let L := log (P.plain + P.first*x + P.second*y)
  have h := supporting (L := L) ht.u ht.left zero_lt_one
  have hm := supporting (L := L) ht.v ht.middle hx
  have hr := supporting (L := L) ht.w ht.right hy
  rw [log_one,mul_one] at h
  have he : P.plain / exp L + P.first*x / exp L + P.second*y / exp L = 1 := by
    have hz : 0 < P.plain + P.first*x + P.second*y :=
      add_pos (add_pos hp.plain (mul_pos hp.first hx)) (mul_pos hp.second hy)
    rw [← add_div,← add_div,show exp L = _ from exp_log hz,div_self hz.ne']
  change t.affine _ _ ≤ L
  unfold affine
  linarith only [ht.sum,congrArg (fun a => a*L) ht.sum,h,hm,hr,he]

theorem integral_affine {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (t : Tangent) {X Y : Ω → ℝ} (hX : Integrable X μ)
    (hY : Integrable Y μ) :
    Integrable (fun z => t.affine (X z) (Y z)) μ ∧
    (∫ z, t.affine (X z) (Y z) ∂μ) = t.affine (∫ z, X z ∂μ) (∫ z, Y z ∂μ) := by
  have hi : Integrable (fun z => t.v*(t.b+X z)) μ :=
    ((integrable_const _).add hX).const_mul _
  have hj : Integrable (fun z => t.w*(t.c+Y z)) μ :=
    ((integrable_const _).add hY).const_mul _
  have hk : Integrable (fun z => t.u*t.a + t.v*(t.b+X z)) μ :=
    (integrable_const _).add hi
  refine ⟨hk.add hj,?_⟩
  unfold affine
  rw [integral_add hk hj,integral_add (integrable_const _) hi,integral_const_mul t.v,
    integral_const_mul t.w,integral_add (integrable_const _) hX,integral_add (integrable_const _) hY]
  simp

theorem valid_stage (hp : Basic P) (hd : 0 < d) (hf : LipschitzWith 1 f) (p : Pair d)
    (k j : ℕ) (b : E d) (ht : t.Valid P) (h₁ : 0 ≤ P.lambda₁) (h₂ : 0 ≤ P.lambda₂) :
    t.affine (Balanced.lower (halfCount P 0) P.lambda₁ (rate P f p 0 j b))
      (Balanced.lower (halfCount P 0) P.lambda₂ (rate P f p 0 j b)) ≤
        stage P f p k 0 j b := by
  refine stage_average hp hf.continuous.measurable p _ _ _ _ (fun ε => ?_)
  have hm := probe_lip hd hf P 0 (center p 0 j b)
  obtain ⟨hi,he⟩ := lemma19 _ _ (halfCount_pos P 0) _ hm ε (tangent p 0 j) P.lambda₁ h₁
  obtain ⟨hj,he'⟩ := lemma19 _ _ (halfCount_pos P 0) _ hm ε (tangent p 0 j) P.lambda₂ h₂
  rw [slope_eq_rate] at he he'
  refine (affine_mono ht he he').trans ?_
  obtain ⟨hk,heq⟩ := integral_affine t hi hj
  rw [← heq]
  have hu := given_integrable (μ := stdGaussian (Columns d (halfCount P 0)))
    hp hf.continuous.measurable p k 0 j b (D := fun G => (ε,G))
    (measurable_const.prodMk measurable_id)
  refine integral_mono hk hu (fun G => ?_)
  exact (lower hp ht (likelihood_pos _ _ _) (likelihood_pos _ _ _)).trans
    (given_pay hp hf.continuous.measurable p k 0 j b (ε,G))

end Tangent
end GaussianTilts.Paper.Balanced.Arc
