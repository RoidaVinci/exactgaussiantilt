module

public import GaussianTilts.BalancedQuantile

@[expose] public section

/-! Sharp joint Lipschitz transfer to the conditional quantile.
The two coordinates enter in Euclidean norm, preserving the constant D. -/

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal
noncomputable section
namespace GaussianTilts.Paper.Balanced

variable {e d : ℕ} {a D : ℝ≥0} {G : E e × E d → ℝ}

abbrev Family (G : E e × E d → ℝ) (a : ℝ≥0) :=
  ∀ u : E e, Quantile (fun w => G (u,w)) a

theorem family_exists (rearrange : Ehrhard)
    (hG : ∀ u, LipschitzWith a (fun w => G (u,w))) :
    Nonempty (Family G a) :=
  ⟨fun u => Classical.choice (quantile_exists rearrange (hG u))⟩

theorem quantile_diff (rearrange : Ehrhard) (h : jointLip D G) (Q : Family G a)
    (u v : E e) (s t : ℝ) :
    (Q u).q s - (Q v).q t ≤ D * √(dist u v ^ 2 + dist s t ^ 2) := by
  let S := {y | G (v,y) ≤ (Q v).q t}
  have hc : IsClosed S := isClosed_le (Q v).regular.continuous continuous_const
  have he := enlargement rearrange S ((Q v).sublevel t)
    (le_add_of_nonneg_right (dist_nonneg (x := s) (y := t)))
  rw [add_sub_cancel_left] at he
  have hs : s ≤ t + dist s t := by
    rw [Real.dist_eq]; linarith [le_abs_self (s-t)]
  have hb : Phi s ≤ (stdGaussian (E d)).real {x | Metric.infDist x S ≤ dist s t} :=
    (phi_strict.monotone hs).trans he
  rw [sub_le_iff_le_add]
  refine ((Q u).sublevel_iff).mp (hb.trans (measureReal_mono ?_))
  intro x hx
  obtain ⟨y,hy,hxy⟩ := hc.exists_infDist_eq_dist ((Q v).level_nonempty t) x
  have hd : dist x y ≤ dist s t := hxy.symm.le.trans hx
  have hi : G (u,x) - G (v,y) ≤ D * √(dist u v ^ 2 + dist s t ^ 2) := by
    refine ((le_abs_self _).trans (h u x v y)).trans ?_
    gcongr
  exact (sub_le_iff_le_add.mp hi).trans (add_le_add le_rfl hy)

theorem quantile_joint (rearrange : Ehrhard) (h : jointLip D G) (Q : Family G a)
    (u v : E e) (s t : ℝ) :
    |(Q u).q s - (Q v).q t| ≤ D * √(dist u v ^ 2 + dist s t ^ 2) := by
  rw [abs_sub_le_iff]
  refine ⟨quantile_diff rearrange h Q u v s t, ?_⟩
  rw [dist_comm u v,dist_comm s t]
  exact quantile_diff rearrange h Q v u t s

abbrev Paired (e : ℕ) := WithLp 2 (E e × ℝ)

def warped (Q : Family G a) (T : ℝ → ℝ) (x : Paired e) :=
  (Q x.ofLp.1).q (T x.ofLp.2)

theorem warped_regular (rearrange : Ehrhard) (h : jointLip D G) (Q : Family G a)
    {T : ℝ → ℝ} (hT : LipschitzWith 1 T) :
    LipschitzWith D (warped Q T) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.dist_eq,WithLp.prod_dist_eq_of_L2]
  have hd : dist (T x.ofLp.2) (T y.ofLp.2) ≤ dist x.ofLp.2 y.ofLp.2 := by
    simpa using hT.dist_le_mul x.ofLp.2 y.ofLp.2
  refine (quantile_joint rearrange h Q _ _ _ _).trans ?_
  exact mul_le_mul_of_nonneg_left (sqrt_le_sqrt
    (add_le_add le_rfl (pow_le_pow_left₀ dist_nonneg hd 2))) D.coe_nonneg

theorem joint_regular (h : jointLip D G) :
    LipschitzWith D (fun x : WithLp 2 (E e × E d) => G x.ofLp) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.dist_eq,WithLp.prod_dist_eq_of_L2]
  exact h _ _ _ _

theorem joint_measurable (h : jointLip D G) : Measurable G :=
  (joint_regular h).continuous.measurable.comp
    (WithLp.prod_continuous_toLp 2 (E e) (E d)).measurable

theorem joint_integrable (h : jointLip D G) :
    Integrable G ((stdGaussian (E e)).prod (stdGaussian (E d))) := by
  have hi := lipschitz_integrable (joint_regular h)
  rw [← Local.stdGaussian_pair, integrable_map_measure
    (joint_regular h).continuous.aestronglyMeasurable
    (WithLp.prod_continuous_toLp 2 _ _).aemeasurable] at hi
  exact hi

end GaussianTilts.Paper.Balanced
