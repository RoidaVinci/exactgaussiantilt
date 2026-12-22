module

public import GaussianTilts.BalancedJoint

@[expose] public section

/-! After transport, the conditional tail tests are represented by a
single D-Lipschitz Gaussian functional. Its mean increases by at most
the sectional Lipschitz constant times the scalar drift. -/

open MeasureTheory ProbabilityTheory Real
open scoped NNReal
noncomputable section
namespace GaussianTilts.Paper.Balanced

variable {e d n : ℕ} {a D : ℝ≥0} {G : E e × E d → ℝ}
  {ε : Word n} {l : ℝ} {B : Paired e → ℝ}

theorem paired_law :
    ((stdGaussian (E e)).prod seedLaw).map (WithLp.toLp 2) = stdGaussian (Paired e) := by
  rw [← seed_std]
  exact Local.stdGaussian_pair

theorem paired_integrable (hB : Measurable B) (hi : Integrable B (stdGaussian (Paired e))) :
    Integrable (fun x : E e × ℝ => B (WithLp.toLp 2 x)) ((stdGaussian (E e)).prod seedLaw) := by
  rw [← paired_law,integrable_map_measure hB.aestronglyMeasurable
    (WithLp.prod_continuous_toLp 2 _ _).aemeasurable] at hi
  exact hi

theorem paired_integral (hB : Measurable B) (hi : Integrable B (stdGaussian (Paired e))) :
    (∫ x, B x ∂stdGaussian (Paired e)) =
      ∫ u, (∫ z, B (WithLp.toLp 2 (u,z)) ∂seedLaw) ∂stdGaussian (E e) := by
  rw [← paired_law, integral_map (WithLp.prod_continuous_toLp 2 _ _).aemeasurable
    hB.aestronglyMeasurable, integral_prod _ (paired_integrable hB hi)]

theorem warped_slice_mean (ls : Gross) (hn : 0 < n) (hl : 0 ≤ l)
    (Q : Family G a) (p : Profile ε l) (u : E e) :
    (∫ z, (Q u).q (p.T z) ∂seedLaw) ≤ (∫ w, G (u,w) ∂stdGaussian (E d)) + a * drift n l := by
  have hi : Integrable (fun z => (Q u).q (p.T z)) seedLaw :=
    seed_integrable ((Q u).lip.comp p.lip)
  have hj := seed_integrable (Q u).lip
  have ht := seed_integrable p.lip
  have hs : Integrable (fun z => z) seedLaw := IsGaussian.integrable_id
  have hk := (ht.sub' hs).const_mul (a:ℝ)
  have h (z : ℝ) : (Q u).q (p.T z) ≤ (Q u).q z + a * (p.T z - z) := by
    have hh := (Q u).lip.dist_le_mul (p.T z) z
    rw [Real.dist_eq,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (p.moved hn z)),
      abs_of_nonneg (sub_nonneg.mpr ((Q u).mono (p.moved hn z)))] at hh
    linarith
  have hc : (∫ z, (Q u).q (p.T z) ∂seedLaw) ≤ ∫ z, (Q u).q z + a * (p.T z - z) ∂seedLaw :=
    integral_mono hi (hj.add hk) h
  have he : (∫ z, (Q u).q z ∂seedLaw) = ∫ w, G (u,w) ∂stdGaussian (E d) :=
    (Q u).integral_eq measurable_id
  have hz : (∫ z, z ∂seedLaw) = 0 := by simp [seedLaw,integral_id_gaussianReal]
  rw [integral_add hj hk, integral_const_mul, integral_sub ht hs, hz,sub_zero,he] at hc
  exact hc.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (p.mean_drift ls hn hl)
    a.coe_nonneg))

theorem warped_mean (rearrange : Ehrhard) (ls : Gross) (hn : 0 < n) (hl : 0 ≤ l)
    (h : jointLip D G) (Q : Family G a) (p : Profile ε l) :
    (∫ x, warped Q p.T x ∂stdGaussian (Paired e)) ≤
      (∫ u, (∫ w, G (u,w) ∂stdGaussian (E d)) ∂stdGaussian (E e)) + a * drift n l := by
  have hB := warped_regular rearrange h Q p.lip
  have hi := lipschitz_integrable hB
  have hj := (paired_integrable hB.continuous.measurable hi).integral_prod_left
  have hk := (joint_integrable h).integral_prod_left
  rw [paired_integral hB.continuous.measurable hi]
  have hc : (∫ u, (∫ z, (Q u).q (p.T z) ∂seedLaw) ∂stdGaussian (E e)) ≤
      ∫ u, (∫ w, G (u,w) ∂stdGaussian (E d)) + a * drift n l ∂stdGaussian (E e) :=
    integral_mono hj (hk.add (integrable_const _)) (warped_slice_mean ls hn hl Q p)
  rw [integral_add hk (integrable_const _),integral_const,probReal_univ,one_smul] at hc
  exact hc

theorem warped_tail (rearrange : Ehrhard) (ls : Gross) (hn : 0 < n)
    (hl : 0 ≤ l) (hD : 0 < D) (h : jointLip D G)
    (Q : Family G a) (p : Profile ε l) (v : ℝ) :
    (∫ u, (∫ z, above v ((Q u).q (p.T z)) ∂seedLaw) ∂stdGaussian (E e)) ≤
      psi ((v - (∫ u, (∫ w, G (u,w) ∂stdGaussian (E d)) ∂stdGaussian (E e)) -
        a * drift n l) / D) := by
  have hB := warped_regular rearrange h Q p.lip
  have hhi := above_integrable (μ := stdGaussian (Paired e)) hB.continuous.measurable v
  have he := paired_integral (B := fun x => above v (warped Q p.T x))
    ((above_measurable v).comp hB.continuous.measurable) hhi
  refine he.symm.le.trans (gaussian_excess rearrange hB ?_)
  rw [mul_div_cancel₀ _ (NNReal.coe_pos.mpr hD).ne']
  linarith only [warped_mean rearrange ls hn hl h Q p]

end GaussianTilts.Paper.Balanced
