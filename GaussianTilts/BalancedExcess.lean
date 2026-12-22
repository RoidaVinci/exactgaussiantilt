module

public import GaussianTilts.BalancedShift

@[expose] public section

/-! Gaussian excess bounds for monotone Lipschitz rearrangements. -/

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal
noncomputable section
namespace GaussianTilts.Paper.Balanced

variable {q : ℝ → ℝ} {K : ℝ≥0} {h t : ℝ}

theorem excess_integrable (z : ℝ) : Integrable (fun u => max (z-u) 0) seedLaw :=
  ((integrable_const z).sub' IsGaussian.integrable_id).pos_part

theorem excess_le (hm : Monotone q) (hl : LipschitzWith K q) (z : ℝ) :
    q z ≤ (∫ u, q u ∂seedLaw) + K * excess z := by
  have hb (u : ℝ) : q z ≤ q u + K * max (z-u) 0 := by
    rcases le_total u z with hu|hu
    · have hd := hl.dist_le_mul z u
      rw [Real.dist_eq,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hu),
        abs_of_nonneg (sub_nonneg.mpr (hm hu))] at hd
      rw [max_eq_left (sub_nonneg.mpr hu)]
      linarith
    · rw [max_eq_right (sub_nonpos.mpr hu),mul_zero,add_zero]
      exact hm hu
  have hi := seed_integrable hl
  have hj := (excess_integrable z).const_mul (K:ℝ)
  have hh : (∫ _u, q z ∂seedLaw) ≤ ∫ u, q u + K * max (z-u) 0 ∂seedLaw :=
    integral_mono (integrable_const _) (hi.add hj) hb
  rw [integral_add hi hj,integral_const_mul] at hh
  simpa only [integral_const,probReal_univ,one_smul] using! hh

theorem upper_bound (hm : Monotone q) (hl : LipschitzWith K q)
    (ht : (∫ u, q u ∂seedLaw) + K * t ≤ h) :
    (∫ x, above h (q x) ∂seedLaw) ≤ psi t := by
  have hi := above_integrable (μ := seedLaw) hl.continuous.measurable h
  refine le_csInf (Set.insert_nonempty _ _) ?_
  intro v hv
  rcases hv with rfl | ⟨z,hz,rfl⟩
  · simpa using (integral_mono hi (integrable_const (1:ℝ)) (fun x => (above_bounds _ _).2))
  · have he : q z ≤ h := (excess_le hm hl z).trans
      ((add_le_add le_rfl (mul_le_mul_of_nonneg_left hz K.coe_nonneg)).trans ht)
    rw [← integral_above]
    refine integral_mono hi (above_integrable measurable_id _) fun x => ?_
    unfold above
    split_ifs with hx hx hx
    · exact le_rfl
    · exact ((hm (le_of_not_gt hx) |>.trans he).not_gt (by assumption)).elim
    · exact zero_le_one
    · exact le_rfl

theorem shift_tail (ls : Gross) {n : ℕ} {ε : Word n} {l : ℝ} (p : Profile ε l)
    (hn : 0 < n) (hl : 0 ≤ l) (g : ℝ) :
    (∫ x, above g (p.T x) ∂seedLaw) ≤ psi (g - drift n l) := by
  refine upper_bound p.up p.lip ?_
  rw [NNReal.coe_one,one_mul]
  linarith [p.mean_drift ls hn hl]

section Rearrangement

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [BorelSpace X] {F : X → ℝ} {D : ℝ≥0}

theorem gaussian_excess (rearrange : Ehrhard) (hF : LipschitzWith D F)
    (hmean : (∫ x, F x ∂stdGaussian X) + D * t ≤ h) :
    (∫ x, above h (F x) ∂stdGaussian X) ≤ psi t := by
  obtain ⟨q,hm,hl,hmap,_⟩ := rearrange _ _ _ hF
  have hlaw : seedLaw.map q = _ := hmap
  have he : (∫ y, q y ∂seedLaw) = ∫ x, F x ∂stdGaussian X := by
    have hh := congrArg (fun μ => ∫ x, id x ∂μ) hlaw
    rw [integral_map hl.continuous.aemeasurable measurable_id.aestronglyMeasurable,
      integral_map hF.continuous.aemeasurable measurable_id.aestronglyMeasurable] at hh
    exact hh
  have htest := (above_measurable h).aestronglyMeasurable
      (μ := (stdGaussian X).map F)
  rw [← integral_map hF.continuous.aemeasurable htest,← hlaw,
    integral_map hl.continuous.aemeasurable (above_measurable h).aestronglyMeasurable]
  exact upper_bound hm hl (by rw [he]; exact hmean)

end Rearrangement

end GaussianTilts.Paper.Balanced
