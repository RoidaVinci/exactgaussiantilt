module

public import GaussianTilts.LocalReverseLaw

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Local

/-! Work on the reverse mixture. The second latent call uses a fresh
tape conditional on all earlier random choices, including the signs. -/

open Allocation
variable {d i : ℕ} {β T : Type*} [MeasurableSpace β] [MeasurableSpace T]
  {ν : Measure β} {μ : Measure T} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
  {l l₀ : Space d → β → ℝ} {δ ξ r B : ℝ}

theorem measurable_fixed_left {U V W : Type*} [MeasurableSpace U] [MeasurableSpace V]
    [MeasurableSpace W] {f : U × V → W} (hf : Measurable f) (u : U) :
    Measurable (fun v => f (u,v)) := hf.comp (f := fun v => (u,v))
      (measurable_const.prodMk measurable_id)

omit [IsProbabilityMeasure μ] in
theorem mixture_cost {c : ReverseTape d T → ℕ} (hc : Measurable c) (hr : 0 < r)
    (he : ∀ p, c (.inl p) = 0)
    (hi : ∀ i, queryCost (branchLaw d i μ) (fun x => c (enter d i x)) r ≤ ENNReal.ofReal B) :
    queryCost (reverseLaw d μ) c r ≤ ENNReal.ofReal B := by
  have hm : Measurable (fun t => (c t:ℝ≥0∞)^r) :=
    (measurable_of_countable (fun n : ℕ => (n:ℝ≥0∞)^r)).comp hc
  rw [← ENNReal.rpow_le_rpow_iff hr, queryCost_pow _ _ hr, queryMoment,
    reverse_lintegral _ _ hm]
  have hi' (i : ℕ) : (∫⁻ x, (c (enter d i x):ℝ≥0∞)^r ∂branchLaw d i μ) ≤
      ENNReal.ofReal B ^ r := by
    have h := ENNReal.rpow_le_rpow (hi i) hr.le
    rw [queryCost_pow _ _ hr] at h
    exact h
  refine le_trans (mul_le_mul_right
    (add_le_add (show (∫⁻ p, (c (.inl p):ℝ≥0∞)^r ∂broadLaw d) ≤ ENNReal.ofReal B ^ r by
      simp [he, ENNReal.zero_rpow_of_pos hr])
      (Finset.sum_le_sum (fun i _ => mul_le_mul_right (hi' i) _))) _) ?_
  rw [← Finset.sum_mul, ← one_add_mul, ← mass_enn, ← mul_assoc,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (mass_pos d)).ne' ENNReal.ofReal_ne_top, one_mul]

namespace Source
variable (D : Source d β T)

theorem branchFirst_cost (hr : 0 < r)
    (hC : ∀ u, queryCost μ (D.work u) r ≤ ENNReal.ofReal B) (i : ℕ) :
    queryCost (branchLaw d i μ) (D.branchFirst i) r ≤ ENNReal.ofReal B := by
  have hm := D.branchFirst_measurable i
  refine product_cost hm hr fun j => ?_
  refine product_cost (measurable_fixed_left hm j) hr fun z => ?_
  let u := proposalCenter z i
  let rest := (columnLaw d (rows i)).prod ((signLaw (rows i)).prod (tailLaw d μ))
  have hp : MeasurePreserving Prod.fst (μ.prod rest) μ := measurePreserving_fst
  have hu : Measurable (D.work u) := D.work_measurable measurable_const measurable_id
  exact (queryCost_comp hp hu r).trans_le (hC u)

theorem branchSecond_cost (hl : Measurable (Function.uncurry l)) (δ : ℝ)
    (hr : 0 < r) (hC : ∀ u, queryCost μ (D.work u) r ≤ ENNReal.ofReal B) (i : ℕ) :
    queryCost (branchLaw d i μ) (D.branchSecond l δ i) r ≤ ENNReal.ofReal B := by
  have hm := D.branchSecond_measurable hl δ i
  refine product_cost hm hr fun j => ?_
  have hj := measurable_fixed_left hm j
  refine product_cost hj hr fun z => ?_
  have hz := measurable_fixed_left hj z
  refine product_cost hz hr fun t => ?_
  have ht := measurable_fixed_left hz t
  refine product_cost ht hr fun V => ?_
  have hV := measurable_fixed_left ht V
  refine product_cost hV hr fun b => ?_
  let v := D.draw (proposalCenter z i) t
  let u := initialCenter (rawJoint l δ i j z v V b).1 i j
  have hp : MeasurePreserving Prod.fst (tailLaw d μ) μ := measurePreserving_fst
  have hu : Measurable (D.work u) := D.work_measurable measurable_const measurable_id
  exact (queryCost_comp hp hu r).trans_le (hC u)

theorem reverseOther_cost (hr : 0 < r) :
    queryCost (reverseLaw d μ) reverseOther r ≤ ENNReal.ofReal (reverseFactor r) := by
  have hm : Measurable (fun t : ReverseTape d T => (reverseOther t:ℝ≥0∞)^r) :=
    (measurable_of_countable (fun n : ℕ => (n:ℝ≥0∞)^r)).comp reverseOther_measurable
  have hi : (ENNReal.ofReal (mass d))⁻¹ ≤ 1 := ENNReal.inv_le_one.mpr
    (ENNReal.ofReal_one.symm.trans_le (ENNReal.ofReal_mono (mass_ge d)))
  have he (p : Pair d) : reverseOther (Sum.inl (β := Σ i, BranchTape d i T) p) = 0 := rfl
  have hb (i : ℕ) (x : BranchTape d i T) : reverseOther (enter d i x) = workCap i := rfl
  rw [queryCost_moment _ _ hr, queryMoment, reverse_lintegral _ _ hm]
  simp only [he, hb, Nat.cast_zero, ENNReal.zero_rpow_of_pos hr, lintegral_const,
    measure_univ, mul_one, zero_add]
  have hn (i : ℕ) : 0 ≤ coeff i * (workCap i:ℝ)^r :=
    mul_nonneg (coeff_pos i).le (by positivity)
  unfold reverseFactor
  rw [← ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (by positivity) (tsum_nonneg hn))
      (by positivity)]
  refine ENNReal.rpow_le_rpow ?_ (by positivity)
  refine le_trans (mul_le_mul_left hi _) ?_
  rw [one_mul]
  refine le_trans ?_ (ENNReal.ofReal_mono (mul_le_mul_of_nonneg_left
    ((work_coeff_summable hr).sum_le_tsum (Finset.range (lastLevel d+1)) (fun i _ => hn i))
      (by positivity)))
  rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg
    (fun i _ => mul_nonneg (by positivity) (hn i))]
  refine Finset.sum_le_sum (fun i _ => ?_)
  rw [← mul_assoc]
  change _ ≤ ENNReal.ofReal (weight i * (workCap i:ℝ)^r)
  rw [ENNReal.ofReal_mul (weight_pos i).le, ← ENNReal.ofReal_rpow_of_nonneg
    (by positivity) hr.le, ENNReal.ofReal_natCast]

theorem reverse_cost (hl : Measurable (Function.uncurry l)) (δ : ℝ)
    (hr : 1 ≤ r) (hB : 0 ≤ B)
    (hC : ∀ u, queryCost μ (D.work u) r ≤ ENNReal.ofReal B) :
    queryCost (reverseLaw d μ) (D.reverseWork l δ) r ≤
      ENNReal.ofReal (2*B + reverseFactor r) := by
  have hr' := zero_lt_one.trans_le hr
  have h₁ := D.reverseFirst_measurable
  have h₂ := D.reverseSecond_measurable hl δ
  have hb₁ := mixture_cost h₁ hr' (fun _ => rfl) (D.branchFirst_cost hr' hC)
  have hb₂ := mixture_cost h₂ hr' (fun _ => rfl) (D.branchSecond_cost hl δ hr' hC)
  have hb := (queryCost_add (reverseLaw d μ) h₁ h₂ hr).trans (add_le_add hb₁ hb₂)
  rw [two_mul, ENNReal.ofReal_add (add_nonneg hB hB) (reverseFactor_nonneg r),
    ENNReal.ofReal_add hB hB]
  exact (queryCost_add _ (h₁.add h₂) reverseOther_measurable hr).trans
    (add_le_add hb (reverseOther_cost hr'))

variable {D}

theorem estimate (hd : 0 < d) (H : Regular ν l l₀ δ ξ) (hξ : ξ ≤ tol d δ)
    (hD : D.Exact ν μ l) (hr : 1 ≤ r) (hB : 0 ≤ B)
    (hC : ∀ u, queryCost μ (D.work u) r ≤ ENNReal.ofReal B) :
    Estimate (D.ops ν δ H.measurable) (forwardLaw d μ) (reverseLaw d μ)
      (normalizedLog ν l δ) r B where
  law := ops_law hd H hξ hD
  k := mass_le d
  log x := ⟨D.forwardLog_integrable H.measurable δ x, forwardLog_lower hd H hξ hD x⟩
  integrable := (forward_real_moment hd H hξ hD).1
  moment := (forward_real_moment hd H hξ hD).2
  reverse := D.reverse_cost H.measurable δ hr hB hC
  forward _ hq := forward_cost hd H hξ hD hr hB hC hq

end Source
end GaussianTilts.Local
