module

public import GaussianTilts.LocalReverseOps

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Local

/-! The successful reverse law of the implemented operations, including
the exterior trial and normalization by the total proposal mass. -/

open Allocation
variable {d i : ℕ} {β T : Type*} [MeasurableSpace β] [MeasurableSpace T]
  {ν : Measure β} {μ : Measure T} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
  {l l₀ : Space d → β → ℝ} {δ ξ : ℝ} {g : Pair d × ℝ → ℝ≥0∞}

theorem broad_reverse (hg : Measurable g) :
    (∫⁻ p, {p | inside p}ᶜ.indicator (fun p => g (p,broadScore p)) p ∂broadLaw d) =
    ∫⁻ p, ENNReal.ofReal (broadScore p) * g (p,broadScore p) ∂outerPairs d := by
  have hm : Measurable (fun p => g (p,broadScore p)) :=
    hg.comp (measurable_id.prodMk broadScore_measurable)
  rw [broadLaw, pair_dilation (by norm_num), lintegral_withDensity_eq_lintegral_mul _
      (pairFactor_measurable (1/3)).ennreal_ofReal (hm.indicator (inside_measurable d).compl),
    outerPairs, ← lintegral_indicator (inside_measurable d).compl]
  exact lintegral_congr_ae (Eventually.of_forall fun p => by
    by_cases hp : p ∈ {p | inside p}ᶜ <;>
      simp only [Pi.mul_apply, Set.indicator, hp, ↓reduceIte, mul_zero, broadScore])

namespace Source
variable (D : Source d β T)

def reveal (l : Space d → β → ℝ) (δ : ℝ) (g : Pair d × ℝ → ℝ≥0∞) :=
  (D.reverseOK l δ).indicator (fun t => g (D.reversePair l δ t,D.reverseScore l δ t))

theorem reveal_measurable (hl : Measurable (Function.uncurry l)) (δ : ℝ) (hg : Measurable g) :
    Measurable (D.reveal l δ g) :=
  (hg.comp ((D.reversePair_measurable hl δ).prodMk
    (D.reverseScore_measurable hl δ))).indicator (D.reverseOK_measurable hl δ)

theorem reveal_enter (l : Space d → β → ℝ) (δ : ℝ) (i : ℕ) (g : Pair d × ℝ → ℝ≥0∞)
    (x : BranchTape d i T) :
    D.reveal l δ g (enter d i x) = D.branchReport l δ i g x := by
  rw [reveal, branchReport_eq]
  by_cases h : x ∈ D.branchOK l δ i
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem (show enter d i x ∈ D.reverseOK l δ from h)]
    rfl
  · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem
      (show enter d i x ∉ D.reverseOK l δ from h)]

theorem reveal_broad (l : Space d → β → ℝ) (δ : ℝ) (g : Pair d × ℝ → ℝ≥0∞) (p : Pair d) :
    D.reveal l δ g (.inl p) = {p | inside p}ᶜ.indicator (fun p => g (p,broadScore p)) p := by
  rw [reveal]
  by_cases h : p ∈ {p | inside p}ᶜ
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem
      (show Sum.inl p ∈ D.reverseOK l δ from h)]
    rfl
  · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem
      (show Sum.inl p ∉ D.reverseOK l δ from h)]

variable {D}

theorem reveal_lintegral (hd : 0 < d) (H : Regular ν l l₀ δ ξ) (hξ : ξ ≤ tol d δ)
    (hD : D.Exact ν μ l) (hg : Measurable g) :
    (∫⁻ t, D.reveal l δ g t ∂reverseLaw d μ) = (ENNReal.ofReal (mass d))⁻¹ *
      ((∫⁻ p, ∫⁻ x, ENNReal.ofReal (D.interiorScore l δ p x) * g (p,D.interiorScore l δ p x)
        ∂interiorLaw d μ ∂innerPairs d) +
       (∫⁻ p, ENNReal.ofReal (broadScore p) * g (p,broadScore p) ∂outerPairs d)) := by
  rw [reverse_lintegral _ _ (D.reveal_measurable H.measurable δ hg)]
  simp_rw [reveal_broad, reveal_enter]
  rw [broad_reverse hg, ← inner_pairs_reverse hD H hg, add_comm]
  refine congrArg (fun x => (ENNReal.ofReal (mass d))⁻¹ * (x+_)) ?_
  exact Finset.sum_congr rfl (fun i hi => branch_integral hd H hξ hD
    (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) hg)

theorem success_identity (hd : 0 < d) (H : Regular ν l l₀ δ ξ) (hξ : ξ ≤ tol d δ)
    (hD : D.Exact ν μ l) {f : Space d × ℝ → ℝ≥0∞} (hf : Measurable f) :
    let M := D.ops ν δ H.measurable
    (∫⁻ t in M.ok, f (M.exposed t) ∂reverseLaw d μ) =
      ∫⁻ z, M.density z * f (M.forwardPair z) ∂(gaussian d).prod (forwardLaw d μ) := by
  let g := fun x : Pair d × ℝ => f (x.1.1,x.2)
  have hg : Measurable g := hf.comp (measurable_fst.fst.prodMk measurable_snd)
  let F := fun x : Space d × ℝ => ENNReal.ofReal x.2 * f x
  have hF : Measurable F := measurable_snd.ennreal_ofReal.mul hf
  let M := D.ops ν δ H.measurable
  have he (z : Space d × ForwardTape d T) :
      M.density z * f (M.forwardPair z) =
      (ENNReal.ofReal (mass d))⁻¹ * F (z.1,D.forwardScore l δ z.1 z.2) := by
    change ENNReal.ofReal (D.forwardScore l δ z.1 z.2 / mass d) *
      f (z.1,D.forwardScore l δ z.1 z.2) = _
    rw [ENNReal.ofReal_div_of_pos (mass_pos _), ENNReal.div_eq_inv_mul, mul_assoc]
  have hz : (ENNReal.ofReal (mass d))⁻¹ ≠ ∞ :=
    ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (mass_pos d)).ne'
  change (∫⁻ t in M.ok, f (M.exposed t) ∂reverseLaw d μ) =
    ∫⁻ z, M.density z * f (M.forwardPair z) ∂(gaussian d).prod (forwardLaw d μ)
  simp_rw [he]
  rw [← lintegral_indicator M.measurableOK, lintegral_const_mul' _ _ hz,
    D.forward_formula H.measurable δ hF]
  exact reveal_lintegral hd H hξ hD hg

theorem ops_law (hd : 0 < d) (H : Regular ν l l₀ δ ξ) (hξ : ξ ≤ tol d δ)
    (hD : D.Exact ν μ l) :
    (D.ops ν δ H.measurable).ReverseLaw (gaussian d) (forwardLaw d μ) (reverseLaw d μ) := by
  let M := D.ops ν δ H.measurable
  change ((reverseLaw d μ).restrict M.ok).map M.exposed =
    (((gaussian d).prod (forwardLaw d μ)).withDensity M.density).map M.forwardPair
  ext1 s hs
  have hf : Measurable (s.indicator (1 : Space d × ℝ → ℝ≥0∞)) := measurable_const.indicator hs
  rw [← lintegral_indicator_one hs, ← lintegral_indicator_one hs, lintegral_map hf
    M.measurableExposed, lintegral_map hf M.measurablePair,
    lintegral_withDensity_eq_lintegral_mul _ M.measurableDensity (show Measurable (fun z => s.indicator (1 : Space d × ℝ → ℝ≥0∞) (M.forwardPair z)) from hf.comp M.measurablePair)]
  exact success_identity hd H hξ hD hf

end Source
end GaussianTilts.Local
