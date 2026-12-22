module

public import GaussianTilts.LocalCompletePlate

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Local

/-! The exchange identity in Appendix D.3 and the local part of the reverse law in Appendix G.2. Both
record maps are deterministic functions of the actual tapes. Equality
is of measures on the full record, including the latent variable. -/

open scoped Classical
namespace Full
variable {d i : ℕ} {β T : Type*} [MeasurableSpace β] [MeasurableSpace T]
  {ν : Measure β} {μ : Measure T} {l l₀ : Space d → β → ℝ} {δ ξ : ℝ}
  {Ω : Type*} [MeasurableSpace Ω]

variable {g : Record d β → ℝ≥0∞} {D : Source d β T}

def weighted (l : Space d → β → ℝ) (δ : ℝ) (g : Record d β → ℝ≥0∞) (x : Record d β) :=
  ENNReal.ofReal (value l δ x) * g x

theorem weighted_measurable (hl : Measurable (Function.uncurry l)) (δ : ℝ) (hg : Measurable g) :
    Measurable (weighted l δ g) :=
  (value_measurable hl δ).ennreal_ofReal.mul hg

omit [MeasurableSpace β] in
theorem selected_weighted (l : Space d → β → ℝ) (δ : ℝ)
    (i j : ℕ) (g : Record d β → ℝ≥0∞) (x : Joint d (rows i) β) (a : Tests d) :
    selectedTest l δ i j (weighted l δ g) x a =
      ENNReal.ofReal (jointScore l δ i j x) * selectedTest l δ i j g x a := by
  simp only [selectedTest,Set.indicator_apply]
  split
  · rfl
  · rw [mul_zero]

omit [MeasurableSpace β] in
theorem scored_eq (l : Space d → β → ℝ) (δ : ℝ) (i j : ℕ)
    (g : Record d β → ℝ≥0∞) :
    scored (angle d i j) (coeff i) (trialSignal l δ (halfWidth d i) (bias i))
      (onInterior l δ i j g) =
    onInterior l δ i j (weighted l δ g) := by
  ext1 x
  change ENNReal.ofReal (jointScore l δ i j x) * onInterior l δ i j g x = _
  rw [onInterior,onInterior]
  split
  · simp only [averageTest,selected_weighted,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  · rw [mul_zero]

theorem reverse_stage [IsProbabilityMeasure ν] (H : Regular ν l l₀ δ ξ)
    (i j : ℕ) (hg : Measurable g) :
    reverseStage ν l δ i j g = forwardStage ν l δ i j (weighted l δ g) := by
  rw [reverseStage,forwardStage,reverse_joint (P := initialPotential l i j) (Q := currentPotential l i)
    (rows_pos i) (angle d i j) (coeff_pos i).le
    (fun _ => H.finite _) (fun _ => H.finite _)
    (initialPotential_measurable H.measurable i j)
    (trialSignal_measurable H.measurable δ (halfWidth d i) (bias i))
    (onInterior_measurable H.measurable δ i j hg),scored_eq]

def reveal (D : Source d β T) (l : Space d → β → ℝ) (δ : ℝ) (g : Record d β → ℝ≥0∞) :=
  (D.reverseOK l δ).indicator (fun t => g (reverse D l δ t))

theorem reveal_measurable (D : Source d β T) (hl : Measurable (Function.uncurry l))
    (δ : ℝ) (hg : Measurable g) : Measurable (reveal D l δ g) :=
  (hg.comp (reverse_measurable D hl δ)).indicator (D.reverseOK_measurable hl δ)

theorem reveal_branch (D : Source d β T) (l : Space d → β → ℝ) (δ : ℝ)
    (g : Record d β → ℝ≥0∞) (i : ℕ) (t : BranchTape d i T) :
    reveal D l δ g (enter d i t) = successful D l δ i g t := by
  simp only [reveal,successful,Set.indicator_apply]
  rfl

theorem reveal_exterior (D : Source d β T) (l : Space d → β → ℝ) (δ : ℝ)
    (g : Record d β → ℝ≥0∞) (p : Pair d) :
    reveal D l δ g (.inl p) = {p | inside p}ᶜ.indicator (fun p => g (.inl p)) p := by
  rw [reveal]
  by_cases hp : p ∈ {p | inside p}ᶜ
  · rw [Set.indicator_of_mem hp,Set.indicator_of_mem
      (show Sum.inl p ∈ D.reverseOK l δ from hp)]
    rfl
  · rw [Set.indicator_of_notMem hp,Set.indicator_of_notMem
      (show Sum.inl p ∉ D.reverseOK l δ from hp)]

variable [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]

theorem reverse_integral (hd : 0 < d) (H : Regular ν l l₀ δ ξ) (hξ : ξ ≤ tol d δ)
    (hD : D.Exact ν μ l) (hg : Measurable g) :
    (∫⁻ t in D.reverseOK l δ, g (reverse D l δ t) ∂reverseLaw d μ) =
      (ENNReal.ofReal (mass d))⁻¹ *
        ∫⁻ z, weighted l δ g (forward D l δ z) ∂(gaussian d).prod (forwardLaw d μ) := by
  have hb : Measurable (fun z : Pair d × ℝ => g (.inl z.1)) :=
    hg.comp (measurable_inl.comp measurable_fst)
  rw [← lintegral_indicator (D.reverseOK_measurable H.measurable δ),
    forward_integral hD H.measurable δ (weighted_measurable H.measurable δ hg)]
  change (∫⁻ t, reveal D l δ g t ∂reverseLaw d μ) = _
  rw [reverse_lintegral d μ (reveal_measurable D H.measurable δ hg)]
  simp_rw [reveal_exterior,reveal_branch,branch_integral hd H hξ hD _ hg,
    reverse_stage H _ _ hg]
  rw [add_comm, broad_reverse hb]
  rfl

theorem success_lintegral (hd : 0 < d) (H : Regular ν l l₀ δ ξ) (hξ : ξ ≤ tol d δ)
    (hD : D.Exact ν μ l) (hg : Measurable g) :
    (∫⁻ t in D.reverseOK l δ, g (reverse D l δ t) ∂reverseLaw d μ) =
      ∫⁻ z, ENNReal.ofReal (D.forwardScore l δ z.1 z.2 / mass d) *
        g (forward D l δ z) ∂(gaussian d).prod (forwardLaw d μ) := by
  have hp : (ENNReal.ofReal (mass d))⁻¹ ≠ ∞ :=
    ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (mass_pos d)).ne'
  rw [reverse_integral hd H hξ hD hg, ← lintegral_const_mul' _ _ hp]
  refine lintegral_congr_ae (Eventually.of_forall fun z => ?_)
  dsimp only
  rw [weighted,forward_value,ENNReal.ofReal_div_of_pos (mass_pos d),ENNReal.div_eq_inv_mul,
    mul_assoc]

/-- Exact success measure on the unprojected record. The projected law
used in the executable procedure retains just the first coordinate of
the pair and the value, as certified by forward_pair, forward_value,
reverse_pair and reverse_value. -/
theorem joint_law (hd : 0 < d) (H : Regular ν l l₀ δ ξ) (hξ : ξ ≤ tol d δ)
    (hD : D.Exact ν μ l) :
    ((reverseLaw d μ).restrict (D.reverseOK l δ)).map (reverse D l δ) =
      (((gaussian d).prod (forwardLaw d μ)).withDensity
        (fun z => ENNReal.ofReal (D.forwardScore l δ z.1 z.2 / mass d))).map
          (forward D l δ) := by
  ext1 s hs
  have hg : Measurable (s.indicator (1 : Record d β → ℝ≥0∞)) := measurable_const.indicator hs
  have hf := forward_measurable D H.measurable δ
  have hρ : Measurable (fun z : Space d × ForwardTape d T => ENNReal.ofReal (D.forwardScore l δ z.1 z.2 / mass d)) :=
    ((D.forwardScore_measurable H.measurable δ).div_const _).ennreal_ofReal
  rw [← lintegral_indicator_one hs, ← lintegral_indicator_one hs,
    lintegral_map hg (reverse_measurable D H.measurable δ), lintegral_map hg hf,
    lintegral_withDensity_eq_lintegral_mul _ hρ
      (show Measurable (fun z => s.indicator (1 : Record d β → ℝ≥0∞) (forward D l δ z)) from
        hg.comp hf)]
  exact success_lintegral hd H hξ hD hg

end Full
end GaussianTilts.Local
