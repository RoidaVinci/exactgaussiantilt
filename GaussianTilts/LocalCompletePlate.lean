module

public import GaussianTilts.LocalCompleteTail

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Local

/-! Exchange, the biased or fair sign draw and the first latent draw.
In this version the test function may inspect all fresh columns and
signs, the interval, the latent and the entire test tape. -/

open scoped Classical
namespace Full
variable {d i : ℕ} {β T : Type*} [MeasurableSpace β] [MeasurableSpace T]
  {ν : Measure β} {μ : Measure T} {l l₀ : Space d → β → ℝ} {δ ξ : ℝ}
  {Ω : Type*} [MeasurableSpace Ω]

variable {g : Record d β → ℝ≥0∞} {D : Source d β T}

def trials (ν : Measure β) (l : Space d → β → ℝ) (δ : ℝ) (i j : ℕ)
    (g : Record d β → ℝ≥0∞) (z : Space d) (v : β) (V : MatrixSample d (rows i)) :=
  signTrials ν (fun ε => initialPotential l i j (recover (angle d i j) z ε V))
    (currentPotential l i z) v (rawSignal l δ i z v V)
    (fun ε => onInterior l δ i j g (recover (angle d i j) z ε V,v,ε,V))

def reverseStage (ν : Measure β) (l : Space d → β → ℝ) (δ : ℝ) (i j : ℕ)
    (g : Record d β → ℝ≥0∞) :=
  reverseRecord ν (angle d i j) (coeff i) (initialPotential l i j) (currentPotential l i)
    (trialSignal l δ (halfWidth d i) (bias i)) (onInterior l δ i j g)

def plate (D : Source d β T) (l : Space d → β → ℝ) (δ : ℝ) (i j : ℕ)
    (g : Record d β → ℝ≥0∞) (z : Space d) (v : β) (t : Plate d i T) :=
  tail D l δ i j g (rawJoint l δ i j z v t.1 t.2.1) t.2.2

def successful (D : Source d β T) (l : Space d → β → ℝ) (δ : ℝ) (i : ℕ)
    (g : Record d β → ℝ≥0∞) (t : BranchTape d i T) :=
  (D.branchOK l δ i).indicator (fun t => g (branch D l δ i t)) t

theorem plate_measurable (D : Source d β T) (hl : Measurable (Function.uncurry l)) (δ : ℝ)
    (i j : ℕ) (hg : Measurable g) (z : Space d) :
    Measurable (Function.uncurry (plate D l δ i j g z)) :=
  tail_measurable D hl δ i j hg (rawJoint_measurable hl δ i j (z := fun _ => z)
    measurable_const measurable_fst measurable_snd.fst measurable_snd.snd.fst)
    measurable_snd.snd.snd

theorem successful_measurable (D : Source d β T) (hl : Measurable (Function.uncurry l)) (δ : ℝ)
    (i : ℕ) (hg : Measurable g) : Measurable (successful D l δ i g) :=
  (hg.comp (branch_measurable D hl δ i)).indicator (D.branchOK_measurable hl δ i)

theorem successful_plate (D : Source d β T) (l : Space d → β → ℝ) (δ : ℝ) (i j : ℕ)
    (g : Record d β → ℝ≥0∞) (z : Space d) (t : T) (w : Plate d i T) :
    successful D l δ i g (j,z,t,w) =
      plate D l δ i j g z (D.draw (proposalCenter z i) t) w := by
  simp only [successful,branch,plate,tail,Set.indicator_apply]
  rfl

theorem signs_integral (hd : 0 < d) (H : Regular ν l l₀ δ ξ) (hξ : ξ ≤ tol d δ)
    (hD : D.Exact ν μ l) (i j : ℕ) (hg : Measurable g)
    (z : Space d) (v : β) (V : MatrixSample d (rows i)) :
    (∫⁻ b, ∫⁻ t, tail D l δ i j g (rawJoint l δ i j z v V b) t
      ∂tailLaw d μ ∂signLaw (rows i)) =
    ENNReal.ofReal (1/2:ℝ) * trials ν l δ i j g z v V := by
  simp_rw [tail_integral hd H hξ hD i j hg]
  simp only [rawJoint,center,recover_position]
  exact drawSigns_lintegral (rawSignal l δ i z v V)
    (fun ε => exchangeMass ν (initialPotential l i j (recover (angle d i j) z ε V))
        (currentPotential l i z) v *
      onInterior l δ i j g (recover (angle d i j) z ε V,v,ε,V))

variable [IsProbabilityMeasure μ]

theorem plate_integral (hd : 0 < d) (H : Regular ν l l₀ δ ξ) (hξ : ξ ≤ tol d δ)
    (hD : D.Exact ν μ l) (i j : ℕ) (hg : Measurable g) (z : Space d) (v : β) :
    (∫⁻ t, plate D l δ i j g z v t ∂plateLaw d i μ) =
    ENNReal.ofReal (1/2:ℝ) * ∫⁻ V, trials ν l δ i j g z v V ∂columnLaw d (rows i) := by
  have hm : Measurable (plate D l δ i j g z v) :=
    measurable_fixed_left (plate_measurable D H.measurable δ i j hg z) v
  rw [plateLaw,lintegral_prod _ hm.aemeasurable,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr_ae (Eventually.of_forall fun V => ?_)
  have hv := measurable_fixed_left hm V
  dsimp only
  rw [lintegral_prod _ hv.aemeasurable]
  exact signs_integral hd H hξ hD i j hg z v V

theorem initial_integral (hd : 0 < d) (H : Regular ν l l₀ δ ξ) (hξ : ξ ≤ tol d δ)
    (hD : D.Exact ν μ l) (i j : ℕ) (hg : Measurable g) (z : Space d) :
    (∫⁻ t, successful D l δ i g (j,z,t) ∂μ.prod (plateLaw d i μ)) =
    ENNReal.ofReal (1/2:ℝ) *
      ∫⁻ v, ∫⁻ V, trials ν l δ i j g z v V
        ∂columnLaw d (rows i) ∂ν.tilted (currentPotential l i z) := by
  have hm := measurable_fixed_left (measurable_fixed_left
    (successful_measurable D H.measurable δ i hg) j) z
  have hp := hD (proposalCenter z i)
  have hw : Measurable (fun v => ∫⁻ t, plate D l δ i j g z v t ∂plateLaw d i μ) :=
    (plate_measurable D H.measurable δ i j hg z).lintegral_prod_right'
  rw [lintegral_prod _ hm.aemeasurable]
  simp_rw [successful_plate]
  refine (hp.lintegral_comp hw).trans ?_
  simp_rw [plate_integral hd H hξ hD i j hg z]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rfl

theorem branch_integral (hd : 0 < d) (H : Regular ν l l₀ δ ξ) (hξ : ξ ≤ tol d δ)
    (hD : D.Exact ν μ l) (i : ℕ) (hg : Measurable g) :
    ENNReal.ofReal (weight i) *
      (∫⁻ t, successful D l δ i g t ∂branchLaw d i μ) =
    ∫⁻ j, reverseStage ν l δ i j g ∂intervalLaw d i := by
  have hm := successful_measurable D H.measurable δ i hg
  rw [branchLaw,lintegral_prod _ hm.aemeasurable, ← lintegral_const_mul' _ _
    ENNReal.ofReal_ne_top]
  refine lintegral_congr_ae (Eventually.of_forall fun j => ?_)
  have hj := measurable_fixed_left hm j
  dsimp only
  rw [lintegral_prod _ hj.aemeasurable]
  change ENNReal.ofReal (weight i) * (∫⁻ z, ∫⁻ t, successful D l δ i g (j,z,t)
    ∂μ.prod (plateLaw d i μ) ∂gaussian d) = _
  simp_rw [initial_integral hd H hξ hD i j hg]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc, weight_mix]
  rfl

end Full
end GaussianTilts.Local
