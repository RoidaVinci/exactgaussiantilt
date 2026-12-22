module

public import GaussianTilts.LocalBranch

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Local

/-! Integrating out the private tail, the independent coin vector and the
mixing bit, in that order, at fixed midpoint, latent value and columns. -/

variable {d i : ℕ} {β T : Type*} [MeasurableSpace β] [MeasurableSpace T]
  {ν : Measure β} {μ : Measure T} {l l₀ : Space d → β → ℝ} {δ ξ : ℝ}
  {g : Pair d × ℝ → ℝ≥0∞}

abbrev Plate (d i : ℕ) (T : Type*) :=
  MatrixSample d (rows i) × SignTape (rows i) × TailTape d T
abbrev plateLaw (d i : ℕ) (μ : Measure T) :=
  (columnLaw d (rows i)).prod ((signLaw (rows i)).prod (tailLaw d μ))

def privateTrials (ν : Measure β) (l : Space d → β → ℝ) (δ : ℝ) (i j : ℕ)
    (g : Pair d × ℝ → ℝ≥0∞) (z : Space d) (v : β) (V : MatrixSample d (rows i)) :=
  signTrials ν (fun ε => initialPotential l i j (recover (angle d i j) z ε V))
    (currentPotential l i z) v (rawSignal l δ i z v V)
    (fun ε => stopped l δ i j g (recover (angle d i j) z ε V,v,ε,V))

namespace Source
variable (D : Source d β T)

def plateReport (l : Space d → β → ℝ) (δ : ℝ) (i j : ℕ) (g : Pair d × ℝ → ℝ≥0∞)
    (z : Space d) (v : β) (t : Plate d i T) :=
  D.tailReport l δ i j g (rawJoint l δ i j z v t.1 t.2.1) t.2.2

theorem plateReport_measurable (hl : Measurable (Function.uncurry l)) (δ : ℝ) (i j : ℕ)
    (hg : Measurable g) (z : Space d) :
    Measurable (Function.uncurry (D.plateReport l δ i j g z)) :=
  D.tailReport_measurable hl δ i j hg (rawJoint_measurable hl δ i j (z := fun _ => z)
    measurable_const measurable_fst measurable_snd.fst measurable_snd.snd.fst)
    measurable_snd.snd.snd

variable {D}

theorem private_joint (hd : 0 < d) (H : Regular ν l l₀ δ ξ) (hξ : ξ ≤ tol d δ)
    (hD : D.Exact ν μ l) (hi : i ≤ lastLevel d) (j : ℕ)
    (g : Pair d × ℝ → ℝ≥0∞) (z : Space d) (v : β) (V : MatrixSample d (rows i)) :
    (∫⁻ b, ∫⁻ t, D.tailReport l δ i j g (rawJoint l δ i j z v V b) t
      ∂tailLaw d μ ∂signLaw (rows i)) =
    ENNReal.ofReal (1/2:ℝ) * privateTrials ν l δ i j g z v V := by
  simp_rw [tailReport_integral hd H hξ hD hi]
  simp only [rawJoint, center, recover_position]
  exact drawSigns_lintegral (rawSignal l δ i z v V)
    (fun ε => exchangeMass ν (initialPotential l i j (recover (angle d i j) z ε V))
        (currentPotential l i z) v *
      stopped l δ i j g (recover (angle d i j) z ε V,v,ε,V))

variable [IsProbabilityMeasure μ]

theorem plate_integral (hd : 0 < d) (H : Regular ν l l₀ δ ξ) (hξ : ξ ≤ tol d δ)
    (hD : D.Exact ν μ l) (hi : i ≤ lastLevel d) (j : ℕ)
    (hg : Measurable g) (z : Space d) (v : β) :
    (∫⁻ t, D.plateReport l δ i j g z v t ∂plateLaw d i μ) =
    ENNReal.ofReal (1/2:ℝ) *
      ∫⁻ V, privateTrials ν l δ i j g z v V ∂columnLaw d (rows i) := by
  have hm : Measurable (D.plateReport l δ i j g z v) :=
    (D.plateReport_measurable H.measurable δ i j hg z).comp (f := fun x => (v,x))
      (measurable_const.prodMk measurable_id)
  rw [plateLaw, lintegral_prod _ hm.aemeasurable,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr_ae (Eventually.of_forall fun V => ?_)
  have hV : Measurable (fun t => D.plateReport l δ i j g z v (V,t)) :=
    hm.comp (f := fun t => (V,t)) (measurable_const.prodMk measurable_id)
  dsimp only
  rw [lintegral_prod _ hV.aemeasurable]
  exact private_joint hd H hξ hD hi j g z v V

theorem draw_plate_integral (hd : 0 < d) (H : Regular ν l l₀ δ ξ) (hξ : ξ ≤ tol d δ)
    (hD : D.Exact ν μ l) (hi : i ≤ lastLevel d) (j : ℕ)
    (hg : Measurable g) (z : Space d) :
    (∫⁻ t, D.branchReport l δ i g (j,z,t) ∂μ.prod (plateLaw d i μ)) =
    ENNReal.ofReal (1/2:ℝ) *
      ∫⁻ v, ∫⁻ V, privateTrials ν l δ i j g z v V
        ∂columnLaw d (rows i) ∂ν.tilted (currentPotential l i z) := by
  have hm : Measurable (fun t => D.branchReport l δ i g (j,z,t)) :=
    (D.branchReport_measurable H.measurable δ i hg).comp (f := fun t => (j,z,t))
      (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  have hp := hD (proposalCenter z i)
  have hw : Measurable (fun v => ∫⁻ t, D.plateReport l δ i j g z v t ∂plateLaw d i μ) :=
    (D.plateReport_measurable H.measurable δ i j hg z).lintegral_prod_right'
  rw [lintegral_prod _ hm.aemeasurable]
  refine (hp.lintegral_comp hw).trans ?_
  simp_rw [plate_integral hd H hξ hD hi j hg z]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rfl

theorem branch_integral (hd : 0 < d) (H : Regular ν l l₀ δ ξ) (hξ : ξ ≤ tol d δ)
    (hD : D.Exact ν μ l) (hi : i ≤ lastLevel d) (hg : Measurable g) :
    ENNReal.ofReal (weight i) *
      (∫⁻ t, D.branchReport l δ i g t ∂branchLaw d i μ) =
    ∫⁻ j, levelReverse ν l δ i j g ∂intervalLaw d i := by
  have hm := D.branchReport_measurable H.measurable δ i hg
  rw [branchLaw, lintegral_prod _ hm.aemeasurable, ← lintegral_const_mul' _ _
    ENNReal.ofReal_ne_top]
  refine lintegral_congr_ae (Eventually.of_forall fun j => ?_)
  have hj : Measurable (fun t => D.branchReport l δ i g (j,t)) :=
    hm.comp (f := fun t => (j,t)) (measurable_const.prodMk measurable_id)
  dsimp only
  rw [lintegral_prod _ hj.aemeasurable]
  change ENNReal.ofReal (weight i) * (∫⁻ z, ∫⁻ t, D.branchReport l δ i g (j,z,t)
    ∂μ.prod (plateLaw d i μ) ∂gaussian d) = _
  simp_rw [draw_plate_integral hd H hξ hD hi j hg]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc, weight_mix]
  rfl

end Source
end GaussianTilts.Local
