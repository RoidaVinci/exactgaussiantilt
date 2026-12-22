module

public import GaussianTilts.LocalBiasedTrial

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Local

/-! Exact reverse law on each level, including the changing latent center.
F may include a first-stopping event or any measurable nonnegative test. -/

abbrev BiasData (d m : ℕ) (β : Type*) := Space d × β × MatrixSample d m
variable {d m : ℕ} {β : Type*} [MeasurableSpace β]
  {ν : Measure β} [IsProbabilityMeasure ν]
  {P : Pair d → β → ℝ} {Q : Space d → β → ℝ}
  {u : BiasData d m β → Fin m → ℝ} {k : ℝ}

def forwardRecord (ν : Measure β) (t : ℝ) (P : Pair d → β → ℝ)
    (F : Joint d m β → ℝ≥0∞) :=
  ∫⁻ p, ∫⁻ v, ∫⁻ ε, ∫⁻ G, F (p,v,ε,fresh t p ε G)
    ∂columnLaw d m ∂fair m ∂ν.tilted (P p) ∂pairLaw d

def weightedRecord (ν : Measure β) (P : Pair d → β → ℝ)
    (F : Joint d m β → ℝ≥0∞) (x : Joint d m β) :=
  ENNReal.ofReal (normalized ν (P x.1) x.2.1) * F x

omit [IsProbabilityMeasure ν] in
theorem forward_weight (ν : Measure β) (t : ℝ) (P : Pair d → β → ℝ)
    (F : Joint d m β → ℝ≥0∞) :
    forwardRecord ν t P F = forwardBase ν t (weightedRecord ν P F) := by
  unfold forwardRecord forwardBase weightedRecord
  simp_rw [lintegral_tilted, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rfl

theorem weighted_measurable (hp : Measurable (Function.uncurry P))
    {F : Joint d m β → ℝ≥0∞} (hF : Measurable F) :
    Measurable (weightedRecord ν P F) := by
  have hm : Measurable (fun x : Joint d m β => normalized ν (P x.1) x.2.1) :=
    (normalized_measurable hp).comp (f := fun x : Joint d m β => (x.1,x.2.1))
      (measurable_fst.prodMk measurable_snd.fst)
  exact hm.ennreal_ofReal.mul hF

def scored (t k : ℝ) (u : BiasData d m β → Fin m → ℝ)
    (F : Joint d m β → ℝ≥0∞) (x : Joint d m β) :=
  ENNReal.ofReal (score k (u (position t x.1, x.2.1, x.2.2.2)) x.2.2.1) * F x

theorem scored_measurable (t k : ℝ) (hu : Measurable u)
    {F : Joint d m β → ℝ≥0∞} (hF : Measurable F) : Measurable (scored t k u F) := by
  have hU : Measurable (fun x : Joint d m β => u (position t x.1,x.2.1,x.2.2.2)) :=
    hu.comp (((position_cont t).measurable.comp measurable_fst).prodMk
      (measurable_snd.fst.prodMk measurable_snd.snd.snd))
  exact ((score_measurable k).comp (hU.prodMk measurable_snd.snd.fst)).ennreal_ofReal.mul hF

/-- Each of the two trials is assigned mass exp(2) k. This expression integrates
out the branch label and exchange point, retaining all variables in the record. -/
def reverseRecord (ν : Measure β) (t k : ℝ) (P : Pair d → β → ℝ) (Q : Space d → β → ℝ)
    (u : BiasData d m β → Fin m → ℝ) (F : Joint d m β → ℝ≥0∞) :=
  ENNReal.ofReal (Real.exp 2 * k) *
  ∫⁻ z, ∫⁻ v, ∫⁻ V, signTrials ν (fun ε => P (recover t z ε V)) (Q z) v (u (z,v,V))
    (fun ε => F (recover t z ε V,v,ε,V))
      ∂columnLaw d m ∂ν.tilted (Q z) ∂gaussian d

theorem reverse_weight (t : ℝ) (hk : 0 ≤ k)
    (hp : ∀ p, Integrable (fun v => Real.exp (P p v)) ν)
    (hq : ∀ z, Integrable (fun v => Real.exp (Q z v)) ν)
    (u : BiasData d m β → Fin m → ℝ) (F : Joint d m β → ℝ≥0∞) :
    reverseRecord ν t k P Q u F = reverseBase ν t (weightedRecord ν P (scored t k u F)) := by
  rw [reverseRecord, reverseBase, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr_ae (Eventually.of_forall fun z => ?_)
  dsimp only
  rw [lintegral_tilted, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr_ae (Eventually.of_forall fun v => ?_)
  dsimp only
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr_ae (Eventually.of_forall fun V => ?_)
  dsimp only [weightedRecord, scored]
  simp_rw [recover_position]
  exact sign_trials_joint (p := fun ε => P (recover t z ε V))
    (fun _ => hp _) (hq _) hk v (u (z,v,V)) (fun ε => F (recover t z ε V,v,ε,V))

/-- The complete success submeasure identity at one level, before division by K.
The probabilities of drawing from the two latent laws are integrated explicitly. -/
theorem reverse_joint (hm : 0 < m) (t : ℝ) (hk : 0 ≤ k)
    (hp : ∀ p, Integrable (fun v => Real.exp (P p v)) ν)
    (hq : ∀ z, Integrable (fun v => Real.exp (Q z v)) ν)
    (hP : Measurable (Function.uncurry P)) (hu : Measurable u)
    {F : Joint d m β → ℝ≥0∞} (hF : Measurable F) :
    reverseRecord ν t k P Q u F = forwardRecord ν t P (scored t k u F) := by
  rw [reverse_weight t hk hp hq, joint_base hm t
    (weighted_measurable hP (scored_measurable t k hu hF)), forward_weight]

/-- Reusing the disintegration without bias or exchange. This law is used for
the score moment before imposing the radial and stopping events. -/
theorem fair_reverse (hm : 0 < m) (t : ℝ) (hQ : Measurable (Function.uncurry Q))
    {F : Joint d m β → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ z, ∫⁻ v, ∫⁻ V, ∫⁻ ε, F (recover t z ε V,v,ε,V) ∂fair m ∂columnLaw d m
      ∂ν.tilted (Q z) ∂gaussian d) = forwardRecord ν t (fun p => Q (position t p)) F := by
  have hQ' : Measurable (Function.uncurry (fun p : Pair d => Q (position t p))) :=
    hQ.comp (((position_cont t).measurable.comp measurable_fst).prodMk measurable_snd)
  rw [forward_weight, ← joint_base hm t (weighted_measurable hQ' hF)]
  unfold reverseBase weightedRecord
  simp_rw [recover_position, lintegral_tilted,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rfl

end GaussianTilts.Local
