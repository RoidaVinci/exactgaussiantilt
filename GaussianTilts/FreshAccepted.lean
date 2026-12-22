module

public import GaussianTilts.FreshTrial

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter
open scoped ENNReal
noncomputable section
namespace GaussianTilts.Paper.Fresh

variable {d : ℕ} {K : Kernel (E d) ℝ} [IsMarkovKernel K]
  {f : E d → ℝ} {ξ B : ℝ} {Y : E d → unitInterval → ℝ}
  {P : Proposal d}

def massFactor (P : Proposal d) (K : Kernel (E d) ℝ) [IsMarkovKernel K] :=
  ∫⁻ v, ENNReal.ofReal (ratio (v ∘ P.index) (effective K)) ∂tables P.site K

theorem Fit.mass_lower (hp : Fit P K f) (h : Support K f ξ) (hξ : ξ ≤ 1)
    (hf : Lip (√B) f) : ENNReal.ofReal (Real.exp (-4)) ≤ massFactor P K := by
  have hi := (observed_iff.mp (h.observed hf)).integrable_exp
  refine le_trans (b :=
    ∫⁻ _v, ENNReal.ofReal (Real.exp (-4)) ∂tables P.site K) (by simp) ?_
  refine lintegral_mono_ae ?_
  filter_upwards [hp] with v hv
  refine ENNReal.ofReal_mono (ratio_lower (g := v ∘ P.index) hv.2.1 hi (fun x => ?_))
  simp only [Function.comp_apply]
  linarith [(abs_le.mp (hv.1 x)).2,(abs_le.mp (h.close x)).1]

theorem Fit.conditional (hp : Fit P K f) (h : Support K f ξ) (hξ : ξ ≤ 1)
    (hf : Lip (√B) f) (hY : Measurable (Function.uncurry Y)) (hlaw : ∀ x, volume.map (Y x) = K x)
    {φ : E d → ℝ≥0∞} (hφ : Measurable φ) :
    ∀ᵐ v ∂tables P.site K,
      (∫⁻ t, ∫⁻ u, (P.accept Y).indicator (fun q => φ (P.output q)) ((v,t),u)
        ∂uniforms ∂P.tree.μ) =
      ENNReal.ofReal (ratio (v ∘ P.index) (effective K)) * ∫⁻ x, φ x ∂target (effective K) := by
  have hi := (observed_iff.mp (h.observed hf)).integrable_exp
  filter_upwards [hp] with v hv
  let g := v ∘ P.index
  have hm : Measurable g := (measurable_of_countable v).comp P.index_m
  have hw : Measurable (fun x =>
      ENNReal.ofReal (Real.exp (effective K x - g x - 2)) * φ x) :=
    (((effective_measurable K).sub hm).sub_const 2).exp.ennreal_ofReal.mul hφ
  have hout : Measurable (fun t => P.X (v,t)) := P.X_m.comp (measurable_const.prodMk measurable_id)
  rw [← correction (g := g) hv.2.1 hi, show target g = P.tree.μ.map (fun t => P.X (v,t))
    from hv.2.2.symm,lintegral_map hw hout]
  refine lintegral_congr fun t => ?_
  have hcoin := fresh_test h hξ hY hlaw (P.X (v,t)) (g (P.X (v,t))) (hv.1 _) (φ (P.X (v,t)))
  refine Eq.trans ?_ hcoin
  refine lintegral_congr fun u => ?_
  simp only [Set.indicator,Proposal.accept,Set.mem_ofPred_eq,Proposal.output,
    g,Function.comp_apply]
  split <;> rename_i hs <;> simp [hs]

theorem Fit.accepted (hp : Fit P K f) (h : Support K f ξ) (hξ : ξ ≤ 1)
    (hf : Lip (√B) f) (hY : Measurable (Function.uncurry Y)) (hlaw : ∀ x, volume.map (Y x) = K x) :
    ((P.law K).restrict (P.accept Y)).map P.output =
      massFactor P K • target (effective K) := by
  have := (observed_iff.mp (h.observed hf)).probability
  ext s hs
  have hφ : Measurable (s.indicator (1 : E d → ℝ≥0∞)) := measurable_const.indicator hs
  have hm : Measurable ((P.accept Y).indicator (fun q => s.indicator 1 (P.output q) : P.Tape → ℝ≥0∞)) :=
    (hφ.comp P.output_m).indicator (P.accept_m hY)
  rw [← lintegral_indicator_one hs,lintegral_map hφ P.output_m,
    ← lintegral_indicator (P.accept_m hY),Proposal.law,lintegral_prod _ hm.aemeasurable,
    lintegral_prod _ hm.lintegral_prod_right'.aemeasurable,
    lintegral_congr_ae (hp.conditional h hξ hf hY hlaw hφ)]
  simp only [lintegral_indicator_one hs, smul_apply,smul_eq_mul,massFactor]
  rw [lintegral_mul_const' _ _ (measure_ne_top _ _)]

theorem Fit.success (hp : Fit P K f) (h : Support K f ξ) (hξ : ξ ≤ 1)
    (hf : Lip (√B) f) (hY : Measurable (Function.uncurry Y)) (hlaw : ∀ x, volume.map (Y x) = K x) :
    P.law K (P.accept Y) = massFactor P K := by
  have := (observed_iff.mp (h.observed hf)).probability
  have he := congrArg (fun m : Measure (E d) => m Set.univ) (hp.accepted h hξ hf hY hlaw)
  simpa only [Measure.map_apply P.output_m MeasurableSet.univ,Set.preimage_univ,
    Measure.restrict_apply_univ,smul_apply,measure_univ,smul_eq_mul,mul_one] using he

end GaussianTilts.Paper.Fresh
