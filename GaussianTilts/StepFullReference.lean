module

public import GaussianTilts.StepFullPilot

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace Classical
noncomputable section
set_option synthInstance.maxSize 4096
namespace GaussianTilts.Step.Full

variable {d m : ℕ} {Ω β T : Type} [MeasurableSpace Ω] [MeasurableSpace β] [MeasurableSpace T]
  {μ : Measure Ω} {ν : Measure β} {ρ : Measure T}
  {D : Local.Source d β T} {l l₀ : Space d → β → ℝ} {δ ξ : ℝ}

variable [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ]

variable {p : Sensor d ℝ} {a : Slot d (ℝ × ℝ) → ℝ × ℝ}

/-! The forward and reverse laws in Appendix G.2 on the displayed array of candidates and
both pilot values, the real threshold and the triggered local record. -/

abbrev JointInput (d m : ℕ) (T : Type) :=
  (Batch d (ℝ × ℝ) m × ℝ) × Local.ForwardTape d T

def differences (c : Batch d (ℝ × ℝ) m) : Values m :=
  fun i => (c i).2.1 - (c i).2.2

theorem differences_meas : Measurable (differences (d := d) (m := m)) :=
  Measurable.of_eval fun i => (measurable_pi_apply i).snd.fst.sub
    (measurable_pi_apply i).snd.snd

def appendLocal (D : Local.Source d β T) (l : Space d → β → ℝ) (δ : ℝ)
    (t : JointInput d m T) : Shown d m β :=
  (t.1.1,t.1.2,if t.1.2 ≤ differences t.1.1 none then
    .inr (Local.Full.forward D l δ ((t.1.1 none).1,t.2)) else .inl ())

theorem appendLocal_meas (D : Local.Source d β T) (hl : Measurable (Function.uncurry l))
    (δ : ℝ) : Measurable (appendLocal (m := m) D l δ) := by
  have hu : Measurable (fun t : JointInput d m T => differences t.1.1 none) :=
    (measurable_pi_apply none).comp (differences_meas.comp measurable_fst.fst)
  have hw : Measurable (fun t : JointInput d m T => (t.1.1 none).1) :=
    ((measurable_pi_apply none).comp measurable_fst.fst).fst
  exact measurable_fst.fst.prodMk (measurable_fst.snd.prodMk
    (Measurable.ite (measurableSet_le measurable_fst.snd hu)
      (measurable_inr.comp ((Local.Full.forward_measurable D hl δ).comp
        (hw.prodMk measurable_snd))) measurable_const))

def usual (a : Pilots d) (D : Local.Source d β T) (l : Space d → β → ℝ) (δ : ℝ)
    (m : ℕ) (ρ : Measure T) :=
  (((Measure.pi (fun _ : Index m => pilotLaw a)).prod uniform).prod
    (Local.forwardLaw d ρ)).map (appendLocal D l δ)

/-- The array of independent pairs, the fresh threshold and the local
draw in the forward law are jointly realized on the original forward tape. -/
theorem reference_display (h : Reports p a) (D : Local.Source d β T)
    (hl : Measurable (Function.uncurry l)) (δ : ℝ) (m : ℕ) (ρ : Measure T)
    [IsProbabilityMeasure ρ] :
    (reference p D l δ seedLaw m ρ).map (showRecord a) = usual a D l δ m ρ := by
  have hp := (display_law h.measured m).prod (MeasurePreserving.id (Local.forwardLaw d ρ))
  rw [usual,← hp.map_eq,Measure.map_map (appendLocal_meas D hl δ) hp.measurable,
    reference,Measure.map_map (showRecord_meas h.measured) (forward_meas p D hl δ)]
  apply congrArg (fun f => (joint d seedLaw m (Local.forwardLaw d ρ)).map f)
  funext t
  have he : (t.1 none ∈ p.request) ↔ (display a t.1).2 ≤ differences (display a t.1).1 none := by
    change p.threshold (t.1 none).2 ≤ p.estimate (t.1 none) ↔ _
    rw [h.threshold,h.difference]
    rfl
  simp only [Function.comp_apply,forward,showRecord,appendLocal,he]
  rfl

def localValue (l : Space d → β → ℝ) (δ : ℝ) (q : Shown d m β) : ℝ :=
  Sum.elim (fun _ => 0) (Local.Full.value l δ) q.2.2

theorem localValue_meas (hl : Measurable (Function.uncurry l)) (δ : ℝ) :
    Measurable (localValue (m := m) l δ) :=
  (measurable_const.sumElim (Local.Full.value_measurable hl δ)).comp measurable_snd.snd

def likelihood (l : Space d → β → ℝ) (δ n : ℝ) (q : Shown d m β) :=
  ENNReal.ofReal ((Step.central (differences q.1) + kappa n * localValue l δ q) / mass d n)

theorem likelihood_meas (hl : Measurable (Function.uncurry l)) (δ n : ℝ) :
    Measurable (likelihood (m := m) l δ n) :=
  (((Step.central_meas.comp (differences_meas.comp measurable_fst)).add
    (measurable_const.mul (localValue_meas hl δ))).div_const _).ennreal_ofReal

omit [MeasurableSpace β] in
theorem likelihood_show (h : Reports p a) (l : Space d → β → ℝ) (δ n : ℝ)
    (q : Record d ℝ m β) : likelihood l δ n (showRecord a q) = density p l δ n q := by
  have hd : differences (showRecord a q).1 = values p q.1 :=
    funext fun i => (h.difference (q.1 i)).symm
  rw [likelihood,hd,Step.central_eq]
  rfl

def report (a : Pilots d) : Unit ⊕ Record d ℝ m β → Unit ⊕ Shown d m β :=
  Sum.elim Sum.inl (fun q => .inr (showRecord a q))

theorem report_meas (ha : Measurable a) : Measurable (report (m := m) (β := β) a) :=
  measurable_inl.sumElim (measurable_inr.comp (showRecord_meas ha))

/-- The reverse identity in Appendix G.2 for the real pair-valued pilot records. Failure has
the single stated atom. No success is conditioned on pilot accuracy. -/
theorem displayed_law (h : Reports p a) (hd : 0 < d) (H : Local.Regular ν l l₀ δ ξ)
    (hξ : ξ ≤ Local.tol d δ) (hD : D.Exact ν ρ l) (m : ℕ) (n : ℝ) :
    (back d seedLaw m ρ n).map (report a ∘ result p D l δ) =
      ((usual a D l δ m ρ).withDensity (likelihood l δ n)).map Sum.inr +
      ENNReal.ofReal (kappa n / mass d n *
        (Local.mass d - ∫ q, localValue l δ q ∂usual a D l δ m ρ)) •
      Measure.dirac (Sum.inl ()) := by
  refine Measure.ext_of_lintegral _ fun φ hφ => ?_
  have hi : Measurable (fun q => φ (.inr q)) := hφ.comp measurable_inr
  have hr := report_meas (m := m) (β := β) h.measured
  have hs := showRecord_meas (m := m) (β := β) h.measured
  have hu := likelihood_meas (m := m) H.measurable δ n
  rw [lintegral_map hφ (hr.comp (result_meas p D H.measurable δ)),lintegral_add_measure,
    lintegral_smul_measure,smul_eq_mul,lintegral_dirac' _ hφ,lintegral_map hφ measurable_inr,
    lintegral_withDensity_eq_lintegral_mul _ hu hi,
    ← reference_display h D H.measurable δ m ρ, lintegral_map (hu.mul hi) hs,
    integral_map hs.aemeasurable (localValue_meas H.measurable δ).aestronglyMeasurable]
  refine (result_integral p hd H hξ hD seedLaw n (hφ.comp hr)).trans ?_
  apply congrArg₂ (· + ·)
  · refine lintegral_congr fun q => ?_
    rw [Pi.mul_apply,likelihood_show h]
    rfl
  · rfl

end GaussianTilts.Step.Full
