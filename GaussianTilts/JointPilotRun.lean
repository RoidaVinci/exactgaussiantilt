module

public import GaussianTilts.JointPilot
public import GaussianTilts.JointSample

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Joint

open Pilot Transport

variable {d : ℕ} {f : Space d → ℝ} {p : Randomized d Unit ℝ} {A ε l : ℝ}

/-- The pilot can fail to locate the offset, but its hard cost cap
holds on every seed. -/
theorem pilot_execution {y : ℝ → ℝ} {N : ℝ → ℕ} (hl : 0 ≤ l)
    (hy : Measurable y) (hn : Measurable N)
    (ht : ∀ᵐ t ∂seedLaw, p.Runs f ((),t) (y t) (N t))
    (hb : ∀ t, (N t : ℝ) ≤ A)
    (he : seedLaw.real {t | 1 < |logZ f - y t|} ≤ ε/4) :
    ∃ U : Execution p f 1 A, Moment U l (l*A) ∧
      seedLaw.real {t | 1 < |logZ f - U.value () t|} ≤ ε/4 := by
  obtain ⟨s,hs,hm,hz⟩ := exists_measurable_superset_of_null (ae_iff.mp ht)
  have hc : Allocation.queryCost seedLaw N 1 ≤ ENNReal.ofReal A := by
    simp only [Allocation.queryCost,div_one,ENNReal.rpow_one]
    refine (lintegral_mono (g := fun _ => ENNReal.ofReal A) fun t => ?_).trans_eq (by simp)
    simpa only [ENNReal.ofReal_natCast] using ENNReal.ofReal_mono (hb t)
  let U : Execution p f 1 A :=
    { out := fun z => y z.2
      cost := fun z => N z.2
      ready := Prod.snd ⁻¹' sᶜ
      out_m := hy.comp measurable_snd
      cost_m := hn.comp measurable_snd
      ready_m := hm.compl.preimage measurable_snd
      ae_ready := fun _ => by
        change ∀ᵐ t ∂seedLaw, t ∉ s
        simpa only [ae_iff,not_not,ofPred_mem_eq] using hz
      runs := fun ⟨(),t⟩ h => by
        change t ∉ s at h
        exact of_not_not fun he' => h (hs he')
      bound := fun _ => hc
      nonneg := (Nat.cast_nonneg _).trans (hb 0) }
  refine ⟨U,fun _ => ?_,he⟩
  change (∫⁻ t, toll l (N t) ∂seedLaw) ≤ _
  refine (lintegral_mono (g := fun _ => ENNReal.ofReal (exp (l*A))) fun t => ?_).trans_eq
    (by simp)
  exact ENNReal.ofReal_mono (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hb t) hl))

/-- Markov's inequality applied to the exponential work certificate. -/
theorem Moment.tail {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {q : Randomized d X Y} {C : ℝ} {U : Execution q f 1 C}
    (h : Moment U l A) (hl : 0 ≤ l) (x : X) (n : ℕ) :
    seedLaw.real {t | n < U.charge x t} ≤ exp (A-l*n) := by
  have hm : Measurable (fun t => toll l (U.charge x t)) :=
    (measurable_of_countable (toll l)).comp (U.charge_m x)
  have hq : seedLaw {t | n < U.charge x t} ≤ ENNReal.ofReal (exp (A-l*n)) := by
    rw [exp_sub, ENNReal.ofReal_div_of_pos (exp_pos _)]
    refine le_trans (measure_mono ?_) ((meas_ge_le_lintegral_div hm.aemeasurable
      (ENNReal.ofReal_pos.mpr (exp_pos (l*n))).ne' ENNReal.ofReal_ne_top).trans
      (ENNReal.div_le_div_right (h x) _))
    intro t ht
    exact ENNReal.ofReal_mono (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.le_of_lt ht)) hl))
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hq).trans_eq
    (ENNReal.toReal_ofReal (exp_pos _).le)

end GaussianTilts.Joint
