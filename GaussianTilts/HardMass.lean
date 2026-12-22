module

public import GaussianTilts.HardBall

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set Metric
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Paper.Hard

variable {d m n : ℕ}

theorem Reads.pad {F : ℝ × E d → ℝ≥0∞} (h : Reads n F) (hn : n ≤ m) : Reads m F := by
  induction hn with
  | refl => exact h
  | step _ ih =>
    exact ⟨fun _ => 0, _, measurable_const, ih.pre (a := @Prod.fst ℝ ℝ) measurable_fst,
      fun _ _ => rfl⟩

def average (F : ℝ × E d → ℝ≥0∞) (v : E d) := ∫⁻ t, F (t,v) ∂seedLaw

theorem average_w {F : ℝ × E d → ℝ≥0∞} (h : Measurable F) (h₁ : ∀ t, F t ≤ 1) :
    Weight (average F) := by
  refine ⟨h.lintegral_prod_left',fun v => ?_⟩
  unfold average
  exact (lintegral_mono (g := fun _ => 1) (fun _ => h₁ _)).trans (by simp)

theorem average_mul {F : ℝ × E d → ℝ≥0∞} (h : Measurable F)
    {w : E d → ℝ≥0∞} (hw : Measurable w) :
    (∫⁻ v, average F v * w v) = ∫⁻ t, ∫⁻ v, F (t,v) * w v ∂volume ∂seedLaw := by
  have h' : Measurable (fun t : ℝ × E d => F t * w t.2) := h.mul (hw.comp measurable_snd)
  refine Eq.trans ?_ (lintegral_lintegral_swap h'.aemeasurable).symm
  refine lintegral_congr fun v => ?_
  exact (lintegral_mul_const _ (h.comp (measurable_id.prodMk measurable_const))).symm

/-- Exact reduction of the averages over balls, simultaneous in the radius. -/
theorem Reads.mass {F : ℝ × E (2*m+n) → ℝ≥0∞} (h : Reads n F)
    (h₁ : ∀ t, F t ≤ 1) (hm : 0 < m) :
    ∃ b : E n → ℝ, UnitWeight b ∧
      ∀ p, ballMass (realPart (average F)) p = unitVol (2*m) * rad b m p := by
  obtain ⟨B,hB,hB₁,hcomp⟩ := h.compress h₁
  refine ⟨realPart (average B),(average_w hB hB₁).realPart_w,fun p => ?_⟩
  rw [← ball_real (average_w h.measurable h₁), ← radial_real hm (average_w hB hB₁)]
  apply congrArg ENNReal.toReal
  have hw : Measurable ((Iio p).indicator (1 : ℝ → ℝ≥0∞)) :=
    measurable_const.indicator measurableSet_Iio
  rw [average_mul (w := fun v => (Iio p).indicator 1 (‖v‖^2)) h.measurable
    (hw.comp (measurable_id.norm.pow_const 2))]
  simp_rw [hcomp _ _ hw, radial_section hm]
  exact (average_mul (w := fun u => ENNReal.ofReal
    (unitVol (2*m) * max (p-‖u‖^2) 0 ^ m)) hB (by fun_prop)).symm

theorem volume_split (m n : ℕ) {w : ℝ → ℝ≥0∞} (hw : Measurable w) :
    (∫⁻ x : E (m+n), w (‖x‖^2)) =
      ∫⁻ u : E n, ∫⁻ v : E m, w (‖u‖^2 + ‖v‖^2) := by
  induction n generalizing w with
  | zero =>
    rw [volume_euclideanSpace_eq_dirac (Fin 0),lintegral_dirac]
    simp
  | succ n ih =>
    have h₁ : Measurable (fun v : E (m+n+1) => w (‖v‖^2)) :=
      hw.comp (measurable_id.norm.pow_const 2)
    have h₂ : Measurable (fun z : E (n+1) × E m => w (‖z.1‖^2 + ‖z.2‖^2)) :=
      hw.comp ((measurable_fst.norm.pow_const 2).add (measurable_snd.norm.pow_const 2))
    refine (volume_join h₁).trans (Eq.trans ?_ (volume_join h₂.lintegral_prod_right').symm)
    refine lintegral_congr fun x => ?_
    simpa only [norm_join,add_assoc] using
      (ih (w := fun s => w (x^2+s)) (hw.comp (measurable_const.add measurable_id)))

def full (d : ℕ) : E d → ℝ := fun _ => 1

theorem full_w (d : ℕ) : UnitWeight (full d) :=
  ⟨measurable_const,fun _ => ⟨zero_le_one,le_rfl⟩⟩

theorem full_mass (d : ℕ) (p : ℝ) : ballMass (full d) p = volume.real (region d p) := by
  simp [ballMass,full]

theorem mass_split (n : ℕ) (hm : 0 < m) (p : ℝ) :
    ballMass (full (2*m+n)) p = unitVol (2*m) * rad (full n) m p := by
  have hq : ∀ d, Weight (fun _ : E d => 1) := fun _ => ⟨measurable_const,fun _ => le_rfl⟩
  have hw : Measurable ((Iio p).indicator (1 : ℝ → ℝ≥0∞)) :=
    measurable_const.indicator measurableSet_Iio
  have he := congrArg ENNReal.toReal (volume_split (2*m) n hw)
  have h₁ := ball_real (hq (2*m+n)) p
  have h₂ := radial_real hm (hq n) p
  simp only [one_mul] at h₁ h₂
  exact h₁.symm.trans (he.trans h₂)

end GaussianTilts.Paper.Hard
