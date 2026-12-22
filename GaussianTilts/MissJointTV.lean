module

public import GaussianTilts.MissJointCoverBound

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Set Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Miss.Joint

open Paper

variable {k m n d : ℕ} {L h R ε : ℝ}

def flag (d : ℕ) := (positive d).indicator (1 : Space (d+1) → ℝ)

theorem flag_integrable (f : ℝ → Space (d+1)) (hf : Measurable f) :
    Integrable (fun t => flag d (f t)) seedLaw :=
  (integrable_const (1:ℝ)).indicator ((positive_measurable _).preimage hf)

theorem flag_mean (f : ℝ → Space (d+1)) (hf : Measurable f) :
    (∫ t, flag d (f t) ∂seedLaw) = (seedLaw.map f).real (positive d) := by
  rw [measureReal_def,Measure.map_apply hf (positive_measurable d),← measureReal_def,
    ← integral_indicator_one ((positive_measurable _).preimage hf)]
  rfl

theorem flag_le (x : Space (d+1)) (S : Finset (Fin k)) :
    (-1:ℝ)^S.card * flag d x ≤ 1 := by
  unfold flag
  by_cases hx : x ∈ positive d
  · simp only [indicator_of_mem hx,Pi.one_apply,mul_one]
    exact le_trans (le_abs_self _) (by simp)
  · rw [indicator_of_notMem hx,mul_zero]; exact zero_le_one

theorem alt_le (k : ℕ) (f : Finset (Fin k) → ℝ)
    (h : ∀ S, (-1:ℝ)^S.card * f S ≤ 1) : alt f ≤ (2:ℝ)^k := by
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun S _ => h S)
  simpa [alt,Fintype.card_finset] using hh

theorem alt_tv {p p' : Finset (Fin k) → ℝ} (h : ∀ S, |p S - p' S| ≤ ε) :
    alt p' ≤ alt p + 2^k * ε := by
  have hle (S : Finset (Fin k)) :
      (-1:ℝ)^S.card * p' S ≤ (-1:ℝ)^S.card * p S + ε := by
    rw [← sub_le_iff_le_add',← mul_sub]
    refine le_trans (le_abs_self _) ?_
    simpa [abs_mul,abs_sub_comm (p' S)] using h S
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun S _ => hle S)
  simpa [alt,Finset.sum_add_distrib,Fintype.card_finset] using hh

theorem alt_measure (f : Finset (Fin k) → ℝ → Space (d+1)) (hm : ∀ S, Measurable (f S))
    {E : Set ℝ} (he : MeasurableSet E) (ho : ∀ t ∉ E, alt (fun S => flag d (f S t)) = 0) :
    alt (fun S => (seedLaw.map (f S)).real (positive d)) ≤ seedLaw.real E * 2^k := by
  let u S t := (-1:ℝ)^Finset.card S * flag d (f S t)
  have hi (S) (_ : S ∈ Finset.univ) : Integrable (u S) seedLaw :=
    (flag_integrable _ (hm S)).const_mul _
  have ht (t : ℝ) : (∑ S, u S t) ≤ E.indicator (fun _ => (2:ℝ)^k) t := by
    by_cases ht : t ∈ E
    · rw [indicator_of_mem ht]
      exact alt_le k (fun S => flag d (f S t)) (fun S => flag_le (f S t) S)
    · rw [indicator_of_notMem ht]
      exact (ho t ht).le
  have hh := integral_mono (integrable_finsetSum _ hi)
    ((integrable_const _).indicator he) ht
  rw [integral_finsetSum _ hi,integral_indicator_const _ he,smul_eq_mul] at hh
  convert hh using 1
  unfold alt
  exact Finset.sum_congr rfl fun S _ => by
    unfold u
    rw [integral_const_mul,flag_mean _ (hm S)]

theorem first_meas {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (F : X → Y → ℝ) (hF : Measurable (fun p : X × Y => F p.1 p.2)) (x : X) :
    Measurable (F x) := hF.comp (measurable_const.prodMk measurable_id)

theorem second_set {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (A : Set (X × Y)) (hA : MeasurableSet A) (y : Y) :
    MeasurableSet ((fun x => (x,y)) ⁻¹' A) := hA.preimage (measurable_id.prodMk measurable_const)

theorem alt_output (P : Sampler (k*m+1)) (hn : ∀ f t, P.done f t n) (hk : 1 ≤ k)
    (L h R : ℝ) (g : Family k m) :
    alt (fun S => (seedLaw.map (P.out (hard L h R S g))).real (positive (k*m))) ≤
      seedLaw.real ((fun t => (t,g)) ⁻¹' cover P n L h R) * 2^k := by
  refine alt_measure (fun S => P.out (hard L h R S g)) ?_ ?_ ?_
  · intro S
    apply P.out_measurable
    exact first_meas (hard L h R S) (hard_measurable L h R S) g
  · exact second_set _ (measurable_cover _ _ _ _ _) g
  · exact fun t ht => cancel_off_cover hk hn ht (flag (k*m))

end GaussianTilts.Miss.Joint
