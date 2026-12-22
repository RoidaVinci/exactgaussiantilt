module

public import GaussianTilts.PaperSeedObservation
public import GaussianTilts.PaperMinimax

@[expose] public section

open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace GaussianTilts.Paper

namespace Seed

variable {Ω Q Y : Type} [MeasurableSpace Ω] [MeasurableSpace Q] [MeasurableSpace Y]
  {A : Algorithm Q Y} {f : Q → ℝ}

theorem transfer {P : Routine Q Ω Y} {e : Ω → A.Ω}
    (he : ∀ n t h, A.action n (e t,h) = P.action n (t,h))
    {t : Ω} {y : Y} {n : ℕ} (h : P.EndsAt f t y n) : A.EndsAt f (e t) y n := by
  obtain ⟨q,hq,hend⟩ := h
  exact ⟨q,fun i => (he _ _ _).trans (hq i),(he _ _ _).trans hend⟩

theorem measurable_ends [Nonempty Q] [StandardBorelSpace Y]
    (A : Algorithm Q Y) (hf : Measurable f) {y : A.Ω → Y} {N : A.Ω → ℕ}
    (hy : Measurable y) (hN : Measurable N) :
    MeasurableSet {x | A.EndsAt f x (y x) (N x)} := by
  have e : {x | A.EndsAt f x (y x) (N x)} =
      ⋃ n, {x | N x = n} ∩ {x | (routine A).raw.Checked f x (y x) n} := by
    ext x
    constructor
    · intro h
      exact mem_iUnion.mpr ⟨N x,rfl,Routine.checked (A := routine A) h⟩
    · intro h
      obtain ⟨n,hn,he⟩ := mem_iUnion.mp h
      change N x = n at hn
      change A.EndsAt f x (y x) (N x)
      rw [hn]
      exact ends_of_checked he
  rw [e]
  exact MeasurableSet.iUnion fun n =>
    (hN (measurableSet_singleton n)).inter ((routine A).raw.checked_measurable hf hy n)

end Seed

open Seed in
/-- An unrestricted random tape gives exactly the same observable
behavior as an algorithm with a standard Borel tape. -/
theorem seed : SeedClaim := by
  intro Ω Q Y _ _ _ _ _ _ _ μ _ P
  obtain ⟨A,e,hp,he⟩ := factor μ P
  refine ⟨A,e,hp,he,?_⟩
  intro f y N hf hy _ hend
  have hs := hend.mono (fun _ ht => transfer he ht)
  have ha := hs.mono (fun _ ht => extract ht)
  have hg := output_measurable A hf
  have hM := count_measurable A hf
  refine ⟨output A f,count A f,hg,hM,?_,ha,?_,?_⟩
  · rw [← hp.map_eq]
    apply (ae_map_iff hp.measurable.aemeasurable (measurable_ends A hf hg hM)).mpr
    filter_upwards [hs,ha] with t ht hx
    rw [hx.1,hx.2]
    exact ht
  · rw [← hp.map_eq,Measure.map_map hg hp.measurable]
    exact Measure.map_congr (ha.mono fun _ h => h.1)
  · intro r
    have hm : Measurable (fun t => (count A f t : ℝ≥0∞) ^ r) :=
      (measurable_of_countable (fun k : ℕ => (k:ℝ≥0∞)^r)).comp hM
    rw [work,work,← hp.map_eq,lintegral_map hm hp.measurable]
    apply congrArg (fun x : ℝ≥0∞ => x ^ (1 / r))
    apply lintegral_congr_ae
    filter_upwards [ha] with t h
    rw [h.2]

/-- The zero-error convention determines the entire probability law. -/
theorem model : ModelClaim := by
  refine ⟨fun _ _ _ _ _ _ _ _ _ _ _ h k => h.unique k,fun _ _ μ N => work_one μ N,?_⟩
  intro d B ξ f hf
  have ho := observed_iff.mp hf
  have ht : IsProbabilityMeasure (tilt f) := ho.probability
  refine ⟨ho.integrable_exp,integral_exp_pos ho.integrable_exp,ht,?_⟩
  intro ν hν
  refine ⟨?_,?_⟩
  · simp only [TV,Exact,abs_nonpos_iff,sub_eq_zero]
  · have he : Exact f (tilt f) := target_exact ho
    constructor
    · intro h
      refine Measure.ext fun s hs => (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
        (measure_ne_top _ _)).mp ?_
      exact (h s hs).trans (he s hs).symm
    · rintro rfl
      exact he

end GaussianTilts.Paper
