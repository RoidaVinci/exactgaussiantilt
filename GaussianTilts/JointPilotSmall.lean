module

public import GaussianTilts.MissWordCap
public import GaussianTilts.PaperResultsProof
public import GaussianTilts.PaperSeedObservation
public import GaussianTilts.PilotRepeat

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Set Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Joint

open Paper Pilot
namespace Amplify

/-! A constant-confidence pilot with a deterministic cap. The scalar query
routine operates on a fresh seed and does not receive the potential as data. -/
variable {d : ℕ} {L C D : ℝ} {f : Space d → ℝ}

def Run (p : Randomized d Unit ℝ) (f : Space d → ℝ) (C α : ℝ) :=
  ∃ (y : ℝ → ℝ) (N : ℝ → ℕ), Measurable y ∧ Measurable N ∧
    (∀ᵐ t ∂seedLaw, p.Runs f ((),t) (y t) (N t)) ∧
    (∀ t, (N t:ℝ) ≤ C) ∧ seedLaw.real {t | 1 < |y t - logZ f|} ≤ α

def program (A : Algorithm (E d) ℝ) : Randomized d Unit ℝ :=
  (Seed.routine A).toProgram.pre (fun p => Program.decode A.μ p.2)
    ((Program.decode_law A.μ).measurable.comp measurable_snd)

theorem program_run {A : Algorithm (E d) ℝ} {t y : ℝ} {n : ℕ}
    (h : A.EndsAt f (Program.decode A.μ t) y n) :
    (program A).Runs f ((),t) y n :=
  Routine.toProgram_runs (A := Seed.routine A) h

theorem truncate {A : Algorithm (E d) ℝ} (hC : 0 < C)
    (ha : A.Solves f 1 (ENNReal.ofReal C) (estimate 1 (1/8) f)) :
    Run (program (A.cut (Miss.Word.maxCalls C (1/2) 1) 0)) f (8*C+1) (1/4) := by
  obtain ⟨y,N,hy,hN,ht,he,hc⟩ := ha
  let n := Miss.Word.maxCalls C (1/2) 1
  let z t := if N t ≤ n then y t else 0
  have hz : Measurable z := Measurable.ite (measurableSet_le hN measurable_const) hy measurable_const
  have hp := Program.decode_law A.μ
  refine ⟨z ∘ Program.decode A.μ, (fun t => min (N (Program.decode A.μ t)) n),
    hz.comp hp.measurable,(hN.comp hp.measurable).min measurable_const,?_,?_,?_⟩
  · filter_upwards [hp.quasiMeasurePreserving.ae ht] with t hh
    exact program_run (hh.cut n 0)
  · intro t
    refine le_trans (Nat.cast_le.mpr (min_le_right _ _)) ?_
    have hw : Miss.Word.maxCalls C (1/2) 1 = ⌈8*C⌉₊ := by
      unfold Miss.Word.maxCalls
      norm_num
      ring_nf
    unfold n
    rw [hw]
    exact (Nat.ceil_lt_add_one (by positivity)).le
  · have hs : MeasurableSet {x : ℝ | |x-logZ f| ≤ 1} :=
      measurableSet_le (measurable_id.sub_const _).abs measurable_const
    have hb : A.μ.real {t | n < N t} ≤ (1/2:ℝ)/4 :=
      Miss.Word.markov_work zero_lt_one hC (by norm_num) hN hc
    have hm := A.cut_law n 0 y N hy hN _ hs
    change 1 - 1/8 ≤ (A.μ.map y).real {x : ℝ | |x-logZ f| ≤ 1} at he
    have he' : 1 - 1/4 ≤ (A.μ.map z).real {x : ℝ | |x-logZ f| ≤ 1} := by
      unfold z
      linarith [(abs_le.mp hm).1]
    let s := {t | |z t-logZ f| ≤ 1}
    have hs' : MeasurableSet s := hs.preimage hz
    have hh : 1 - 1/4 ≤ A.μ.real s := by
      rw [measureReal_def,Measure.map_apply hz hs] at he'
      exact he'
    have hset : {t | 1 < |(z ∘ Program.decode A.μ) t-logZ f|} =
        Program.decode A.μ ⁻¹' sᶜ := by
      ext t
      simp [s]
    rw [hset,hp.measureReal_preimage hs'.compl.nullMeasurableSet,measureReal_compl hs',
      probReal_univ]
    linarith

theorem initial : ∃ D > (0:ℝ), ∀ (L : ℝ), 1 ≤ L → ∀ d : ℕ,
    ∃ p : Randomized d Unit ℝ, ∀ f : Space d → ℝ,
      IsInput L f → Run p f (D*scale (L^2)) (1/4) := by
  obtain ⟨c,C,hc,hC,hA⟩ := Paper.proposition8 1 le_rfl
  let F := C * Real.log 2 * Real.log 8
  have hF : 0 < F := mul_pos (mul_pos hC (Real.log_pos (by norm_num))) (Real.log_pos (by norm_num))
  refine ⟨8*F+1,by positivity,?_⟩
  intro L hL d
  obtain ⟨A,h⟩ := hA d (L^2) 0 1 (1/8) (sq_nonneg _) le_rfl (by positivity)
    zero_lt_one le_rfl (by norm_num) (by norm_num)
  refine ⟨program (A.cut (Miss.Word.maxCalls (F * scale (L^2)) (1/2) 1) 0),?_⟩
  intro f hf
  have hl : 0 ≤ L := by linarith
  have hobs : Observed (L^2) 0 f := by
    rw [observed_iff]
    exact hf.observed le_rfl le_rfl
  have hp := (h f hobs).2
  have he : C * ((1+√(L^2)) * Real.exp (L^2/8) * (1:ℝ)⁻¹^2 *
      Real.log (2/1) * Real.log (1/(1/8))) = F * scale (L^2) := by
    unfold F scale
    norm_num
    ring
  rw [he] at hp
  obtain ⟨y,N,hy,hN,ht,hn,hu⟩ := truncate (mul_pos hF (scale_pos _)) hp
  have hs : 1 ≤ scale (L^2) := one_le_mul_of_one_le_of_one_le
    (by simp) (Real.one_le_exp (by positivity))
  exact ⟨y,N,hy,hN,ht,fun t => (hn t).trans (by linarith),hu⟩

end Amplify
end GaussianTilts.Joint
