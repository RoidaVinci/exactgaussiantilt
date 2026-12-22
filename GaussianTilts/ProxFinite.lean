module

public import GaussianTilts.ProxSimulation
public import GaussianTilts.Additional
public import GaussianTilts.PaperResultsProof

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Paper.Prox

open Pilot
open scoped MeasureTheory

theorem unit_moment (r : ℝ) (hr : 1 ≤ r) :
    ∃ b : ℝ, 0 < b ∧ ∀ d : ℕ, ∃ A : Algorithm (E d) (E d),
      ∀ f, Lip 1 f → A.Solves f r (ENNReal.ofReal b) (Exact f) := by
  obtain ⟨c,b,hc,hb,h⟩ := Paper.corollary6 r hr
  refine ⟨b,hb,fun d => ?_⟩
  obtain ⟨A,hA⟩ := h d 1 0 zero_le_one le_rfl le_rfl (by positivity)
  refine ⟨A,fun f hf => ?_⟩
  exact (hA f (observed_iff.mpr (((lip_iff zero_le_one).mp hf).observed
    (by norm_num) le_rfl))).2

theorem finite_second : FiniteSecond := by
  obtain ⟨c,hc,h⟩ := unit_moment 2 (by norm_num)
  exact ⟨c,hc,fun d _ => h d⟩

theorem finite_path : FiniteSimulation := by
  obtain ⟨b,hb,h⟩ := unit_moment 1 le_rfl
  refine ⟨b,hb,fun d _ G hG k _ ρ hρ => ?_⟩
  obtain ⟨A,hA⟩ := h d
  have hP : One A.policy b := by
    refine ⟨hb.le,fun f hf => ?_⟩
    obtain ⟨ht,he,hc⟩ := (hA f ((lip_iff zero_le_one).mpr hf)).simulate zero_lt_one
    have : IsProbabilityMeasure (seedLaw.map (A.policy.out f)) :=
      (Measure.isProbabilityMeasure_map_iff (A.policy.out_measurable hf.measurable).aemeasurable).mpr
        inferInstance
    exact ⟨ht,exact_eq hf he,hc⟩
  refine ⟨algorithm A.policy G k ρ,fun V hv => ?_⟩
  let U := simulateExec hG hv hP k ρ
  refine ⟨U.value (),U.charge (),U.value_m (),U.charge_m (),?_,
    simulate_law hG hv hP k ρ,U.bound ()⟩
  exact (U.ae_runs ()).mono fun t ht =>
    readProgram_ends (Program.Runs.pre (w := t) (measurable_const.prodMk measurable_id) ht)

end GaussianTilts.Paper.Prox
