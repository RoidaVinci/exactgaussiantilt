module

public import GaussianTilts.ProxHistory

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Paper.Prox

open Pilot
open scoped MeasureTheory

variable {d k : ℕ} {G b : ℝ} {V : E d → ℝ} {P : Sampler d}

theorem histories_mean (hG : 0 < G) (h : Lip G V) (hP : One P b)
    (k : ℕ) (x : E d) {F : History d k → ℝ} (hF : BM F) :
    (∫ s, F ((historiesExec hG h hP k).value x s) ∂seedLaw) = pathMean G V k F x := by
  induction k generalizing x with
  | zero =>
    change (∫ _ : ℝ, F (x,Fin.elim0) ∂seedLaw) = F (x,Fin.elim0)
    simp
  | succ n ih =>
    let U := historiesExec hG h hP n
    let R := restExec hG h hP U
    refine ((Execution.pure V (le_refl (1:ℝ)) (fresh_m G)).link_mean R le_rfl x hF).trans ?_
    refine (gaussianDraw_integral ((mean_bm R hF).comp
      (measurable_const.prodMk (shift_m G x))).meas).trans ?_
    rw [pathMean,move]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    refine (rest_mean hG h hP U x (shift G x z) hF).trans ?_
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    exact ih _ (F := F ∘ prepend x (shift G x z))
      (hF.comp (prepend_m measurable_const measurable_const measurable_id))

def initial (ρ : Measure (E d)) [IsProbabilityMeasure ρ] (z : Unit × ℝ) :=
  Program.decode ρ z.2

theorem initial_m (ρ : Measure (E d)) [IsProbabilityMeasure ρ] : Measurable (initial ρ) :=
  (Program.decode_law ρ).measurable.comp measurable_snd

def simulate (P : Sampler d) (G : ℝ) (k : ℕ) (ρ : Measure (E d))
    [IsProbabilityMeasure ρ] : Randomized d Unit (History d k) :=
  link (Program.pure _ (initial ρ) (initial_m ρ))
    (adapt (histories P G k) Prod.snd measurable_snd)

def simulateExec (hG : 0 < G) (h : Lip G V) (hP : One P b)
    (k : ℕ) (ρ : Measure (E d)) [IsProbabilityMeasure ρ] :
    Execution (simulate P G k ρ) V 1 (k*b) :=
  ((Execution.pure V le_rfl (initial_m ρ)).link
    ((historiesExec hG h hP k).pre measurable_snd) le_rfl).relax (zero_add _).le

theorem simulate_law (hG : 0 < G) (h : Lip G V) (hP : One P b)
    (k : ℕ) (ρ : Measure (E d)) [IsProbabilityMeasure ρ] :
    pathLaw G V k ρ (seedLaw.map ((simulateExec hG h hP k ρ).value ())) := by
  intro F hf
  have hF := test_iff.mp hf
  let U := historiesExec hG h hP k
  have hd := Program.decode_law ρ
  rw [integral_map (Execution.value_m _ _).aemeasurable hF.meas.aestronglyMeasurable]
  refine ((Execution.pure V (le_refl (1:ℝ)) (initial_m ρ)).link_mean
    (U.pre measurable_snd) le_rfl () hF).trans ?_
  change (∫ s, ∫ t, F (U.value (Program.decode ρ s) t) ∂seedLaw ∂seedLaw) = _
  rw [← integral_map hd.measurable.aemeasurable (mean_bm U hF).meas.aestronglyMeasurable,
    hd.map_eq]
  exact integral_congr_ae (Eventually.of_forall fun x => histories_mean hG h hP k x hF)

def algorithm (P : Sampler d) (G : ℝ) (k : ℕ) (ρ : Measure (E d))
    [IsProbabilityMeasure ρ] : Algorithm (E d) (History d k) :=
  readProgram ((simulate P G k ρ).pre (fun s => ((),s))
    (measurable_const.prodMk measurable_id))

theorem simulation : Balanced.Wrapper.Explicit → Simulation := by
  intro ha
  obtain ⟨b,hb,hlt,hb'⟩ := unit_sampler ha
  refine ⟨b,hb,hlt,fun d hd G hG k _ ρ hρ => ?_⟩
  obtain ⟨P,hP⟩ := hb' d hd
  refine ⟨algorithm P G k ρ,fun V h => ?_⟩
  let U := simulateExec hG h hP k ρ
  refine ⟨U.value (),U.charge (),U.value_m (),U.charge_m (),?_,
    simulate_law hG h hP k ρ,U.bound ()⟩
  exact (U.ae_runs ()).mono fun t ht =>
    readProgram_ends (Program.Runs.pre (w := t) (measurable_const.prodMk measurable_id) ht)

end GaussianTilts.Paper.Prox
