module

public import GaussianTilts.FreshKernel
public import GaussianTilts.GridProgram

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter
open scoped ENNReal
noncomputable section
namespace GaussianTilts.Paper.Fresh

open Allocation
variable {d : ℕ} {K : Kernel (E d) ℝ} [IsMarkovKernel K]
  {f : E d → ℝ} {ξ B r D a δ : ℝ}

theorem eval_measurable (d : ℕ) : Measurable (fun p : Table d × Cell d => p.1 p.2) :=
  measurable_from_prod_countable_left fun i => measurable_pi_apply i

def rounded (a : ℝ) (p : Table d × ℝ) := p.1 ∘ gridIndex a 0

theorem rounded_measurable (a : ℝ) :
    Measurable (Function.uncurry (rounded (d := d) a)) :=
  (eval_measurable d).comp (measurable_fst.fst.prodMk
    ((gridIndex_measurable a 0).comp measurable_snd))

def proposal (P : Sampler d) (a : ℝ) : Proposal d where
  site := gridPoint a
  index := gridIndex a 0
  index_m := gridIndex_measurable _ _
  tree := readProgram P.asProgram
  X p := P.out (rounded a p) p.2
  N p := P.count (rounded a p) p.2
  X_m := Pilot.Parameters.out P (rounded_measurable a) measurable_snd
  N_m := Pilot.Parameters.count P (rounded_measurable a) measurable_snd

/-- Conditional on a valid table, the proposal exactly tilts by the
table itself. Its deterministic proxy is within one unit of f. -/
def Fit (P : Proposal d) (K : Kernel (E d) ℝ) [IsMarkovKernel K] (f : E d → ℝ) : Prop :=
  ∀ᵐ v ∂tables P.site K,
    (∀ x, |v (P.index x) - f x| ≤ 1) ∧
    Integrable (fun x => Real.exp (v (P.index x))) (gaussian d) ∧
    P.tree.μ.map (fun u => P.X (v,u)) = target (v ∘ P.index)

theorem proposal_cost {U V : Type} [MeasurableSpace U] [MeasurableSpace V]
    {μ : Measure U} [IsProbabilityMeasure μ] {ν : Measure V} [SFinite ν]
    {n : U × V → ℕ} {b : ℝ≥0∞} (hn : Measurable n) (hr : 0 < r)
    (he : ∀ᵐ u ∂μ, queryCost ν (fun v => n (u,v)) r ≤ b) :
    queryCost (μ.prod ν) n r ≤ b := by
  have hm : Measurable (fun x => (n x:ℝ≥0∞)^r) :=
    (measurable_of_countable (fun i : ℕ => (i:ℝ≥0∞)^r)).comp hn
  rw [← ENNReal.rpow_le_rpow_iff hr, queryCost_pow _ _ hr, queryMoment,
    lintegral_prod _ hm.aemeasurable]
  refine le_trans (lintegral_mono_ae (g := fun _ => b^r) ?_) (by simp)
  filter_upwards [he] with u hu
  have hs := ENNReal.rpow_le_rpow hu hr.le
  rw [queryCost_pow _ _ hr] at hs
  exact hs

theorem proposal_correct {P : Sampler d} (hP : ExactOn P B δ r D) (hr : 0 < r)
    (ha : 0 < a) (ha' : gridBudget d (√B) a ξ ≤ δ) (hδ : δ ≤ 1)
    (hf : Lip (√B) f) (h : Support K f ξ) :
    (proposal P a).Executes K ∧ Fit (proposal P a) K f ∧
    queryCost ((tables (gridPoint a) K).prod seedLaw) (proposal P a).N r ≤
      ENNReal.ofReal (D * scale B) := by
  have hinput := (lip_iff (Real.sqrt_nonneg B)).mp hf
  have hg : ∀ᵐ v ∂tables (gridPoint a) K, IsObserved B δ (v ∘ gridIndex a 0) ∧
      ∀ x, |v (gridIndex a 0 x) - f x| ≤ δ := by
    filter_upwards [h.table_ae (gridPoint a)] with v hv
    have he (x : E d) : |v (gridIndex a 0 x) - f x| ≤ δ :=
      (grid_error ha (Real.sqrt_nonneg B) (u := 0) (fun _ => ⟨le_rfl,zero_le_one⟩)
        hinput hv x).trans ha'
    exact ⟨⟨grid_reply_measurable _ _ _, f, hinput, he⟩, he⟩
  refine ⟨?_,?_,?_⟩
  · have ht : ∀ᵐ t ∂(tables (gridPoint a) K).prod seedLaw, P.Terminates (rounded a t) t.2 :=
      (Measure.ae_prod_iff_ae_ae
        (Pilot.Parameters.terminates P (rounded_measurable a) measurable_snd)).mpr
          (hg.mono fun _ hv => (hP _ hv.1).1)
    exact ht.mono fun _ ht => readProgram_ends (Policy.runs_asProgram ht)
  · exact hg.mono fun _ hv => ⟨fun x => (hv.2 x).trans hδ, hv.1.integrable_exp,
      (hP _ hv.1).2.1⟩
  · refine proposal_cost (proposal P a).N_m hr ?_
    filter_upwards [hg] with v hv
    have hm := P.count_measurable hv.1.1
    exact (queryCost_eq seedLaw hm hr).trans_le (hP _ hv.1).2.2

namespace Proposal

theorem output_m (P : Proposal d) : Measurable P.output :=
  P.X_m.comp measurable_fst

theorem paid_m (P : Proposal d) : Measurable P.paid :=
  (P.N_m.comp measurable_fst).add_const _

theorem accept_m (P : Proposal d) {Y : E d → unitInterval → ℝ}
    (hY : Measurable (Function.uncurry Y)) : MeasurableSet (P.accept Y) :=
  measurableSet_le measurable_snd.snd.subtypeVal
    (((hY.comp (P.output_m.prodMk measurable_snd.fst)).sub
      ((eval_measurable d).comp
        (measurable_fst.fst.prodMk (P.index_m.comp P.output_m)))).sub_const 2).exp

theorem paid_bound (P : Proposal d) (hr : 1 ≤ r)
    (hc : queryCost ((tables P.site K).prod P.tree.μ) P.N r ≤ ENNReal.ofReal D) (hD : 0 ≤ D) :
    queryCost (P.law K) P.paid r ≤ ENNReal.ofReal (D+2) := by
  have hfst : MeasurePreserving Prod.fst (P.law K) ((tables P.site K).prod P.tree.μ) :=
    measurePreserving_fst
  refine (queryCost_add (P.law K) (P.N_m.comp measurable_fst)
    (measurable_const (a := 2)) hr).trans ?_
  rw [queryCost_comp hfst P.N_m, queryCost_const _ _ (zero_lt_one.trans_le hr),
    ENNReal.ofReal_add hD (by norm_num)]
  exact add_le_add hc (by simp)

end Proposal
end GaussianTilts.Paper.Fresh
