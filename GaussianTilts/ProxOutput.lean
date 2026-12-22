module

public import GaussianTilts.Additional
public import GaussianTilts.ProxEndpoint
public import GaussianTilts.ProxSimulation

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Paper.Prox

open Pilot
open scoped MeasureTheory

variable {d k : ℕ} {G : ℝ} {ρ : Measure (E d)}

/-- Projecting the stored history to its final state preserves the
entire query transcript. -/
def report (A : Algorithm (E d) (History d k)) : Algorithm (E d) (E d) where
  Ω := A.Ω
  μ := A.μ
  action n t := Sum.map id (endpoint k) (A.action n t)
  valid n := (measurable_id.sumMap (endpoint_m k)).comp (A.valid n)

theorem report_end (A : Algorithm (E d) (History d k)) {V : E d → ℝ} {t : A.Ω}
    {p : History d k} {n : ℕ} (h : A.EndsAt V t p n) :
    (report A).EndsAt V t (endpoint k p) n := by
  obtain ⟨x,hx,hp⟩ := h
  exact ⟨x, fun i => congrArg (Sum.map id (endpoint k)) (hx i),
    congrArg (Sum.map id (endpoint k)) hp⟩

theorem implement (hs : Simulation) (hd : 0 < d) (hG : 0 < G) (hk : 0 < k)
    (hρ : IsProbabilityMeasure ρ) :
    ∃ A : Algorithm (E d) (E d), ∀ V, Lip G V →
      ∀ K, IsMarkovKernel K → Transition G V K →
      ∀ (D : ℝ) (good : Measure (E d) → Prop),
        (k:ℝ)*164 ≤ D → good (iterateLaw K k ρ) → A.Solves V 1 (ENNReal.ofReal D) good := by
  obtain ⟨b,_,hlt,hb⟩ := hs
  obtain ⟨A,hA⟩ := hb d hd G hG k hk ρ hρ
  refine ⟨report A,fun V h K hM hK D good hD hg => ?_⟩
  obtain ⟨y,N,hy,hN,he,hl,hc⟩ := hA V h
  have hν : IsProbabilityMeasure (A.μ.map y) :=
    (Measure.isProbabilityMeasure_map_iff hy.aemeasurable).mpr inferInstance
  have ho := (kernel d G hG V h).2 K hM hK k ρ _ hρ hν hl
  refine ⟨endpoint k ∘ y,N,(endpoint_m k).comp hy,hN,he.mono (fun _ e => report_end A e),
    ?_,hc.trans (ENNReal.ofReal_mono ((mul_le_mul_of_nonneg_left hlt.le
      (Nat.cast_nonneg k)).trans hD))⟩
  change good (A.μ.map (endpoint k ∘ y))
  rw [← Measure.map_map (endpoint_m k) hy,ho]
  exact hg

end GaussianTilts.Paper.Prox
