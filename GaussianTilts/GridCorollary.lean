module

public import GaussianTilts.GridProgram

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section

namespace GaussianTilts.Grid

/-! Corollary 15 in the scalar oracle model, including the random
coordinate shifts and a single Gaussian seed. The input to every paid
query is an integer tuple identifying one grid point. -/

open Allocation Pilot
variable {d : ℕ} {Y : Type*} [MeasurableSpace Y]
  {f : Space d → ℝ} {a η ε B L c D r : ℝ}
  {P : Sampler d} {ρ : Space d → Y} {reply : (Fin d → ℤ) → ℝ}

def Correct (p : Program (Fin d → ℤ) ℝ Y) (reply : (Fin d → ℤ) → ℝ)
    (θ : Measure Y) (ε r D : ℝ) : Prop :=
  ∃ (g : ℝ → Y) (w : ℝ → ℕ), Measurable g ∧ Measurable w ∧
    (∀ᵐ t ∂seedLaw, p.Runs reply t (g t) (w t)) ∧
    TVLe (seedLaw.map g) θ ε ∧ queryCost seedLaw w r ≤ ENNReal.ofReal D

def Rounded (d : ℕ) (a η L ε r D : ℝ) (ρ : Space d → Y) : Prop :=
  ∃ p : Program (Fin d → ℤ) ℝ Y, ∀ f : Space d → ℝ, IsInput L f →
    ∀ reply : (Fin d → ℤ) → ℝ, (∀ k, |reply k - f (gridPoint a k)| ≤ η) →
      Correct p reply ((target f).map ρ) ε r D

theorem Rounded.mono {ε' : ℝ} (h : Rounded d a η L ε r D ρ) (he : ε ≤ ε') :
    Rounded d a η L ε' r D ρ := by
  obtain ⟨p,hp⟩ := h
  refine ⟨p,fun f hf reply hr => ?_⟩
  obtain ⟨g,w,hg,hw,h₁,h₂,h₃⟩ := hp f hf reply hr
  exact ⟨g,w,hg,hw,h₁,h₂.mono he,h₃⟩

def program (P : Sampler d) (a : ℝ) (ρ : Space d → Y) (hρ : Measurable ρ) :
    Program (Fin d → ℤ) ℝ Y :=
  (algorithm P a ρ hρ).pre (Program.decode (law d)) (Program.decode_measurable _)

theorem program_correct (hr : 0 < r) (hρ : Measurable ρ)
    (h : ∀ u, (∀ᵐ z ∂seedLaw, P.Terminates (oracle a reply u) z) ∧
      P.cost r (oracle a reply u) ≤ ENNReal.ofReal D ∧
      TVLe (seedLaw.map (ρ ∘ P.out (oracle a reply u))) ((target f).map ρ) ε) :
    Correct (program P a ρ hρ) reply ((target f).map ρ) ε r D := by
  have hd := Program.decode_law (law d)
  have hg := value_measurable P a reply hρ
  have hw := work_measurable P a reply
  refine ⟨_,_,hg.comp hd.measurable,hw.comp hd.measurable,?_,?_,?_⟩
  · have h₁ := hd.quasiMeasurePreserving.ae (executes hρ fun u => (h u).1)
    exact h₁.mono fun t ht => Program.Runs.pre (w := t) hd.measurable ht
  · rw [← Measure.map_map hg hd.measurable,hd.map_eq]
    exact output_bound hρ fun u => (h u).2.2
  · rw [queryCost_comp hd hw]
    exact query_bound hr fun u => (h u).2.1

theorem rounded (hR : RobustBound r c D) (hr : 1 ≤ r)
    (ha : 0 < a) (hη : 0 ≤ η) (hL : 0 ≤ L) (hB : L^2 ≤ B)
    (ht : gridBudget d L a η ≤ tolerance d B c) (hρ : Measurable ρ) :
    Rounded d a η L (Real.exp (2 * gridBudget d L a η) - 1) r (D * scale B) ρ := by
  obtain ⟨P,hP⟩ := hR d B _ ((sq_nonneg _).trans hB) (by unfold gridBudget; positivity) ht
  refine ⟨program P a ρ hρ,fun f hf reply he => program_correct (by linarith) hρ ?_⟩
  intro u
  have hu (i : Fin d) : (u i).val ∈ Icc (0:ℝ) 1 := (u i).property
  have hm : Measurable (oracle a reply u) := grid_reply_measurable _ _ _
  have ho : IsObserved B (gridBudget d L a η) (oracle a reply u) :=
    ⟨hm,f,hf.mono ((le_abs_self _).trans (Real.abs_le_sqrt hB)),grid_error ha hL hu hf he⟩
  obtain ⟨ht',hl,hc⟩ := hP _ ho
  refine ⟨ht',hc,?_⟩
  rw [← Measure.map_map hρ (P.out_measurable hm),hl]
  exact grid_tv ha hL hη hu hf he hρ

theorem corollary10 (h : RobustTheorem) (hr : 1 ≤ r) :
    ∃ c D : ℝ, 0 < c ∧ 0 < D ∧ ∀ {d : ℕ} {a η L B : ℝ}
      {Y : Type*} [MeasurableSpace Y] {ρ : Space d → Y},
      0 < a → 0 ≤ η → 0 ≤ L → L^2 ≤ B →
      gridBudget d L a η ≤ tolerance d B c → Measurable ρ →
      Rounded d a η L (Real.exp (2 * gridBudget d L a η) - 1) r (D * scale B) ρ := by
  obtain ⟨c,D,hc,hD,hR⟩ := h r hr
  exact ⟨c,D,hc,hD,fun ha hη hL hB ht hρ => rounded hR hr ha hη hL hB ht hρ⟩

end GaussianTilts.Grid
