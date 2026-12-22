module

public import GaussianTilts.PathMoment
public import GaussianTilts.Complete

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section

namespace GaussianTilts.PathMoment

/-! Specialization of the supplementary path estimates after proving
Theorem 5. The deterministic grid, pilot sampler and residual samplers
are obtained before the input potential is selected. -/

variable {d N nMin : ℕ} {B ξ r c D A cu ε C : ℝ}

/-- On a fixed grid the tolerance hypothesis gives the compiled unit
sampler and every smaller-rank sampler needed in the supplementary proof. -/
theorem ready (G : Schedule.Good A r cu nMin ε N c C)
    (hcu : 0 < cu) (hR : RobustBound r cu D)
    (hB : 1 < B) (hξ : 0 ≤ ξ) (htol : ξ ≤ tolerance d B c) :
    (∃ U : Sampler d, ExactOn U 1 ξ r D) ∧ Recursion.Below d N B ξ r c D := by
  have hs := G.small (by linarith) hξ htol
  refine ⟨hR _ _ _ zero_le_one hξ hs.unit,?_⟩
  intro b hb _ ht
  have hc : c ≤ cu := G.c_unit_le.trans (div_le_self hcu.le (by norm_num))
  exact hR _ _ _ hb hξ (ht.trans (div_le_div_of_nonneg_right hc (by positivity)))

/-- A direct specialization of at_rank to the sampler from Theorem 5.
All constants are uniform in the dimension, budget and potential. -/
theorem all_ranks (hr : 1 ≤ r) :
    ∃ (N nMin : ℕ) (A c D : ℝ) (hL : 0 ≤ Schedule.loss A),
      24 ≤ nMin ∧ nMin ≤ N ∧ 0 < c ∧ 0 < D ∧
      ∀ {d : ℕ} {B ξ : ℝ}, 0 < d → 1 < B → 0 ≤ ξ → ξ ≤ tolerance d B c →
      ∃ U : Sampler d, ExactOn U 1 ξ r D ∧
        ∀ {f : Space d → ℝ} (hf : IsObserved B ξ f),
          ∃ (p : Plan d N nMin B ξ c A 0 B (Schedule.loss A))
            (J : Supply d N nMin B ξ c f) (K : Supply d N nMin B ξ c (-f)),
            Checked (p.run J) (p.run K) U B hf.1 hL := by
  obtain ⟨cu,D,hcu,hD,hR⟩ := theorem2 r hr
  obtain ⟨A,nMin,H⟩ := Recursion.bounds ShortStep.short hr hD.le
  obtain ⟨N,c,C,G⟩ := Schedule.schedule H.one hr H.minimum hcu
    (Recursion.fraction_pos hr A)
  refine ⟨N,nMin,A,c,D,zero_le_one.trans G.loss_one,H.minimum,G.N_large,G.c_pos,hD,?_⟩
  intro d B ξ hd hB hξ htol
  obtain ⟨⟨U,hU⟩,ih⟩ := ready G hcu hR hB hξ htol
  exact ⟨U,hU,fun hf => at_rank G hd hB hξ htol hf hr hD.le hD.le hU ih⟩

/-- The same grid works simultaneously for all observed potentials.
For both signs the leaf families exist, and the path bounds hold for every
choice of leaf models satisfying the individual increment estimates. -/
theorem uniform (hr : 1 ≤ r) :
    ∃ (N nMin : ℕ) (A c D : ℝ) (hL : 0 ≤ Schedule.loss A),
      24 ≤ nMin ∧ nMin ≤ N ∧ 0 < c ∧ 0 < D ∧
      ∀ {d : ℕ} {B ξ : ℝ}, 0 < d → 1 < B → 0 ≤ ξ → ξ ≤ tolerance d B c →
      ∃ (U : Sampler d) (p : Plan d N nMin B ξ c A 0 B (Schedule.loss A)),
        ExactOn U 1 ξ r D ∧ ∀ {f : Space d → ℝ} (hf : IsObserved B ξ f),
          Nonempty (Supply d N nMin B ξ c f) ∧ Nonempty (Supply d N nMin B ξ c (-f)) ∧
          ∀ (J : Supply d N nMin B ξ c f) (K : Supply d N nMin B ξ c (-f)),
            Checked (p.run J) (p.run K) U B hf.1 hL := by
  obtain ⟨cu,D,hcu,hD,hR⟩ := theorem2 r hr
  obtain ⟨A,nMin,H⟩ := Recursion.bounds ShortStep.short hr hD.le
  obtain ⟨N,c,C,G⟩ := Schedule.schedule H.one hr H.minimum hcu
    (Recursion.fraction_pos hr A)
  refine ⟨N,nMin,A,c,D,zero_le_one.trans G.loss_one,H.minimum,G.N_large,G.c_pos,hD,?_⟩
  intro d B ξ hd hB hξ htol
  obtain ⟨⟨U,hU⟩,ih⟩ := ready G hcu hR hB hξ htol
  obtain ⟨p⟩ := plan G hB hξ htol
  refine ⟨U,p,hU,?_⟩
  intro f hf
  have hs := G.small (by linarith) hξ htol
  have ha := zero_lt_one.trans_le H.one
  exact ⟨supplied hd hB G.N_one hf hs.le_one hr hD.le hD.le hU ih,
    supplied hd hB G.N_one (Path.neg_observed hf) hs.le_one hr hD.le hD.le hU ih,
    fun J K => check (p.full J hf.1 ha) (p.full K hf.1.neg ha) U
      (zero_lt_one.trans hB) hf _⟩

end GaussianTilts.PathMoment
