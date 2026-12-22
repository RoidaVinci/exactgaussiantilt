module

public import GaussianTilts.FinalCost

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section

namespace GaussianTilts.FinalSampler

/-! The allocation over two independent paths and the normalizer.
Every hypothesis is about a primitive path or a unit sampler. The
resulting policy is fixed before quantification over the scalar oracle. -/

open Allocation GaussianTilts.Path Normalizer

variable {d : ℕ} {U : Sampler d} {B ξ r D L C : ℝ} {f : Space d → ℝ}
  {Z F R : Type} [MeasurableSpace Z] [MeasurableSpace F] [MeasurableSpace R]
  {M : Operations Z F R} {E : Routines (Space d) Z F R}
  {P : Measure Z} {μ : Measure F} {ν : Measure R}

set_option synthInstance.maxSize 2048 in
theorem paired_sampler (h : Paired d B ξ r L C 7) (hr : 1 ≤ r) (hD : 0 ≤ D)
    (hB : 0 < B) (hξ : 0 ≤ ξ) (hs : (1+B)*ξ ≤ 1) (hC : 0 ≤ C)
    (hU : ExactOn U 1 ξ r D) :
    ∃ p : Sampler d, ∀ f, IsObserved B ξ f →
      (∀ᵐ t ∂seedLaw, p.Terminates f t) ∧
      seedLaw.map (p.out f) = GaussianTilts.target f ∧
      p.cost r f ≤ ENNReal.ofReal (constant r L D * (C + scale B)) := by
  obtain ⟨Z',F',R',_,_,_,_,_,_,_,P',μ',ν',_,_,_,e,E',he,hE⟩ := h
  let τ := μ'.prod (forwardLaw B)
  let σ := ν'.prod (reverseLaw B)
  have hπ : Measurable (e ∘ Prod.fst : Z' × Table B → Space d) := he.comp measurable_fst
  refine ⟨(attach E' U B).projected σ τ r (e ∘ Prod.fst) hπ,?_⟩
  intro f hf
  have hn : Assumptions U B ξ r D f := ⟨hB,hξ,hs,hf,hr,hD,hU⟩
  have := baseLaw_probability U B hf.1
  obtain ⟨M',hm,hR,hK,hG,hZ,hx,hu,hv⟩ := hE f hf
  obtain ⟨ht,he',hc⟩ := (attach_exec hn hm).projected hf.1
    (combined_reverse hR U B hf.1) (combined_log hn hG)
    hr ((combined_K M' U B hf.1).trans_le hK) (Real.exp_pos _)
    (combined_normalizer hn hZ) hπ (combined_endpoint hn he hx)
    (reverseFee_nonneg hD hC B) (replayFee_nonneg hD hC L B)
    (combined_reverse_cost hn hC hu) (combined_weighted hn hC hR hK hv)
  exact ⟨ht,he',hc.trans (ENNReal.ofReal_mono (fee_le hr hB.le hC L hD))⟩

theorem assemble (hr : 1 ≤ r) (hL : 1 ≤ L) (hD : 0 ≤ D)
    (hB : 0 < B) (hξ : 0 ≤ ξ) (hs : (1+B)*ξ ≤ 1) (hC : 0 ≤ C)
    (hU : ExactOn U 1 ξ r D) (h : Full d B ξ r L C) :
    ∃ p : Sampler d, ∀ f, IsObserved B ξ f →
      (∀ᵐ t ∂seedLaw, p.Terminates f t) ∧
      seedLaw.map (p.out f) = GaussianTilts.target f ∧
      p.cost r f ≤ ENNReal.ofReal (constant r L D * (C + scale B)) :=
  paired_sampler (h.paired hr hL hC (by norm_num : (0:ℝ) ≤ 7)) hr hD hB hξ hs hC hU

theorem exactOn (hr : 1 ≤ r) (hL : 1 ≤ L) (hD : 0 ≤ D)
    (hB : 0 < B) (hξ : 0 ≤ ξ) (hs : (1+B)*ξ ≤ 1) {u : ℝ} (hu : 0 ≤ u)
    (hU : ExactOn U 1 ξ r D) (h : Full d B ξ r L (u * scale B)) :
    ∃ p : Sampler d, ExactOn p B ξ r (constant r L D * (u+1)) := by
  obtain ⟨p,hp⟩ := assemble hr hL hD hB hξ hs (mul_nonneg hu (scale_pos B).le) hU h
  refine ⟨p,fun f hf => ?_⟩
  rw [mul_assoc, add_mul, one_mul]
  exact hp f hf

theorem uniform (hr : 1 ≤ r) (hL : 1 ≤ L) (hD : 0 ≤ D) :
    ∃ D' > 0, ∀ (d : ℕ) (B ξ C : ℝ) (U : Sampler d),
      1 < B → 0 ≤ ξ → (1+B)*ξ ≤ 1 → 0 ≤ C →
      ExactOn U 1 ξ r D → Full d B ξ r L C →
      ∃ p : Sampler d, ∀ f, IsObserved B ξ f →
        (∀ᵐ t ∂seedLaw, p.Terminates f t) ∧
        seedLaw.map (p.out f) = GaussianTilts.target f ∧
        p.cost r f ≤ ENNReal.ofReal (D' * (C + scale B)) :=
  ⟨constant r L D,constant_pos hr L hD,
    fun _ _ _ _ _ hB => assemble hr hL hD (zero_lt_one.trans hB)⟩

end GaussianTilts.FinalSampler
