module

public import GaussianTilts.Statements
public import GaussianTilts.LocalPaper
public import GaussianTilts.PaperRoutineProof

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal GaussianTilts.Program
noncomputable section
set_option synthInstance.maxSize 4096
namespace GaussianTilts.Paper
namespace LocalVerification

variable {d : ℕ} {Q β T : Type} [MeasurableSpace Q] [MeasurableSpace β] [MeasurableSpace T]
  {μ : Measure T} {ν : Measure β} {δ ξ r D : ℝ} {l : E d × β → ℝ}

/-! A countable infimum produces a jointly measurable Lipschitz
comparison function even if the given comparison has no regularity
in its latent argument. The resulting error is at most twice ξ. -/

theorem measurable_ideal (hδ : 0 < δ) (hl : Measurable l)
    (h₀ : ∃ l₀ : E d × β → ℝ, (∀ v, Lip δ (fun u => l₀ (u,v))) ∧
      ∀ z, |l z - l₀ z| ≤ ξ) :
    ∃ a : E d → β → ℝ, Measurable (Function.uncurry a) ∧
      (∀ v, IsInput δ (fun u => a u v)) ∧ ∀ u v, |l (u,v) - a u v| ≤ 2 * ξ := by
  obtain ⟨l₀,hL,he⟩ := h₀
  let z := TopologicalSpace.denseSeq (E d)
  let b (u : E d) (v : β) (i : ℕ) := l (z i,v) + δ * dist u (z i)
  let a (u : E d) (v : β) := ⨅ i, b u v i
  have low (u : E d) (v : β) (i : ℕ) : l₀ (u,v) - ξ ≤ b u v i := by
    have ht := (abs_le.mp (hL v u (z i))).2
    rw [← dist_eq_norm] at ht
    unfold b
    linarith only [ht,(abs_le.mp (he (z i,v))).1]
  have below (u : E d) (v : β) : BddBelow (Set.range (b u v)) := by
    refine ⟨l₀ (u,v) - ξ,?_⟩
    rintro _ ⟨i,rfl⟩
    exact low u v i
  have upper (u : E d) (v : β) (i : ℕ) : a u v ≤ b u v i := ciInf_le (below u v) i
  have triangle (u w : E d) (v : β) : a u v - δ * dist u w ≤ a w v := by
    refine le_ciInf fun i => ?_
    have hd := mul_le_mul_of_nonneg_left (dist_triangle u w (z i)) hδ.le
    have hb := upper u v i
    unfold b at hb ⊢
    linarith only [hb,hd]
  refine ⟨a, ?_, ?_, ?_⟩
  · exact Measurable.iInf (f := fun i (p : E d × β) => b p.1 p.2 i) fun i =>
      (hl.comp (measurable_const.prodMk measurable_snd)).add
        (measurable_const.mul (measurable_fst.dist measurable_const))
  · intro v
    refine LipschitzWith.of_dist_le_mul fun u w => ?_
    rw [Real.dist_eq,Real.coe_toNNReal _ hδ.le]
    have ht := triangle w u v
    rw [dist_comm] at ht
    exact abs_le.mpr ⟨by linarith only [ht], by linarith only [triangle u w v]⟩
  · intro u v
    have h1 : l₀ (u,v) - ξ ≤ a u v := le_ciInf (low u v)
    have h2 : a u v ≤ l₀ (u,v) + ξ := by
      refine le_of_forall_pos_le_add fun ε hε => ?_
      obtain ⟨i,hi⟩ := (TopologicalSpace.denseRange_denseSeq (E d)).exists_dist_lt u
        (show 0 < ε / (2*δ) by positivity)
      have hd : dist u (z i) * (2*δ) < ε := (lt_div_iff₀ (by positivity)).mp hi
      have ht := (abs_le.mp (hL v u (z i))).1
      rw [← dist_eq_norm] at ht
      refine (upper u v i).trans ?_
      unfold b
      linarith only [ht,hd,(abs_le.mp (he (z i,v))).2]
    exact abs_le.mpr ⟨by linarith only [h2,(abs_le.mp (he (u,v))).1],
      by linarith only [h1,(abs_le.mp (he (u,v))).2]⟩

theorem tolerable (hξ : ξ ≤ Local.cStar / 2 * δ / (1 + (d:ℝ))^2) :
    2 * ξ ≤ Local.tol d δ := by
  rw [Local.tolerance_eq]
  exact (mul_le_mul_of_nonneg_left hξ zero_le_two).trans_eq (by ring)

end LocalVerification
end GaussianTilts.Paper
