module

public import GaussianTilts.PathLocal

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts

open Allocation
namespace Path
variable {d : ℕ} {B ξ r s t a L C : ℝ}

/- The last step has no latent call. It consumes one local record at
δ=1, even if the actual remaining time is strictly less than one. -/
set_option synthInstance.maxSize 3000 in
theorem terminal_available
    (hc : Local.Compiler (Space d) (Space d) d Unit Unit)
    (hB : 1 ≤ B) (hr : 1 ≤ r) (htol : ξ ≤ Local.tol d 1)
    (hs : 0 ≤ s) (hst : s < B) (hh : B-s ≤ 1)
    (h₁ : Local.logCost ≤ C) (h₂ : Local.reverseCap ≤ C) (h₃ : terminalCost r ≤ C) :
    Available d B ξ r s B C C := by
  let h := B-s
  have hend : s+h = B := by unfold h; ring
  have H : Segment B s h 1 :=
    ⟨hB,hs,sub_pos.mpr hst,hend.le,le_rfl,by simpa [h] using hh⟩
  let μ : Measure Unit := Measure.dirac ()
  have hp : IsProbabilityMeasure μ := by unfold μ; infer_instance
  obtain ⟨D,hD⟩ := hc 1 (terminalProgram d B h) (noProgram (Space d) (Space d) d)
  suffices Available d B ξ r s (s+h) C C by rwa [hend] at this
  let : StandardBorelSpace (Local.ForwardTape d Unit) := Local.forward_standard
  let : StandardBorelSpace (Local.ReverseTape d Unit) := Local.reverse_standard
  refine H.available (Local.forwardLaw d μ) (Local.reverseLaw d μ) (adapt D) ?_
  intro f hf
  obtain ⟨E⟩ := hD (terminalRequest H hf htol hr)
  refine ⟨model E.execution,⟨execution E.execution⟩,
    model_law _ E.mass_eq (fun x => (E.estimate x).law),?_,?_,
    (terminal_cost E.execution E.estimate hr).mono h₃⟩
  · exact (Local.mass_le d).trans (h₂.trans (by linarith [Real.add_one_le_exp C]))
  · intro x z
    have he := (E.estimate x).log z
    rw [H.terminal_G hf hend] at he
    exact ⟨he.1, (sub_le_sub_left h₁ _).trans he.2⟩

end Path
end GaussianTilts
