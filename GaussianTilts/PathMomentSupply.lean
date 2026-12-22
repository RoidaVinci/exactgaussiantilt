module

public import GaussianTilts.PathMomentSchedule
public import GaussianTilts.ShortModel
public import GaussianTilts.LocalBuild
public import GaussianTilts.RecursionRules

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section

namespace GaussianTilts.PathMoment

/-! Nonvacuity for the concrete implementations. At a short step the
sampler for the latent variable is supplied at strictly smaller rank.
The one-step input is constructed with the actual pilot and local code. -/

open GaussianTilts.Path

variable {d N nMin : ℕ} {B ξ c A s t u a b r cu ε C : ℝ} {f : Space d → ℝ}
variable {D D₀ h : ℝ} {n : ℕ} {U P : Sampler d}

set_option synthInstance.maxSize 3000 in
set_option maxHeartbeats 600000 in
theorem short_impl (q : ShortSlot d N nMin B ξ c s h n)
    (hd : 0 < d) (hf : IsObserved B ξ f) (hξ : ξ ≤ 1)
    (hr : 1 ≤ r) (hD₀ : 0 ≤ D₀) (hD : 0 ≤ D)
    (hU : ExactOn U 1 ξ r D₀) (hP : ExactOn P (B-s-h) ξ r D) :
    Nonempty (Leaf d f B s (s+h) (coeff/(n:ℝ)^2)) := by
  have hc : Local.Compiler (Space d) (Space d) d (Space d) ℝ := Local.build hd
  obtain ⟨_,h⟩ := hc (1/√(n:ℝ)) (potentialProgram d B s h) (latentProgram P B s h)
  obtain ⟨E⟩ := h (latentRequest q.segment hf q.localTol hr hD hP)
  have hn : (24:ℝ) ≤ n := by exact_mod_cast q.lower
  let z := pairExecution q.segment hn hf hξ hr hD₀ hU
  let m := n^2-1
  have hm : (m:ℝ)+1 = (n:ℝ)^2 := by
    have hpos : 0 < n := lt_of_lt_of_le (by decide) q.lower
    unfold m
    rw [Nat.cast_sub (by exact Nat.one_le_iff_ne_zero.mpr (by positivity)),Nat.cast_pow,
      Nat.cast_one,sub_add_cancel]
  exact ⟨⟨_,short_local q.segment hf q.small hn hm (sensor z)
    (sensor_accurate q.segment hn hf hξ hr hD₀ hU)
    E.M E.estimate (ShortStep.model z E.execution m n) (fun _ => rfl)⟩⟩

set_option synthInstance.maxSize 3000 in
theorem last_impl (q : LastSlot d B ξ s) (hd : 0 < d) (hf : IsObserved B ξ f)
    (hr : 1 ≤ r) : Nonempty (Leaf d f B s B coeff) := by
  have hc : Local.Compiler (Space d) (Space d) d Unit Unit := Local.build hd
  obtain ⟨_,h⟩ := hc 1 (terminalProgram d B (B-s)) (noProgram (Space d) (Space d) d)
  obtain ⟨E⟩ := h (terminalRequest q.segment hf q.localTol hr)
  exact ⟨⟨_,terminal_local q.segment hf q.small (by ring) E.execution E.estimate⟩⟩

theorem supplied (hd : 0 < d) (hB : 1 < B) (hN : 1 ≤ N)
    (hf : IsObserved B ξ f) (hξ : ξ ≤ 1)
    (hr : 1 ≤ r) (hD₀ : 0 ≤ D₀) (hD : 0 ≤ D)
    (hU : ExactOn U 1 ξ r D₀) (ih : Recursion.Below d N B ξ r c D) :
    Nonempty (Supply d N nMin B ξ c f) := by
  refine ⟨⟨?_,fun q => Classical.choice (last_impl q hd hf hr)⟩⟩
  intro s h n q
  have hk := Schedule.rank_lt (B' := B-s-h) hN hB (by linarith [q.rank])
  exact Classical.choice (show Nonempty (Leaf d f B s (s+h) (coeff/(n:ℝ)^2)) from by
    obtain ⟨P,hP⟩ := ih (B-s-h) (by linarith [q.before]) hk q.latentTol
    exact short_impl q hd hf hξ hr hD₀ hD hU hP)

end GaussianTilts.PathMoment
