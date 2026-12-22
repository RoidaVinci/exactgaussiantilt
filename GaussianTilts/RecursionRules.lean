module

public import GaussianTilts.PathShort
public import GaussianTilts.UnitBound
public import GaussianTilts.ScheduleTheorem

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section

namespace GaussianTilts.Recursion

/-! Local induction rules with constants independent of the grid and
the recursive budget. The same bound A absorbs the terminal path costs. -/

open GaussianTilts.Path

variable {d N nMin : ℕ} {B s h ξ r A C D D₀ ε c : ℝ}
  {U P : Sampler d}

def TerminalCompiler : Prop :=
  ∀ {d : ℕ}, 0 < d → Local.Compiler (Space d) (Space d) d Unit Unit

structure Bounds (r D₀ A : ℝ) (nMin : ℕ) : Prop where
  one : 1 ≤ A
  minimum : 24 ≤ nMin
  loss : Local.logCost ≤ A
  mass : Local.reverseCap ≤ A
  last : terminalCost r ≤ A
  short : ∀ {d : ℕ} {B s h ξ D : ℝ} {n : ℕ} {U P : Sampler d},
    0 < d → Segment B s h n → nMin ≤ n → 0 ≤ ξ → ξ ≤ 1 →
    ξ ≤ Local.tol d (1/√(n:ℝ)) → ξ ≤ 1/(n:ℝ)^2 → 0 ≤ D →
    ExactOn U 1 ξ r D₀ → ExactOn P (B-s-h) ξ r D →
    Available d B ξ r s (s+h) (A/(n:ℝ)^2)
      (A*(n:ℝ)^10*scale (B-s) +
        A*Real.exp (-(√(n:ℝ))/(256*r)) * (1+D*scale B))

theorem bounds (h : Short) (hr : 1 ≤ r) (hD₀ : 0 ≤ D₀) :
    ∃ (A : ℝ) (nMin : ℕ), Bounds r D₀ A nMin := by
  obtain ⟨a,m,ha,hm,hshort⟩ := h r D₀ hr hD₀
  let A := max a (max Local.logCost (max Local.reverseCap (terminalCost r)))
  have he : a ≤ A := le_max_left _ _
  refine ⟨A,m,ha.trans he,hm,le_max_of_le_right (le_max_left _ _),
    le_max_of_le_right (le_max_of_le_right (le_max_left _ _)),
    le_max_of_le_right (le_max_of_le_right (le_max_right _ _)),?_⟩
  intro d B s t ξ D n U P hd H hn hξ h₁ h₂ h₃ hD hU hP
  refine (hshort hd H hn hξ h₁ h₂ h₃ hD hU hP).mono ?_ ?_
  · exact div_le_div_of_nonneg_right he (sq_nonneg _)
  · have hB := scale_pos B
    have hs := scale_pos (B-s)
    gcongr

/-- Only samplers at strictly smaller integer rank appear in this premise. -/
def Below (d N : ℕ) (B ξ r c D : ℝ) : Prop :=
  ∀ B' : ℝ, 0 ≤ B' → Schedule.rank N B' < Schedule.rank N B →
    ξ ≤ tolerance d B' c → ∃ P : Sampler d, ExactOn P B' ξ r D

theorem Bounds.rules (H : Bounds r D₀ A nMin) (ht : TerminalCompiler)
    (hd : 0 < d) (hr : 1 ≤ r) (hB : 1 < B) (hD : 0 ≤ D) (hξ : 0 ≤ ξ)
    (hN : 1 ≤ N) (hsmall : Schedule.Small d B ξ UnitSampler.precision)
    (hU : ExactOn U 1 ξ r D₀) (ih : Below d N B ξ r c D) :
    Schedule.Rules (Available d B ξ r) d N nMin B ξ r A D c where
  mono _ _ _ _ _ hL hC h := h.mono hL hC
  add _ _ _ _ _ _ _ _ h h' := Available.add hr h h'
  terminal hs hs' hb := terminal_available (ht hd) hB.le hr hsmall.local_one hs hs' hb
    H.loss H.mass H.last
  short := by
    intro s h n Hs hn _ _ hdrop _ hstop hl hn' hp
    have hk := Schedule.rank_lt (B' := B-s-h) hN hB (by linarith)
    obtain ⟨P,hP⟩ := ih (B-s-h) (by linarith) hk hp
    exact H.short hd Hs hn hξ hsmall.le_one hl hn' hD hU hP

end GaussianTilts.Recursion
