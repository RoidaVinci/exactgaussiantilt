module

public import GaussianTilts.RecursionRules
public import GaussianTilts.FinalSampler

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section

namespace GaussianTilts.Recursion

/-! The recursive policy is constructed by strong induction on the
ceiling rank. We set the final bound in advance. This avoids any appeal
to finiteness of a supremum over unknown recursive samplers. -/

open GaussianTilts.Path

variable {d N nMin : ℕ} {B s h ξ r A C D D₀ ε c : ℝ}
  {U P : Sampler d}

theorem enlarge (h : ExactOn P B ξ r D) {D' : ℝ} (hD : D ≤ D') : ExactOn P B ξ r D' := by
  intro f hf
  obtain ⟨ht,he,hc⟩ := h f hf
  exact ⟨ht,he,hc.trans (ENNReal.ofReal_mono (mul_le_mul_of_nonneg_right hD (scale_pos B).le))⟩

/-- The final allocation constant is independent of the grid, so this
coefficient can be chosen before the first block size is selected. -/
def factor (r A : ℝ) :=
  FinalSampler.constant r (Schedule.loss A) (UnitSampler.constant r)

def fraction (r A : ℝ) := 1 / (2 * factor r A)

def budget (r A C : ℝ) := max (UnitSampler.constant r) (2 * factor r A * (C+1))

theorem factor_pos (hr : 1 ≤ r) (A : ℝ) : 0 < factor r A :=
  FinalSampler.constant_pos hr _ (UnitSampler.constant_pos hr).le

theorem fraction_pos (hr : 1 ≤ r) (A : ℝ) : 0 < fraction r A :=
  one_div_pos.mpr (mul_pos (by norm_num) (factor_pos hr A))

theorem budget_pos (hr : 1 ≤ r) (A C : ℝ) : 0 < budget r A C :=
  lt_of_lt_of_le (UnitSampler.constant_pos hr) (le_max_left _ _)

theorem contract (hr : 1 ≤ r) (A C : ℝ) :
    factor r A * (C + fraction r A * budget r A C + 1) ≤ budget r A C := by
  have hp := factor_pos hr A
  have h₁ : 2 * factor r A * (C+1) ≤ budget r A C := le_max_right _ _
  have h₂ : factor r A * fraction r A = 1/2 := by
    unfold fraction
    field_simp
  linarith [congrArg (fun t : ℝ => t * budget r A C) h₂]

/-- The recursive step goes through a genuinely smaller sampler for
every latent call. The same D covers the initial, terminal and inductive
cases. The compiler must serve all prefixes under each observed oracle. -/
theorem step (hu : UnitSampler.UnitCompiler) (ht : TerminalCompiler)
    (hr : 1 ≤ r) (H : Bounds r (UnitSampler.constant r) A nMin)
    (G : Schedule.Good A r UnitSampler.precision nMin (fraction r A) N c C)
    (hd : 0 < d) (hB : 0 ≤ B) (hξ : 0 ≤ ξ) (htol : ξ ≤ tolerance d B c)
    (ih : Below d N B ξ r c (budget r A C)) :
    ∃ p : Sampler d, ExactOn p B ξ r (budget r A C) := by
  have hs := G.small hB hξ htol
  have hD₀ := UnitSampler.constant_pos hr
  have hD := budget_pos hr A C
  rcases le_or_gt B 1 with hb|hb
  · obtain ⟨p,hp⟩ := UnitSampler.base hu hr hB hb hξ hs.local_one hs.le_one
    exact ⟨p,enlarge hp (le_max_left _ _)⟩
  obtain ⟨U,hU⟩ := UnitSampler.corollary6_of_compiler hu hr d ξ hξ hs.unit
  have hpath := G.build hb hD.le hξ htol
    (H.rules ht hd hr hb hD.le hξ G.N_one hs hU ih)
  have hcost : 0 ≤ C + fraction r A * budget r A C :=
    add_nonneg G.cost_pos.le (mul_nonneg (fraction_pos hr A).le hD.le)
  have hp := (zero_lt_one.trans hb)
  obtain ⟨p,hp'⟩ := FinalSampler.exactOn hr G.loss_one hD₀.le hp hξ hs.scaled hcost hU
    (Available.full hp hr hpath)
  exact ⟨p,enlarge hp' (contract hr A C)⟩

theorem inductive_bound (hu : UnitSampler.UnitCompiler) (ht : TerminalCompiler)
    (hr : 1 ≤ r) (H : Bounds r (UnitSampler.constant r) A nMin)
    (G : Schedule.Good A r UnitSampler.precision nMin (fraction r A) N c C) :
    RobustBound r c (budget r A C) := by
  intro d B ξ hB hξ htol
  rcases d.eq_zero_or_pos with h|hd
  · subst d
    exact UnitSampler.dimension_zero _ _ _ _
  suffices ∀ m : ℕ, ∀ b : ℝ, Schedule.rank N b = m → 0 ≤ b →
      ξ ≤ tolerance d b c → ∃ p : Sampler d, ExactOn p b ξ r (budget r A C) from
    this _ B rfl hB htol
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro b hb hb' htol'
    refine step hu ht hr H G hd hb' hξ htol' ?_
    intro b' hk hlt htol''
    exact ih _ (hlt.trans_eq hb) b' rfl hk htol''

end GaussianTilts.Recursion
