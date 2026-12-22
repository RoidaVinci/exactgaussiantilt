module

public import GaussianTilts.PathMomentInterval

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section

namespace GaussianTilts.PathMoment

/-! First prove each one-step estimate directly for the actual record score.
Only the accuracy of the two-pilot sensor and the local record estimates enter. -/

open Allocation GaussianTilts.Path

variable {d : ℕ} {B s t u h n ξ a b r D : ℝ}
  {f : Space d → ℝ} {X Y : Part d}

variable {U V Ω : Type} [MeasurableSpace U] [MeasurableSpace V] [MeasurableSpace Ω]
  {μ : Measure U} {ρ : Measure Ω} [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ]
  {m : ℕ}

def atom (B h : ℝ) (μ : Measure U) [IsProbabilityMeasure μ]
    (M : Chain.Model (Space d) (Space d) U V) : Part d where
  Z := Space d
  Fwd := U
  Rev := V
  P := gaussian d
  μ := μ
  e := Function.uncurry (move B h)
  he := move_m B h measurable_fst measurable_snd
  M := M

/-- A uniform multiplier, independent of the initial grid count. -/
def coeff := max 1 (max (Step.momentConst extraBound) (Step.extraConst extraBound))

theorem coeff_ge : 1 ≤ coeff := le_max_left _ _
theorem coeff_pos : 0 < coeff := zero_lt_one.trans_le coeff_ge

theorem coeff_short : Step.momentConst extraBound ≤ coeff :=
  (le_max_left _ _).trans (le_max_right _ _)

theorem coeff_terminal : Step.extraConst extraBound ≤ coeff :=
  (le_max_right _ _).trans (le_max_right _ _)

/-- Short-step estimate. The score is exactly R + κ I S*. -/
theorem short (H : Segment B s h n) (hf : IsObserved B ξ f) (hξ : ξ ≤ 1/n^2)
    (hn : 24 ≤ n) (hm : (m:ℝ)+1 = n^2)
    (p : Space d → Step.Sensor d Ω) (hp : ∀ x, (p x).accurate ρ n (g f B s h x))
    (W : Space d → Space d → U → ℝ)
    (hw : ∀ x, Step.Extra μ extraBound n (g f B s h x) (W x))
    (M : Chain.Model (Space d) (Space d) (Step.Tape d Ω U m) V)
    (he : ∀ x, M.S x = (p x).forward n (W x)) :
    (atom B h (Step.tapeLaw d ρ m μ) M).Bound f B s (s+h) (coeff/n^2) := by
  refine ⟨H.gaussianMove d,fun x => ?_⟩
  change Moment (gaussian d) (Step.tapeLaw d ρ m μ) (M.S x) (g f B s h x) _
  rw [he]
  have he' := (p x).fwd_moment (H.small hf hξ x) hn (hp x) hm extraBound_pos.le (hw x)
  apply of_integral he'.1
  refine he'.2.trans ?_
  rw [add_comm]
  exact (add_le_add_left (div_le_div_of_nonneg_right coeff_short (sq_nonneg n)) _).trans
    (Real.add_one_le_exp _)

/-- The local estimate supplies the extra record at δ = 1/√n. -/
theorem short_local (H : Segment B s h n) (hf : IsObserved B ξ f) (hξ : ξ ≤ 1/n^2)
    (hn : 24 ≤ n) (hm : (m:ℝ)+1 = n^2)
    (p : Space d → Step.Sensor d Ω) (hp : ∀ x, (p x).accurate ρ n (g f B s h x))
    {R : Type} [MeasurableSpace R] {ν : Measure R}
    (L : Space d → Operations (Space d) U R)
    (hl : ∀ x, Local.Estimate (L x) μ ν
      (Local.normalizedLog (gaussian d) (l f B s h x) (1/√n)) r D)
    (M : Chain.Model (Space d) (Space d) (Step.Tape d Ω U m) V)
    (he : ∀ x, M.S x = (p x).forward n (L x).S) :
    (atom B h (Step.tapeLaw d ρ m μ) M).Bound f B s (s+h) (coeff/n^2) :=
  short H hf hξ hn hm p hp (fun x => (L x).S)
    (fun x => as_extra (hl x) (H.latent_G hf x)) M he

theorem terminal (H : Segment B s h 1) (hf : IsObserved B ξ f) (hξ : ξ ≤ 1)
    (hend : s+h = B) (W : Chain.Model (Space d) (Space d) U V)
    (hw : ∀ x, Step.Extra μ extraBound 1 (g f B s h x) (W.S x)) :
    (atom B h μ W).Bound f B s B coeff := by
  suffices (atom B h μ W).Bound f B s (s+h) coeff by rwa [hend] at this
  refine ⟨H.gaussianMove d,fun x => ?_⟩
  change Moment (gaussian d) μ (W.S x) (g f B s h x) _
  have hi := (hw x).weighted (H.small hf (by simpa) x)
  exact of_integral hi.1 (hi.2.trans (coeff_terminal.trans
    (le_trans (le_add_of_nonneg_right zero_le_one) (Real.add_one_le_exp _))))

theorem terminal_local (H : Segment B s h 1) (hf : IsObserved B ξ f) (hξ : ξ ≤ 1)
    (hend : s+h = B)
    {L : Space d → Operations (Space d) U V} {ν : Measure V}
    {E : Local.Code (Space d) (Space d) d U V}
    (e : Local.Execution E f L μ ν)
    (hl : ∀ x, Local.Estimate (L x) μ ν
      (Local.normalizedLog (Measure.dirac ()) (GaussianTilts.Path.terminal f B h x) 1) r 0) :
    (atom B h μ (GaussianTilts.Path.model e)).Bound f B s B coeff := by
  refine terminal H hf hξ hend _ fun x => as_extra (hl x) (fun w => ?_)
  rw [H.terminal_G hf hend,Real.sqrt_one,one_mul]

end GaussianTilts.PathMoment
