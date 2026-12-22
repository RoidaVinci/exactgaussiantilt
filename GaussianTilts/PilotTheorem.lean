module

public import GaussianTilts.PilotEstimator

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section

namespace GaussianTilts.Pilot

/-! The pilot estimator.
The only sampling dependency is the unit-scale sampler. -/

variable {d : ℕ} {B ξ τ α r D c : ℝ} {f : Space d → ℝ} {P : Sampler d}

/-- The cost includes all outcomes. All guarantees are uniform over the
entire class of fixed measurable perturbed potentials. -/
def PilotOn (Q : Estimator d) (B ξ τ α r C : ℝ) :=
  ∀ f, IsObserved B ξ f →
    (∀ᵐ t ∂seedLaw, Q.Terminates f t) ∧
    1-α ≤ seedLaw.real {t | |Q.out f t-logZ f| ≤ τ} ∧
    Q.cost r f ≤ ENNReal.ofReal (C * pilotScale B τ α)

theorem public_observed (hf : IsObserved B ξ f) :
    IsObserved ((publicL B)^2) ξ f := by
  obtain ⟨hm,g,hg,hclose⟩ := hf
  refine ⟨hm,g,hg.mono ?_,hclose⟩
  rw [Real.sqrt_sq (zero_le_one.trans (publicL_ge B))]
  exact le_max_right _ _

theorem pilot_for_unit (hB : 0 ≤ B) (hξ : ξ ≤ 1) (hr : 1 ≤ r)
    (hD : 0 ≤ D) (hP : ExactOn P 1 ξ r D) (hτ : 0 < τ) (hτ' : τ ≤ 1)
    (hα : 0 < α) (hα' : α ≤ 1/4) :
    PilotOn (estimator P (publicL B) τ α) B ξ τ α r (pilotConstant (unitCost D)) := by
  intro f hf
  obtain ⟨ht,he,hc⟩ := estimator_spec (publicL_ge B) hξ (public_observed hf) hr hD hP hτ hτ' hα hα'
  exact ⟨ht,he,hc.trans (ENNReal.ofReal_mono
    (fullCost_le (unitCost_nonneg hD) hB hτ hτ' hα hα'))⟩

def pilotTolerance (c : ℝ) := min 1 (c/64)

theorem pilotTolerance_pos (hc : 0 < c) : 0 < pilotTolerance c :=
  lt_min zero_lt_one (by positivity)

theorem tolerance_unit (hc : 0 < c) (hB : 0 ≤ B) (hξ : ξ ≤ tolerance d B (pilotTolerance c)) :
    ξ ≤ 1 ∧ ξ ≤ tolerance d 1 c := by
  have hl : 1 ≤ (1+(d:ℝ))^3 * (1+B)^6 :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by simp)) (one_le_pow₀ (by linarith))
  constructor
  · exact hξ.trans ((div_le_self (pilotTolerance_pos hc).le hl).trans (min_le_left _ _))
  · refine hξ.trans ?_
    unfold tolerance
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h₁ := mul_le_mul_of_nonneg_right (show pilotTolerance c ≤ c/64 from min_le_right _ _)
      (show 0 ≤ (1+(d:ℝ))^3 * (1+1)^6 by positivity)
    refine h₁.trans ?_
    have h₂ := le_mul_of_one_le_right (show 0 ≤ c * (1+(d:ℝ))^3 by positivity)
      (one_le_pow₀ (show (1:ℝ) ≤ 1+B by linarith) (n := 6))
    linarith

def UnitBound (r c D : ℝ) : Prop :=
  ∀ (d : ℕ) (ξ : ℝ), 0 ≤ ξ → ξ ≤ tolerance d 1 c →
    ∃ P : Sampler d, ExactOn P 1 ξ r D

def PilotBound (r c C : ℝ) : Prop :=
  ∀ (d : ℕ) (B ξ τ α : ℝ),
    0 ≤ B → 0 ≤ ξ → ξ ≤ tolerance d B c →
    0 < τ → τ ≤ 1 → 0 < α → α ≤ 1/4 →
      ∃ Q : Estimator d, PilotOn Q B ξ τ α r C

theorem pilot_bound (hr : 1 ≤ r) (hc : 0 < c) (hD : 0 ≤ D)
    (hP : UnitBound r c D) :
    PilotBound r (pilotTolerance c) (pilotConstant (unitCost D)) := by
  intro d B ξ τ α hB hξ htol hτ hτ' hα hα'
  obtain ⟨hξ',hu⟩ := tolerance_unit hc hB htol
  obtain ⟨P,h⟩ := hP d ξ hξ hu
  exact ⟨_,pilot_for_unit hB hξ' hr hD h hτ hτ' hα hα'⟩

/-- The uniform-constant pilot estimate as a theorem from Corollary 11. -/
theorem proposition8 (hr : 1 ≤ r) (hc : 0 < c) (hD : 0 ≤ D) (hP : UnitBound r c D) :
    ∃ c' C : ℝ, 0 < c' ∧ 0 < C ∧ PilotBound r c' C :=
  ⟨_,_,pilotTolerance_pos hc,pilotConstant_pos (unitCost_nonneg hD),pilot_bound hr hc hD hP⟩

end GaussianTilts.Pilot
