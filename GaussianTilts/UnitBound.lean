module

public import GaussianTilts.UnitSampler
public import GaussianTilts.PilotTheorem

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section

namespace GaussianTilts.UnitSampler

/-! Corollary 11, reduced only to the fully specified local compiler.
The zero-dimensional case precedes any invocation of the compiler. -/

variable {d : ℕ} {B ξ r c D : ℝ}

theorem dimension_zero (B ξ r D : ℝ) :
    ∃ P : Sampler 0, ExactOn P B ξ r D := by
  let p := Program.pure (Space 0) (fun _ : Unit => (0 : Space 0)) measurable_const
  refine ⟨p.compile (Measure.dirac ()),?_⟩
  intro f hf
  have hr : ∀ᵐ t ∂Measure.dirac (), p.Runs f t 0 0 :=
    Eventually.of_forall fun t => Program.runs_pure _ f measurable_const t
  obtain ⟨ht,he,hc⟩ := Program.compile_exact hr measurable_const measurable_const
  refine ⟨ht,he.trans ?_,(hc r).trans_le ?_⟩
  · have := hf.probability
    have hsub : Subsingleton (Space 0) :=
      ⟨fun x y => by ext i; exact Fin.elim0 i⟩
    ext s hs
    rcases s.eq_empty_or_nonempty with h|⟨x,hx⟩
    · simp [h]
    · have hu : s = univ := eq_univ_of_forall fun y => (hsub.elim x y) ▸ hx
      rw [hu, Measure.map_apply measurable_const MeasurableSet.univ, preimage_univ,
        measure_univ, measure_univ]
  · simp

def precision : ℝ := 1/1000000000000

theorem precision_pos : 0 < precision := by norm_num [precision]

theorem tolerance_ok (hB : 0 ≤ B) (hc : c ≤ precision) (h : ξ ≤ tolerance d B c) :
    ξ ≤ Local.tol d 1 ∧ ξ ≤ 1 := by
  have hp : 0 < 1 + (d:ℝ) := by positivity
  have hq : 0 < 1 + B := by positivity
  have h₁ : (1+(d:ℝ))^2 ≤ (1+(d:ℝ))^3 * (1+B)^6 := by
    exact (pow_le_pow_right₀ (by simp : 1 ≤ 1+(d:ℝ)) (by norm_num : 2 ≤ 3)).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith)))
  have ht : ξ ≤ Local.tol d 1 := by
    unfold tolerance at h
    refine h.trans ((div_le_div_of_nonneg_right hc (by positivity)).trans ?_)
    unfold precision Local.tol
    rw [div_div]
    exact div_le_div_of_nonneg_left zero_le_one (by positivity)
      (mul_le_mul_of_nonneg_left h₁ (by norm_num))
  refine ⟨ht,ht.trans ?_⟩
  unfold Local.tol
  refine div_le_self zero_le_one ?_
  exact one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by simp))

def UnitCompiler : Prop :=
  ∀ {d : ℕ}, 0 < d → Local.Compiler (Space d) Unit d Unit Unit

theorem base (H : UnitCompiler) (hr : 1 ≤ r) (hB : 0 ≤ B) (hB' : B ≤ 1)
    (hξ : 0 ≤ ξ) (ht : ξ ≤ Local.tol d 1) (hξ' : ξ ≤ 1) :
    ∃ P : Sampler d, ExactOn P B ξ r (constant r) := by
  rcases d.eq_zero_or_pos with h|h
  · subst d
    exact dimension_zero _ _ _ _
  · exact unit_of_compiler (H h) hr hB hB' hξ hξ' ht

theorem base_tolerance (H : UnitCompiler) (hr : 1 ≤ r) (hB : 0 ≤ B) (hB' : B ≤ 1)
    (hξ : 0 ≤ ξ) (hc : c ≤ precision) (ht : ξ ≤ tolerance d B c) :
    ∃ P : Sampler d, ExactOn P B ξ r (constant r) := by
  obtain ⟨h₁,h₂⟩ := tolerance_ok hB hc ht
  exact base H hr hB hB' hξ h₁ h₂

theorem corollary6_of_compiler (H : UnitCompiler) (hr : 1 ≤ r) :
    Pilot.UnitBound r precision (constant r) :=
  fun _ _ hξ ht => base_tolerance H hr zero_le_one le_rfl hξ le_rfl ht

theorem pilot_of_compiler (H : UnitCompiler) (hr : 1 ≤ r) :
    ∃ c C, 0 < c ∧ 0 < C ∧ Pilot.PilotBound r c C :=
  Pilot.proposition8 hr precision_pos (constant_pos hr).le (corollary6_of_compiler H hr)

end GaussianTilts.UnitSampler
