module

public import GaussianTilts.PathMomentAssembly
public import GaussianTilts.PathMomentSupply

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section

namespace GaussianTilts.PathMoment

/-! Supplementary certificate for the retained-increment formulation.
The main sampler uses an independent cost proof by replay. Neither global
moment estimate below is an assumption of that proof. -/

variable {d N nMin : ℕ} {B ξ c A s t u a b r cu ε C : ℝ} {f : Space d → ℝ}
variable {X Y : Part d} {D D₀ : ℝ} {U : Sampler d}

/-- The full reference path bound with a numerical exponent. -/
def PathEstimate (X : Part d) (f : Space d → ℝ) : Prop :=
  Integrable (fun p => X.M.S 0 p.1 p.2 ^ 2 / Real.exp (f (X.endpoint p.1) - logZ f))
    (X.P.prod X.μ) ∧
  (∫ p, X.M.S 0 p.1 p.2 ^ 2 / Real.exp (f (X.endpoint p.1) - logZ f)
    ∂X.P.prod X.μ) ≤ Real.exp (3*coeff)

/-- Both path estimates, the projected comparison law and the full
Radon–Nikodym display after attaching the independent array. -/
structure Checked (X Y : Part d) (U : Sampler d) (B : ℝ)
    (hf : Measurable f) {L : ℝ} (hL : 0 ≤ L) : Prop where
  plus : PathEstimate X f
  minus : PathEstimate Y (-f)
  projectLaw : MeasurePreserving (project X Y B) (comparison X Y U B f)
    (((target f).prod (target (-f))).prod (Normalizer.baseLaw U B f))
  relative : Display (base X Y U B f) (tapes X Y B) (assembled X Y U B hf hL)
    (comparison X Y U B f) (denominator X Y B f) (total L (3*coeff) (3*coeff))

theorem check (H : X.Bound f B 0 B (3*coeff)) (J : Y.Bound (-f) B 0 B (3*coeff))
    (U : Sampler d) (hB : 0 < B) (hf : IsObserved B ξ f) {L : ℝ} (hL : 0 ≤ L) :
    Checked X Y U B hf.1 hL :=
  ⟨H.pathmoment hB hf.1,J.pathmoment hB hf.1.neg,comparison_projection H J U hB hf,
    assembled_display H J U hB hf hL⟩

/-- Uniform over all leaf models with the given one-step estimates.
A single numerical bound covers every dimension and starting grid count,
including the squared multiplier exp(2(7+2L)) of the signed paths. -/
theorem path_and_relative (G : Schedule.Good A r cu nMin ε N c C)
    (U : Sampler d) (hB : 1 < B) (hξ : 0 ≤ ξ) (htol : ξ ≤ tolerance d B c)
    (hf : IsObserved B ξ f) :
    ∃ p : Plan d N nMin B ξ c A 0 B (Schedule.loss A),
      ∀ (D : Supply d N nMin B ξ c f) (E : Supply d N nMin B ξ c (-f)),
      Checked (p.run D) (p.run E) U B hf.1 (zero_le_one.trans G.loss_one) := by
  have hA : 0 < A := by
    have h := G.loss_one
    unfold Schedule.loss at h
    linarith
  obtain ⟨p⟩ := plan G hB hξ htol
  exact ⟨p,fun D E => check (p.full D hf.1 hA) (p.full E hf.1.neg hA) U
    (zero_lt_one.trans hB) hf _⟩

/-- At any induction step the local compiler, the unit sampler and exact
samplers at smaller ranks supply the actual one-step witnesses. No extra
hypothesis on a global path, higher query moments, or normalizer accuracy
is needed for these second-moment estimates. -/
theorem at_rank (G : Schedule.Good A r cu nMin ε N c C)
    (hd : 0 < d) (hB : 1 < B) (hξ : 0 ≤ ξ) (htol : ξ ≤ tolerance d B c)
    (hf : IsObserved B ξ f) (hr : 1 ≤ r) (hD₀ : 0 ≤ D₀) (hD : 0 ≤ D)
    (hU : ExactOn U 1 ξ r D₀) (ih : Recursion.Below d N B ξ r c D) :
    ∃ (p : Plan d N nMin B ξ c A 0 B (Schedule.loss A))
      (J : Supply d N nMin B ξ c f) (K : Supply d N nMin B ξ c (-f)),
      Checked (p.run J) (p.run K) U B hf.1 (zero_le_one.trans G.loss_one) := by
  have hs := G.small (by linarith) hξ htol
  obtain ⟨p,hp⟩ := path_and_relative G U hB hξ htol hf
  obtain ⟨J⟩ := supplied (nMin := nMin) hd hB G.N_one hf hs.le_one hr hD₀ hD hU ih
  obtain ⟨K⟩ := supplied (nMin := nMin) hd hB G.N_one (Path.neg_observed hf) hs.le_one hr
    hD₀ hD hU ih
  exact ⟨p,J,K,hp J K⟩

end GaussianTilts.PathMoment
