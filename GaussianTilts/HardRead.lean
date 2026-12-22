module

public import GaussianTilts.CappedProof
public import GaussianTilts.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Paper.Hard

/-- An n-query experiment. The public data may include a random seed.
Each round reveals one linear observation of the hidden vector.
Later directions can depend measurably on all observations so far. -/
def Reads : ℕ → {Ω : Type} → [MeasurableSpace Ω] → {m : ℕ} →
    (Ω × E m → ℝ≥0∞) → Prop
  | 0, Ω, _, _, F =>
    ∃ b : Ω → ℝ≥0∞, Measurable b ∧ ∀ t v, F (t,v) = b t
  | n+1, Ω, _, m, F =>
    ∃ (q : Ω → E m) (G : (Ω × ℝ) × E m → ℝ≥0∞), Measurable q ∧ Reads n G ∧
      ∀ t v, F (t,v) = G ((t,⟪v,q t⟫),v)

variable {n m k : ℕ} {Ω U : Type} [MeasurableSpace Ω] [MeasurableSpace U]
    {F : Ω × E m → ℝ≥0∞}

theorem Reads.measurable (h : Reads n F) : Measurable F := by
  induction n generalizing Ω with
  | zero =>
    obtain ⟨b,hb,he⟩ := h
    rw [show F = b ∘ Prod.fst from funext fun t => he _ _]
    exact hb.comp measurable_fst
  | succ n ih =>
    obtain ⟨q,G,hq,hG,he⟩ := h
    rw [show F = fun t => G ((t.1,⟪t.2,q t.1⟫),t.2) from funext fun t => he _ _]
    exact (ih hG).comp ((measurable_fst.prodMk
      (continuous_inner.measurable.comp (measurable_snd.prodMk (hq.comp measurable_fst)))).prodMk measurable_snd)

/-- Measurable changes of public data and postprocessing do not
consume observations. This includes ignoring all remaining rounds. -/
theorem Reads.modify (h : Reads n F) (a : U → Ω) (ha : Measurable a)
    (b : U × ℝ≥0∞ → ℝ≥0∞) (hb : Measurable b) :
    Reads n (fun t : U × E m => b (t.1,F (a t.1,t.2))) := by
  induction n generalizing U Ω with
  | zero =>
    obtain ⟨c,hc,he⟩ := h
    exact ⟨fun t => b (t,c (a t)),hb.comp (measurable_id.prodMk (hc.comp ha)),
      fun _ _ => by simp only [he]⟩
  | succ n ih =>
    obtain ⟨q,G,hq,hG,he⟩ := h
    refine ⟨q ∘ a,_, hq.comp ha, ih hG (fun t : U × ℝ => (a t.1,t.2))
      ((ha.comp measurable_fst).prodMk measurable_snd)
      (fun t => b (t.1.1,t.2)) (hb.comp (measurable_fst.fst.prodMk measurable_snd)), ?_⟩
    intro t v
    simp only [he,Function.comp_apply]

/-- Restriction of a projection experiment to an affine subspace which
may itself depend measurably on the public data. D and c describe
the linear and constant parts of each restricted observation. -/
theorem Reads.affine (h : Reads n F) (a : U → Ω) (ha : Measurable a)
    (T : U × E k → E m) (D : U × E m → E k) (c : U × E m → ℝ)
    (hD : Measurable D) (hc : Measurable c)
    (he : ∀ t v q, ⟪T (t,v),q⟫ = ⟪v,D (t,q)⟫ + c (t,q)) :
    Reads n (fun t : U × E k => F (a t.1,T t)) := by
  induction n generalizing U Ω with
  | zero =>
    obtain ⟨b,hb,hb'⟩ := h
    exact ⟨b ∘ a,hb.comp ha,fun _ _ => hb' _ _⟩
  | succ n ih =>
    obtain ⟨q,G,hq,hG,hF⟩ := h
    have h₁ := measurable_id.prodMk (hq.comp ha)
    let upd : U × ℝ → Ω × ℝ := fun t => (a t.1,t.2 + c (t.1,q (a t.1)))
    have hu : Measurable upd := (ha.comp measurable_fst).prodMk
      (measurable_snd.add ((hc.comp h₁).comp measurable_fst))
    have hh := ih hG upd hu (fun t => T (t.1.1,t.2)) (fun t => D (t.1.1,t.2))
      (fun t => c (t.1.1,t.2)) (hD.comp (measurable_fst.fst.prodMk measurable_snd))
      (hc.comp (measurable_fst.fst.prodMk measurable_snd)) (fun t => he t.1)
    refine ⟨fun t => D (t,q (a t)),_,hD.comp h₁,hh,?_⟩
    intro t v
    simp only [hF,he,upd]

end GaussianTilts.Paper.Hard
