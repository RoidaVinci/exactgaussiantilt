module

public import GaussianTilts.ProxForm

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Paper.Prox

open Pilot
open scoped MeasureTheory

variable {d : ℕ} {μ : Measure (E d)} [IsProbabilityMeasure μ]
  {K : Kernel (E d) (E d)} [IsMarkovKernel K] {f : E d → ℝ}

theorem extend_gap (he : K ∘ₘ μ = μ) {b : ℝ}
    (hh : ∀ v, BM v → b*Var[v; μ] ≤ form μ K v) : hasGap μ K b := by
  intro v h
  let u := h.aestronglyMeasurable.mk v
  have hu : Measurable u := h.aestronglyMeasurable.measurable_mk
  have heq : v =ᵐ[μ] u := h.aestronglyMeasurable.ae_eq_mk
  have hi : MemLp u 2 μ := (memLp_congr_ae heq).mp h
  rw [variance_congr heq, form_congr he heq]
  exact le_of_tendsto_of_tendsto' ((clip_var hu hi).const_mul b) (clip_form he hu hi)
    (fun n => hh _ (clip_bm hu n))

theorem extend_positive {G : ℝ} {V : E d → ℝ} (hG : 0 < G) (h : admissible G V)
    (hK : Transition G V K) (hf : MemLp f 2 (equilibrium V)) :
    0 ≤ ∫ p, f p.1 * f p.2 ∂(equilibrium V ⊗ₘ K) := by
  have := equilibrium_prob h
  have he := invariant hG h hK
  let u := hf.aestronglyMeasurable.mk f
  have hu : Measurable u := hf.aestronglyMeasurable.measurable_mk
  have heq : f =ᵐ[equilibrium V] u := hf.aestronglyMeasurable.ae_eq_mk
  have hi : MemLp u 2 (equilibrium V) := (memLp_congr_ae heq).mp hf
  have hh : form (equilibrium V) K u ≤ (∫ x, (u x)^2 ∂equilibrium V) := by
    refine le_of_tendsto_of_tendsto' (clip_form he hu hi) (clip_sq_int hu hi) fun n => ?_
    rw [form_bm hG h hK (clip_bm hu n)]
    exact sub_le_self _ (cross_pos hG h (clip_bm hu n))
  have hsq : (∫ x, f x ^ 2 ∂equilibrium V) = (∫ x, u x ^ 2 ∂equilibrium V) :=
    integral_congr_ae (heq.mono fun x hx => congrArg (fun t : ℝ => t^2) hx)
  rw [← form_congr he heq,form_eq he hf,← hsq] at hh
  linarith only [hh]

omit [IsMarkovKernel K] in
theorem gap_holds {μ : Measure (E d)} (hn : {b | hasGap μ K b}.Nonempty) : hasGap μ K (gap μ K) := by
  intro v hv
  rcases (variance_nonneg v μ).eq_or_lt with h | h
  · rw [← h,mul_zero,form]
    exact div_nonneg (integral_nonneg fun _ => sq_nonneg _) (by norm_num)
  · rw [← le_div_iff₀ h]
    exact csSup_le hn (fun a ha => (le_div_iff₀ h).mpr (ha v hv))

omit [IsMarkovKernel K] in
theorem real_gap {μ : Measure (E d)} {a b : ℝ} (ha : hasGap μ K a)
    (hb : ∀ c : ℝ, hasGap μ K c → c ≤ b) :
    hasGap μ K (gap μ K) ∧ a ≤ gap μ K ∧ gap μ K ≤ b := by
  have hn : {c | hasGap μ K c}.Nonempty := ⟨a,ha⟩
  have hh : BddAbove {c | hasGap μ K c} := ⟨b,fun c hc => hb c hc⟩
  exact ⟨gap_holds hn,le_csSup hh ha,csSup_le hn (fun c hc => hb c hc)⟩

end GaussianTilts.Paper.Prox
