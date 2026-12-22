module

public import GaussianTilts.ProxCut

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Paper.Prox

open Pilot
open scoped MeasureTheory

variable {d : ℕ} {μ : Measure (E d)} [IsProbabilityMeasure μ]
  {K : Kernel (E d) (E d)} [IsMarkovKernel K] {f : E d → ℝ}

theorem first_law (μ : Measure (E d)) [IsProbabilityMeasure μ]
    (K : Kernel (E d) (E d)) [IsMarkovKernel K] :
    MeasurePreserving Prod.fst (μ ⊗ₘ K) μ := ⟨measurable_fst,Measure.fst_compProd _ _⟩

theorem last_law (he : K ∘ₘ μ = μ) :
    MeasurePreserving Prod.snd (μ ⊗ₘ K) μ :=
  ⟨measurable_snd,(Measure.snd_compProd _ _).trans he⟩

theorem pull_real {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {ν : Measure X} {τ : Measure Y} {p : X → Y}
    (hp : MeasurePreserving p ν τ) {g : Y → ℝ} (hg : AEStronglyMeasurable g τ) :
    (∫ x, g (p x) ∂ν) = ∫ y, g y ∂τ := by
  have hh : AEStronglyMeasurable g (ν.map p) := by rw [hp.map_eq];exact hg
  rw [← integral_map hp.measurable.aemeasurable hh,hp.map_eq]

theorem form_eq (he : K ∘ₘ μ = μ) (hf : MemLp f 2 μ) :
    form μ K f = (∫ x, f x ^ 2 ∂μ) - (∫ p, f p.1 * f p.2 ∂(μ ⊗ₘ K)) := by
  have h₁ := hf.comp_measurePreserving (first_law μ K)
  have h₂ := hf.comp_measurePreserving (last_law he)
  have h₃ : Integrable (fun p => f p.1 * f p.2) (μ ⊗ₘ K) := h₁.integrable_mul h₂
  have h₄ : Integrable (fun p => f p.1 ^ 2) (μ ⊗ₘ K) := h₁.integrable_sq
  have h₅ : Integrable (fun p => f p.2 ^ 2) (μ ⊗ₘ K) := h₂.integrable_sq
  have h₆ : Integrable (fun p => f p.1 ^ 2 + f p.2 ^ 2) (μ ⊗ₘ K) := h₄.add h₅
  have hsq (a b : ℝ) : (a-b)^2 = a^2+b^2-2*(a*b) := by ring
  unfold form
  simp_rw [hsq]
  rw [integral_sub h₆ (h₃.const_mul 2),integral_add h₄ h₅,integral_const_mul,
    pull_real (first_law μ K) hf.integrable_sq.1,pull_real (last_law he) hf.integrable_sq.1]
  ring

theorem form_bm {G : ℝ} {V : E d → ℝ} (hG : 0 < G) (h : admissible G V)
    (hK : Transition G V K) (hf : BM f) :
    form (equilibrium V) K f = (∫ x, f x ^ 2 ∂equilibrium V) -
      ∫ x, f x * step G V f x ∂equilibrium V := by
  have := equilibrium_prob h
  rw [form_eq (invariant hG h hK) (hf.mem_two _),joint_eq hK hf hf]

theorem clip_form (he : K ∘ₘ μ = μ) (hf : Measurable f) (hi : MemLp f 2 μ) :
    Tendsto (fun n => form μ K (fun x => clip n (f x))) atTop (𝓝 (form μ K f)) := by
  have h₁ := hi.comp_measurePreserving (first_law μ K)
  have h₂ := hi.comp_measurePreserving (last_law he)
  have h₃ : Integrable (fun p => (f p.1 - f p.2)^2) (μ ⊗ₘ K) := (h₁.sub h₂).integrable_sq
  unfold form
  apply Tendsto.div_const
  refine tendsto_integral_of_dominated_convergence (fun p => (f p.1-f p.2)^2)
    (fun n => ?_) h₃ (fun n => Eventually.of_forall fun p => ?_)
    (Eventually.of_forall fun p => ((clip_lim _).sub (clip_lim _)).pow 2)
  · have hc := clip_bm hf n
    exact ((hc.meas.comp measurable_fst).sub (hc.meas.comp measurable_snd) |>.pow_const _).aestronglyMeasurable
  · rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact sq_le_sq.mpr (clip_dist _ _ _)

theorem form_congr (he : K ∘ₘ μ = μ) {g : E d → ℝ} (hf : f =ᵐ[μ] g) :
    form μ K f = form μ K g := by
  unfold form
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [(first_law μ K).quasiMeasurePreserving.ae hf,
    (last_law he).quasiMeasurePreserving.ae hf] with p h₁ h₂
  exact congrArg₂ (fun a b : ℝ => (a-b)^2) h₁ h₂

end GaussianTilts.Paper.Prox
