module

public import GaussianTilts.UnitRecord

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section

namespace GaussianTilts.UnitSampler

/-! Allocation of the positive and negative unit records. A single
two-query difference computes the target, independently of both unknown
partition functions. Jensen gives a dimension-free lower bound on its mass. -/

open Allocation GaussianTilts.Path

variable {d : ℕ} {B ξ r C L : ℝ} {f : Space d → ℝ}

theorem observed_integrable (hf : IsObserved B ξ f) : Integrable f (gaussian d) := by
  obtain ⟨hm,g,hg,hc⟩ := hf
  have hi : Integrable (f-g) (gaussian d) :=
    Integrable.of_bound (hm.sub hg.measurable).aestronglyMeasurable ξ
      (Eventually.of_forall fun x => by simpa using hc x)
  exact sub_add_cancel f g ▸ hi.add hg.integrable

theorem lower (hf : IsObserved B ξ f) : 0 ≤ logZ f + logZ (-f) := by
  have hi := observed_integrable hf
  have h₁ : (∫ x, f x ∂gaussian d) ≤ logZ f :=
    Local.mean_le_log_moment hi hf.integrable_exp
  have h₂ : (∫ x, (-f) x ∂gaussian d) ≤ logZ (-f) :=
    Local.mean_le_log_moment hi.neg (neg_observed hf).integrable_exp
  rw [show (∫ x, (-f) x ∂gaussian d) = -(∫ x, f x ∂gaussian d) from integral_neg f] at h₂
  linarith

theorem upper (hf : IsObserved B ξ f) (hB : B ≤ 1) (hξ : ξ ≤ 1) :
    logZ f + logZ (-f) ≤ 3 := by
  obtain ⟨g,hg,hc⟩ := hf.2
  have hg' := hg.mono (show √B ≤ 1 from Real.sqrt_le_one.mpr hB)
  have hn : IsInput 1 (-g) := LipschitzWith.neg hg'
  have h₁ := Pilot.logZ_mono_add hf.integrable_exp hg'.integrable_exp
    (fun x => (abs_le.mp (hc x)).2)
  have h₂ := Pilot.logZ_mono_add (neg_observed hf).integrable_exp hn.integrable_exp
    (c := ξ) (fun x => by simp only [Pi.neg_apply]; linarith [(abs_le.mp (hc x)).1])
  have h₃ := Pilot.logZ_upper le_rfl hg'
  have h₄ := Pilot.logZ_upper le_rfl hn
  rw [show (∫ x, (-g) x ∂gaussian d) = -(∫ x, g x ∂gaussian d) from integral_neg g] at h₄
  linarith

def unitCost (r L C : ℝ) :=
  costConstant r (pairCap L 3) 1 * (1 + (C+C) + pairCharge L 3 C)

theorem unitCost_pos (hr : 1 ≤ r) (L : ℝ) (hC : 0 ≤ C) : 0 < unitCost r L C :=
  mul_pos (costConstant_pos hr (pairCap_pos _ _) zero_lt_one)
    (add_pos_of_pos_of_nonneg (by positivity) (pairCharge_nonneg _ _ hC))

theorem unit_paired (h : Paired d B ξ r L C 3) (hB : B ≤ 1) (hξ : ξ ≤ 1)
    (hr : 1 ≤ r) (hC : 0 ≤ C) :
    ∃ P : Sampler d, ∀ f, IsObserved B ξ f →
      (∀ᵐ t ∂seedLaw, P.Terminates f t) ∧ seedLaw.map (P.out f) = target f ∧
      P.cost r f ≤ ENNReal.ofReal (unitCost r L C) := by
  obtain ⟨Z,U,V,_,_,_,_,_,_,_,P,μ,ν,_,_,_,e,D,he,hD⟩ := h
  refine ⟨D.projected ν μ r e he,?_⟩
  intro f hf
  obtain ⟨M,hm,hR,hK,hG,hN,hE,hU,hV⟩ := hD f hf
  have hL : M.LogLower P μ :=
    hG.lower (fun z => by linarith [upper hf hB hξ])
  have hz : 1 ≤ M.normalizer P := hN.symm ▸ Real.one_le_exp (lower hf)
  exact hm.projected hf.1 hR hL hr hK zero_lt_one hz he hE (add_nonneg hC hC)
    (pairCharge_nonneg _ _ hC) hU hV

def constant (r : ℝ) := unitCost r loss (budget r)

theorem constant_pos (hr : 1 ≤ r) : 0 < constant r :=
  unitCost_pos hr _ (budget_nonneg _)

theorem unit_of_compiler (compiler : Local.Compiler (Space d) Unit d Unit Unit)
    (hr : 1 ≤ r) (hB : 0 ≤ B) (hB' : B ≤ 1) (hξ : 0 ≤ ξ) (hξ' : ξ ≤ 1)
    (ht : ξ ≤ Local.tol d 1) : ∃ P : Sampler d, ExactOn P B ξ r (constant r) := by
  have H := full compiler hB' hξ ht hr
  have hp := H.paired hr loss_ge (budget_nonneg r) (by norm_num : (0:ℝ) ≤ 3)
  obtain ⟨p,hp⟩ := unit_paired hp hB' hξ' hr (budget_nonneg r)
  refine ⟨p,fun f hf => ?_⟩
  obtain ⟨ht,he,hc⟩ := hp f hf
  have hs : 1 ≤ scale B :=
    one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (Real.sqrt_nonneg _))
      (Real.one_le_exp (by positivity))
  exact ⟨ht,he,hc.trans (ENNReal.ofReal_mono
    (le_mul_of_one_le_right (constant_pos hr).le hs))⟩

end GaussianTilts.UnitSampler
