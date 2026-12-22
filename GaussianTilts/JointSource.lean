module

public import GaussianTilts.JointMoment

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Joint

open Pilot Transport

variable {d : ℕ} {f : Space d → ℝ} {l L : ℝ}

/-- A single exact policy, valid for every standardized posterior. -/
structure Source (d : ℕ) (l : ℝ) where
  policy : Sampler d
  constant : ℝ
  nonneg : 0 ≤ constant
  exactOn : ExactOn policy 1 0 1 constant
  bound : ∀ g, IsObserved 1 0 g →
    (∫⁻ t, toll l (policy.count g t) ∂seedLaw) ≤ ENNReal.ofReal (exp 1)

theorem unit_input (hg : IsObserved 1 0 f) : IsInput 1 f := by
  obtain ⟨_,g,hg,he⟩ := hg
  have : f = g := funext (fun x => sub_eq_zero.mp (abs_nonpos_iff.mp (he x)))
  simpa only [this,sqrt_one] using (show IsInput (√1) g from hg)

theorem exists_source (hl : 0 < l) (P : Sampler d)
    (hp : ∀ g, IsInput 1 g → (∀ᵐ t ∂seedLaw, P.Terminates g t) ∧
      seedLaw.map (P.out g) = target g ∧ (∫⁻ t, toll l (P.count g t) ∂seedLaw) ≤ 2) :
    Nonempty (Source d l) := by
  have h₁ := scale_pos 1
  refine ⟨P,(l⁻¹*2)/scale 1,by positivity,?_,?_⟩
  · intro g hg
    obtain ⟨ht,he,hm⟩ := hp g (unit_input hg)
    refine ⟨ht,he,?_⟩
    rw [P.cost_one g hg.1,div_mul_cancel₀ _ h₁.ne',ENNReal.ofReal_mul (by positivity)]
    refine le_trans ?_ (mul_le_mul_right (hm.trans_eq (by norm_num : (2:ℝ≥0∞) =
      ENNReal.ofReal (2:ℝ))) (ENNReal.ofReal l⁻¹))
    have hm' : Measurable (fun t => toll l (P.count g t)) :=
      (measurable_of_countable (toll l)).comp (P.count_measurable hg.1)
    rw [← lintegral_const_mul _ hm']
    refine lintegral_mono fun t => ?_
    rw [toll,← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_natCast]
    refine ENNReal.ofReal_mono ?_
    rw [← div_eq_inv_mul,le_div_iff₀ hl,mul_comm]
    linarith [Real.add_one_le_exp (l * (P.count g t:ℝ))]
  · intro g hg
    refine (hp g (unit_input hg)).2.2.trans ?_
    have h : (2:ℝ) ≤ exp 1 := by linarith [Real.add_one_le_exp 1]
    simpa using ENNReal.ofReal_mono h

namespace Source
variable (S : Source d l) (hL : 1 ≤ L) (hf : IsObserved (L^2) 0 f)

theorem posterior_charge (x : Position d) (t : ℝ) :
    (posteriorExecution hL hf le_rfl S.nonneg S.exactOn).charge x t =
      S.policy.count (potential f L x.1 x.2) t := rfl

theorem posterior_moment :
    Moment (posteriorExecution hL hf le_rfl S.nonneg S.exactOn) l 1 := by
  intro x
  simp_rw [S.posterior_charge hL hf]
  exact S.bound _ (potential_observed hL hf x.1 x.2)

theorem transition_moment :
    Moment (transitionExecution hL hf le_rfl S.nonneg S.exactOn) l 1 := by
  have hm := (Moment.pure f l (freshObservation_m (d := d) L)).link
    ((S.posterior_moment hL hf).pre offsetPair_m)
  exact (hm.relax (zero_add _).le).mono (zero_add _).le

end Source

end GaussianTilts.Joint
