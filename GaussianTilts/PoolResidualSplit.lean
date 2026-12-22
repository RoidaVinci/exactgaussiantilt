module

public import GaussianTilts.PoolResidualRotate

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Paper.Balanced.Wrapper

namespace Residual

variable {d : ℕ} {f : E d → ℝ} {q φ : ℝ → ℝ}

open Allocation (Slot iid)

def factor (s x : ℝ) := ENNReal.ofReal (exp (-(rate*s)*x))

def Dominates (s : ℝ) (ψ : ℝ → ℝ≥0∞) (B : ℝ≥0∞) :=
  ∀ a : ℝ, (∫⁻ t, ψ (a+t/√s) ∂seedLaw) ≤ B * factor s a

variable {s : ℝ} {ψ : ℝ → ℝ≥0∞} {B : ℝ≥0∞}

theorem join_factor (s a b z : ℝ) :
    factor (2*s) ((a+b)/2 + log (cosh z)) =
    factor s a * factor s b * ENNReal.ofReal (shape (rate*(2*s)) z) := by
  rw [factor,factor,factor,shape,← ENNReal.ofReal_mul (exp_pos _).le,
    ← exp_add,← ENNReal.ofReal_mul (exp_pos _).le,← exp_add]
  congr 2
  ring

theorem split (hs : 0 < s) (hm : Measurable ψ) (h : Dominates (2*s) ψ B)
    (a b : ℝ) :
    (∫⁻ x, ∫⁻ y, ψ (join (a+x/√s) (b+y/√s)) ∂seedLaw ∂seedLaw) ≤
      B * ENNReal.ofReal (bound (2*s)) * factor s a * factor s b := by
  have hm' : Measurable (Function.uncurry (fun x y => ψ (join (a+x/√s) (b+y/√s)))) :=
    hm.comp (join_m.comp ((measurable_const.add (measurable_fst.div_const _)).prodMk
      (measurable_const.add (measurable_snd.div_const _))))
  rw [rotate hm']
  simp_rw [split_join]
  let g := fun x => ENNReal.ofReal (shape (rate*(2*s)) ((a-b)/2+x/√(2*s)))
  have hg : Measurable g :=
    ((shape_m _).comp (measurable_const.add (measurable_id'.div_const _))).ennreal_ofReal
  calc
    _ ≤ ∫⁻ x, (B * factor s a * factor s b) * g x ∂seedLaw := by
      refine lintegral_mono fun x => ?_
      have he := h ((a+b)/2 + log (cosh ((a-b)/2+x/√(2*s))))
      rw [join_factor,← mul_assoc,← mul_assoc] at he
      exact he
    _ ≤ _ := by
      rw [lintegral_const_mul _ hg,mul_right_comm B _ (factor s a),
        mul_right_comm (B*factor s a) _ (factor s b)]
      exact mul_le_mul' le_rfl (shifted (by positivity : 0 < 2*s) _)

theorem split_conditional (hs : 0 < s) (hm : Measurable ψ)
    (h : Dominates (2*s) ψ B) (a : ℝ) :
    Dominates s (fun v => ∫⁻ x, ψ (join (a+x/√s) v) ∂seedLaw)
      (B * ENNReal.ofReal (bound (2*s)) * factor s a) := by
  intro b
  refine le_trans (le_of_eq (lintegral_lintegral_swap ?_)) (split hs hm h a b)
  exact (hm.comp (join_m.comp ((measurable_const.add (measurable_snd.div_const _)).prodMk
    (measurable_const.add (measurable_fst.div_const _))))).aemeasurable

theorem center_combine (n : ℕ) (hm : Measurable ψ) :
    (∫⁻ z, ψ (center (n+1) z) ∂iid seedLaw (n+1)) =
      ∫⁻ x, ∫⁻ y, ψ (join (center n x) (center n y)) ∂iid seedLaw n ∂iid seedLaw n := by
  have he (x y : Slot n → ℝ) :
      join (center n x) (center n y) = log ((avg n exp x + avg n exp y)/2) := by
    rw [join,center,center,exp_log (avg_pos n exp_pos _),exp_log (avg_pos n exp_pos _)]
  simp_rw [he]
  exact combine _ measurable_exp n (hm.comp measurable_log)

end Residual

end GaussianTilts.Paper.Balanced.Wrapper
