module

public import GaussianTilts.PathSegment

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section

namespace GaussianTilts.Path

/-! The Gaussian semigroup gives both the transition law and an exact
energy increment. The no-latent terminal step is included. -/
open Interpolation

variable {d : ℕ} {B s h n ξ : ℝ} {f f₀ : Space d → ℝ}

def stepAngle (B s h : ℝ) := Real.arccos (√(h/(B-s)))

namespace Segment
variable (H : Segment B s h n)
include H

theorem cos_angle :
    √(1-s/B) * Real.cos (stepAngle B s h) = √(h/B) := by
  have hp := H.bpos
  have hs := H.remaining
  have hd : 0 < B-s := sub_pos.mpr hs
  have hpos := H.pos
  have h₁ : 0 ≤ 1-s/B := sub_nonneg.mpr ((div_le_one hp).mpr hs.le)
  have h₂ : √(h/(B-s)) ≤ 1 := by
    refine (Real.sqrt_le_iff).mpr ⟨zero_le_one,?_⟩
    rw [one_pow,div_le_one hd]
    linarith [H.stop]
  rw [stepAngle, Real.cos_arccos (by linarith [Real.sqrt_nonneg (h/(B-s))]) h₂,
    ← Real.sqrt_mul h₁]
  congr 1
  field_simp

theorem sin_angle :
    √(1-s/B) * Real.sin (stepAngle B s h) = √(1-(s+h)/B) := by
  have hp := H.bpos
  have hs := H.remaining
  have hd : 0 < B-s := sub_pos.mpr hs
  have hpos := H.pos
  have h₁ : 0 ≤ 1-s/B := sub_nonneg.mpr ((div_le_one hp).mpr hs.le)
  rw [stepAngle, Real.sin_arccos, Real.sq_sqrt (by positivity), ← Real.sqrt_mul h₁]
  congr 1
  field_simp
  ring

theorem compose_shift (x w v : Space d) :
    shift B (s+h) (move B h x w) v = shift B s x (arc (stepAngle B s h) (w,v)) := by
  simp only [shift, move, arc, smul_add, smul_smul, H.cos_angle, H.sin_angle, add_assoc]

theorem transition (x : Space d) :
    ((gaussian d).prod (gaussian d)).map (fun z => shift B (s+h) (move B h x z.1) z.2) =
      (gaussian d).map (shift B s x) := by
  have hm : Measurable (shift B s x) := by unfold shift; fun_prop
  have hA := arc_law (d := d) (stepAngle B s h)
  conv_rhs => rw [← hA.map_eq, Measure.map_map hm hA.measurable]
  congr 1
  exact funext fun z => H.compose_shift _ _ _

theorem transition_integrable (hf : IsObserved B ξ f) (x : Space d) :
    Integrable (fun z : Space d × Space d => Real.exp (l f B s h x z.1 z.2))
      ((gaussian d).prod (gaussian d)) := by
  have hA := arc_law (d := d) (stepAngle B s h)
  have hI := hA.integrable_comp_of_integrable (H.before hf x).integrable_exp
  simp only [Function.comp_def, tail] at hI
  simp only [l, tail, H.compose_shift]
  exact hI

theorem partition_identity (hf : IsObserved B ξ f) (x : Space d) :
    (∫ w, Real.exp (F f B (s+h) (move B h x w)) ∂gaussian d) =
      Real.exp (F f B s x) := by
  have he (w : Space d) : Real.exp (F f B (s+h) (move B h x w)) =
      ∫ v, Real.exp (l f B s h x w v) ∂gaussian d :=
    Local.exp_energy (H.after hf x w).integrable_exp
  have hm : Measurable (shift B s x) := by unfold shift; fun_prop
  have hk : Measurable (fun z : Space d × Space d => shift B (s+h) (move B h x z.1) z.2) :=
    shift_m _ _ (move_m _ _ measurable_const measurable_fst) measurable_snd
  simp_rw [he]
  rw [← integral_prod _ (H.transition_integrable hf x)]
  have hx := congrArg (fun μ : Measure (Space d) => ∫ z, Real.exp (f z) ∂μ) (H.transition x)
  rw [integral_map hk.aemeasurable hf.1.exp.aestronglyMeasurable,
    integral_map hm.aemeasurable hf.1.exp.aestronglyMeasurable] at hx
  exact hx.trans (Local.exp_energy (H.before hf x).integrable_exp).symm

theorem normalized (hf : IsObserved B ξ f) (x : Space d) :
    (∫ w, Real.exp (g f B s h x w) ∂gaussian d) = 1 := by
  simp_rw [g, Real.exp_sub]
  rw [integral_div, H.partition_identity hf, div_self (Real.exp_pos _).ne']

theorem small (hf : IsObserved B ξ f) (hξ : ξ ≤ 1/n^2) (x : Space d) :
    Step.Small n (g f B s h x) := by
  obtain ⟨hm,u,hu,he⟩ := H.increment_observed hf x
  exact ⟨H.order,⟨hm,u,hu,fun w => (he w).trans ((mul_le_mul_of_nonneg_left hξ (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring))⟩,H.normalized hf x⟩

theorem latent_energy (hf : IsObserved B ξ f) (x : Space d) :
    Local.energy (gaussian d) (fun w => Local.energy (gaussian d) (l f B s h x w)) =
      F f B s x := by
  change Real.log (∫ w, Real.exp (F f B (s+h) (move B h x w)) ∂gaussian d) = _
  rw [H.partition_identity hf, Real.log_exp]

theorem latent_G (hf : IsObserved B ξ f) (x w : Space d) :
    Local.normalizedLog (gaussian d) (l f B s h x) (1/√n) w =
      √n * g f B s h x w := by
  rw [Local.normalizedLog, H.latent_energy hf]
  change g f B s h x w / (1/√n) = _
  rw [one_div, div_inv_eq_mul, mul_comm]

theorem terminal_eq (hend : s+h = B) (f : Space d → ℝ) (x w v : Space d) :
    l f B s h x w v = f (move B h x w) := by
  simp [l,tail,shift,hend,div_self H.bpos.ne']

theorem terminal_G (hf : IsObserved B ξ f) (hend : s+h = B) (x : Space d) :
    Local.normalizedLog (Measure.dirac ()) (terminal f B h x) 1 = g f B s h x := by
  have he (w : Space d) :
      Local.energy (Measure.dirac ()) (terminal f B h x w) = Local.energy (gaussian d) (l f B s h x w) := by
    simp [Local.energy, Local.partition,terminal,H.terminal_eq hend]
  funext w
  simp only [Local.normalizedLog,he,H.latent_energy hf,div_one]
  rfl

theorem terminal_regular (hf : IsObserved B ξ f) (x : Space d) :
    ∃ l₀, Local.Regular (Measure.dirac ()) (terminal f B h x) l₀ 1 ξ := by
  obtain ⟨hm,f₀,h₀,he⟩ := hf
  refine ⟨terminal f₀ B h x,zero_lt_one,le_rfl,(abs_nonneg _).trans (he 0),
    hm.comp (move_m B h measurable_const measurable_fst),
    h₀.measurable.comp (move_m B h measurable_const measurable_fst),?_,
    fun _ _ => he _,fun u => integrable_const (Real.exp (f (move B h x u)))⟩
  intro _
  apply LipschitzWith.of_dist_le_mul
  intro w z
  have hh := LipschitzWith.dist_le_mul h₀ (move B h x w) (move B h x z)
  rw [Real.coe_toNNReal _ (Real.sqrt_nonneg _)] at hh
  refine (hh.trans (H.move_dist x w z)).trans (mul_le_mul_of_nonneg_right ?_ dist_nonneg)
  rw [Real.toNNReal_one, NNReal.coe_one]
  exact (Real.sqrt_le_iff).mpr ⟨zero_le_one,by
    rw [one_pow]
    exact (div_le_one H.npos).mpr H.order⟩

end Segment
end GaussianTilts.Path
