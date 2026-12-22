module

public import GaussianTilts.PilotExperiment

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Joint

open Pilot Transport

variable {d : ℕ} {X Y Z W : Type} [MeasurableSpace X] [MeasurableSpace Y]
  [MeasurableSpace Z] [MeasurableSpace W] {f : Space d → ℝ} {A B C D l : ℝ}
  {p : Randomized d X Y} {q : Randomized d (X × Y) Z}

def toll (l : ℝ) (n : ℕ) := ENNReal.ofReal (exp (l * (n:ℝ)))

theorem toll_add (l : ℝ) (m n : ℕ) : toll l (m+n) = toll l m * toll l n := by
  rw [toll, Nat.cast_add, mul_add, exp_add, ENNReal.ofReal_mul (exp_pos _).le]
  rfl

/-- A uniform exponential moment bound, conditional on every input to the program. -/
def Moment (U : Execution p f 1 C) (l B : ℝ) :=
  ∀ x, (∫⁻ t, toll l (U.charge x t) ∂seedLaw) ≤ ENNReal.ofReal (exp B)

namespace Moment
variable {U : Execution p f 1 C} {V : Execution q f 1 D}

theorem relax (hu : Moment U l A) (h : C ≤ D) : Moment (U.relax h) l A := hu

theorem pre (hu : Moment U l A) {g : W → X} (hg : Measurable g) : Moment (U.pre hg) l A :=
  fun x => hu (g x)

theorem map (hu : Moment U l A) {g : (X × ℝ) × Y → W} (hg : Measurable g) :
    Moment (U.map hg) l A := hu

theorem pure (f : Space d → ℝ) (l : ℝ) {g : X × ℝ → Y} (hg : Measurable g) :
    Moment (Execution.pure f le_rfl hg) l 0 := by
  intro x
  change (∫⁻ _ : ℝ, toll l 0 ∂seedLaw) ≤ _
  simp [toll]

theorem mono (hu : Moment U l A) (h : A ≤ B) : Moment U l B :=
  fun x => (hu x).trans (ENNReal.ofReal_mono (exp_le_exp.mpr h))

theorem link (hu : Moment U l A) (hv : Moment V l B) :
    Moment (U.link V le_rfl) l (A+B) := by
  intro x
  let F (z : ℝ × ℝ) := toll l (U.charge x z.1) * toll l (V.charge (x,U.value x z.1) z.2)
  have hm := measurable_of_countable (toll l)
  have hF : Measurable F :=
    (hm.comp ((U.charge_m _).comp measurable_fst)).mul (hm.comp (V.cost_m.comp
      ((measurable_const.prodMk ((U.value_m _).comp measurable_fst)).prodMk measurable_snd)))
  change (∫⁻ t, toll l (U.charge x (pairDecode t).1 +
    V.charge (x,U.value x (pairDecode t).1) (pairDecode t).2) ∂seedLaw) ≤ _
  simp_rw [toll_add]
  refine (pairDecode_law.lintegral_comp hF).trans_le ?_
  rw [pairSeed,lintegral_prod _ hF.aemeasurable,exp_add,ENNReal.ofReal_mul (exp_pos _).le]
  refine le_trans ?_ (mul_le_mul_left (hu x) (ENNReal.ofReal (exp B)))
  have hm₁ : Measurable (fun t => toll l (U.charge x t)) := hm.comp (U.charge_m x)
  rw [← lintegral_mul_const _ hm₁]
  refine lintegral_mono fun s => ?_
  unfold F
  have hm₂ : Measurable (fun t => toll l (V.charge (x,U.value x s) t)) := hm.comp (V.charge_m _)
  exact (lintegral_const_mul (toll l (U.charge x s)) hm₂).trans_le (mul_le_mul_right (hv _) _)

end Moment

end GaussianTilts.Joint
