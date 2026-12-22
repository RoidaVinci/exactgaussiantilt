module

public import GaussianTilts.OrientationMeasurable

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Allocation.SignDP

/-! The product law of the uniform seeds and the exact output distribution.
The one-step identity separates the head test from the fresh tail. Its
successive applications cancel all intermediate normalizing factors. -/

variable {l p : ℕ}

theorem split_tape (l : ℕ) :
    MeasurePreserving (fun t : Tape (l+1) => (t 0, Fin.tail t)) (uniforms (l+1))
      (unitUniform.prod (uniforms l)) := by
  have h := measurePreserving_piFinSuccAbove (fun _ : Fin (l+1) => unitUniform) 0
  convert h using 1
  funext t
  simp only [MeasurableEquiv.piFinSuccAbove_apply,Fin.insertNthEquiv,
    Equiv.coe_fn_symm_mk,Fin.zero_succAbove]
  rfl

theorem transition (m : ℕ) (hp : Even p) (d : Coeff (l+1)) (u : ℝ) (σ : Signs (l+1)) :
    (uniforms (l+1)).real {t | (sample m p d u t).1 = σ} =
      chance m (table p (Fin.tail d) 0) u (d 0) (σ 0) *
        (uniforms l).real {t | (sample m p (Fin.tail d) (u+sign (σ 0)*d 0) t).1 =
          Fin.tail σ} := by
  let a := {v : ℝ | nextSign m p d u v = σ 0}
  let b := {s : Tape l | (sample m p (Fin.tail d) (u+sign (σ 0)*d 0) s).1 = Fin.tail σ}
  have ha : MeasurableSet a :=
    (show Measurable (nextSign m p d u) from
      choose_measurable.comp (measurable_const.prodMk measurable_id))
      (measurableSet_singleton (σ 0))
  have hb : MeasurableSet b := (signs_meas _ _ _ _) (measurableSet_singleton (Fin.tail σ))
  have he : {t | (sample m p d u t).1 = σ} =
      (fun t : Tape (l+1) => (t 0, Fin.tail t)) ⁻¹' (a ×ˢ b) := by
    ext t
    exact sample_eq_iff m p d u t σ
  have hA : unitUniform.real a = chance m (table p (Fin.tail d) 0) u (d 0) (σ 0) :=
    choose_law m hp (Fin.tail d) _ _ _
  rw [he,(split_tape l).measureReal_preimage (ha.prod hb).nullMeasurableSet,
    measureReal_prod_prod,hA]

/-- The actual draw from any prefix has likelihood equal to the final
numerator divided by its uniform average over the remaining l signs. -/
theorem sample_probability (m : ℕ) (hp : Even p) (d : Coeff l) (u : ℝ) (σ : Signs l) :
    (uniforms l).real {t | (sample m p d u t).1 = σ} =
      numerator m p (u+signSum d σ) / (2^l * value m (table p d 0) u) := by
  induction l generalizing u with
  | zero =>
    have he : {t | (sample m p d u t).1 = σ} = Set.univ :=
      Set.eq_univ_of_forall fun _ => Subsingleton.elim _ _
    rw [he,probReal_univ,value_empty]
    simp only [signSum,Finset.univ_eq_empty,Finset.sum_empty,add_zero,pow_zero,one_mul]
    exact (div_self (numerator_pos m hp u).ne').symm
  | succ l ih =>
    rw [transition m hp,ih,chance_identity,signs_split d σ,← add_assoc u]
    have h₁ := value_pos m hp d u
    have h₂ := value_pos m hp (Fin.tail d) (u+sign (σ 0)*d 0)
    rw [pow_succ]
    field_simp

/-- The public version uses the original vector length as width, starts
at zero, and computes its normalizer solely from the first table row. -/
def draw (p : ℕ) (d : Coeff l) (t : Tape l) := sample l p d 0 t

def density (p : ℕ) (d : Coeff l) (σ : Signs l) :=
  numerator l p (signSum d σ) / start l (table p d 0)

def report (p : ℕ) (d : Coeff l) (t : Tape l) :=
  let T := table p d
  let a := run l d T 0 t
  (a.1, ((|a.2/width l|)^p + ((width l)^(p/2))⁻¹) / start l (T 0))

theorem report_eq (hp : Even p) (d : Coeff l) (t : Tape l) :
    report p d t = ((draw p d t).1,density p d (draw p d t).1) := by
  change ((sample l p d 0 t).1,
    (|(sample l p d 0 t).2/width l|^p + ((width l)^(p/2))⁻¹) / start l (table p d 0)) = _
  rw [sample_prefix,zero_add,hp.pow_abs]
  rfl

theorem draw_probability (hp : Even p) (d : Coeff l) (σ : Signs l) :
    (uniforms l).real {t | (draw p d t).1 = σ} = density p d σ / 2^l := by
  unfold draw
  rw [sample_probability l hp,density,start_eq,zero_add,div_div,mul_comm ((2:ℝ)^l)]

theorem report_probability (hp : Even p) (d : Coeff l) (σ : Signs l) :
    (uniforms l).real {t | (report p d t).1 = σ} = density p d σ / 2^l := by
  simp_rw [report_eq hp]
  exact draw_probability hp d σ

end GaussianTilts.Allocation.SignDP
