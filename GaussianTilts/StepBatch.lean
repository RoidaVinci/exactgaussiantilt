module

public import GaussianTilts.StepWeights
public import GaussianTilts.AllocArrays

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts

namespace Step
variable {d : ℕ} {n : ℝ} {g : Space d → ℝ}

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {m : ℕ}

abbrev Rest (d : ℕ) (Ω : Type*) (m : ℕ) := Fin m → Slot d Ω
abbrev Index (m : ℕ) := Option (Fin m)
abbrev Batch (d : ℕ) (Ω : Type*) (m : ℕ) := Index m → Slot d Ω

abbrev restLaw (d : ℕ) (μ : Measure Ω) (m : ℕ) :=
  Measure.pi (fun _ : Fin m => law d μ)
abbrev batchLaw (d : ℕ) (μ : Measure Ω) (m : ℕ) :=
  Measure.pi (fun _ : Index m => law d μ)

def attach (z : Slot d Ω) (t : Rest d Ω m) : Batch d Ω m := fun
  | none => z
  | some i => t i

omit [MeasurableSpace Ω] in
@[simp] theorem attach_first (z : Slot d Ω) (t : Rest d Ω m) :
    attach z t none = z := rfl
omit [MeasurableSpace Ω] in
@[simp] theorem attach_rest (z : Slot d Ω) (t : Rest d Ω m) (i : Fin m) :
    attach z t (some i) = t i := rfl

theorem attach_meas : Measurable (fun a : Slot d Ω × Rest d Ω m => attach a.1 a.2) := by
  refine Measurable.of_eval ?_
  intro i
  cases i with
  | none => exact measurable_fst
  | some i => exact (measurable_pi_apply i).comp measurable_snd

theorem attach_law (d : ℕ) (μ : Measure Ω) [IsProbabilityMeasure μ] (m : ℕ) :
    MeasurePreserving (fun a : Slot d Ω × Rest d Ω m => attach a.1 a.2)
      ((law d μ).prod (restLaw d μ m)) (batchLaw d μ m) := by
  let e := MeasurableEquiv.piOptionEquivProd (fun _ : Index m => Slot d Ω)
  have he : MeasurePreserving e.symm ((restLaw d μ m).prod (law d μ))
      (batchLaw d μ m) := ⟨e.symm.measurable, Measure.pi_map_piOptionEquivProd (fun _ => law d μ)⟩
  convert he.comp Measure.measurePreserving_swap using 1
  funext x i
  cases i <;> rfl

theorem first_law (d : ℕ) (μ : Measure Ω) [IsProbabilityMeasure μ] (m : ℕ) :
    MeasurePreserving (fun t : Batch d Ω m => t none) (batchLaw d μ m) (law d μ) :=
  measurePreserving_eval (fun _ => law d μ) none

def swap (i : Index m) (t : Batch d Ω m) := t ∘ Equiv.swap none i

theorem swap_law (d : ℕ) (μ : Measure Ω) [IsProbabilityMeasure μ] (i : Index m) :
    MeasurePreserving (swap (d := d) (Ω := Ω) i) (batchLaw d μ m) (batchLaw d μ m) :=
  Allocation.reindex (law d μ) (Equiv.swap none i)

theorem swap_meas (i : Index m) : Measurable (swap (d := d) (Ω := Ω) i) :=
  Measurable.of_eval (fun _ => measurable_pi_apply _)

namespace Sensor
variable (p : Sensor d Ω)

def denom (t : Batch d Ω m) := ∑ i, p.A (t i)
def avg (t : Batch d Ω m) := p.denom t / ((m:ℝ) + 1)
def R (t : Batch d Ω m) := p.A (t none) / p.avg t
def prob (i : Index m) (t : Batch d Ω m) := p.A (t i) / p.denom t

theorem denom_meas : Measurable (p.denom (m:=m)) :=
  Finset.measurable_fun_sum _ (fun i _ => p.A_meas.comp (measurable_pi_apply i))
theorem avg_meas : Measurable (p.avg (m:=m)) := p.denom_meas.div_const _
theorem R_meas : Measurable (p.R (m:=m)) :=
  (p.A_meas.comp (measurable_pi_apply none)).div p.avg_meas
theorem prob_meas (i : Index m) : Measurable (p.prob i) :=
  (p.A_meas.comp (measurable_pi_apply i)).div p.denom_meas

theorem avg_lower (t : Batch d Ω m) : Real.exp (-1) ≤ p.avg t := by
  apply (le_div_iff₀ (by positivity : 0 < (m:ℝ)+1)).mpr
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => p.A_lower (t i))
  simpa [denom,Index,mul_comm] using h

theorem avg_upper (t : Batch d Ω m) : p.avg t ≤ Real.exp 1 := by
  apply (div_le_iff₀ (by positivity : 0 < (m:ℝ)+1)).mpr
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => p.A_upper (t i))
  simpa [denom,Index,mul_comm] using h

theorem avg_pos (t : Batch d Ω m) : 0 < p.avg t :=
  lt_of_lt_of_le (Real.exp_pos _) (p.avg_lower t)

theorem denom_pos (t : Batch d Ω m) : 0 < p.denom t :=
  Finset.sum_pos (fun i _ => p.A_pos (t i)) Finset.univ_nonempty

theorem R_pos (t : Batch d Ω m) : 0 < p.R t := div_pos (p.A_pos _) (p.avg_pos t)
theorem prob_pos (i : Index m) (t : Batch d Ω m) : 0 < p.prob i t :=
  div_pos (p.A_pos _) (p.denom_pos t)

theorem R_lower (t : Batch d Ω m) : Real.exp (-2) ≤ p.R t := by
  rw [R,le_div_iff₀ (p.avg_pos t)]
  refine (mul_le_mul_of_nonneg_left (p.avg_upper t) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,show (-2:ℝ)+1= -1 by norm_num]
  exact p.A_lower _

theorem R_upper (t : Batch d Ω m) : p.R t ≤ Real.exp 2 := by
  rw [R,div_le_iff₀ (p.avg_pos t)]
  refine (p.A_upper _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_left (p.avg_lower t) (Real.exp_pos _).le))
  rw [← Real.exp_add,show (2:ℝ)+ -1=1 by norm_num]

theorem R_integrable (P : Measure (Batch d Ω m)) [IsFiniteMeasure P] :
    Integrable p.R P :=
  Integrable.of_bound p.R_meas.aestronglyMeasurable (Real.exp 2) (Eventually.of_forall fun t => by
    rw [Real.norm_eq_abs,abs_of_pos (p.R_pos _)]
    exact p.R_upper t)

theorem sum_prob (t : Batch d Ω m) : ∑ i, p.prob i t = 1 := by
  unfold prob
  rw [← Finset.sum_div]
  exact div_self (p.denom_pos t).ne'

theorem prob_swap (i : Index m) (t : Batch d Ω m) :
    p.prob none (swap i t) = p.prob i t := by
  have he : p.denom (swap i t) = p.denom t :=
    Equiv.sum_comp (Equiv.swap none i) (fun j => p.A (t j))
  rw [prob, he, prob]
  simp [swap]

theorem R_prob (t : Batch d Ω m) : p.R t = (m+1:ℝ) * p.prob none t := by
  rw [R,avg,prob,div_div_eq_mul_div,mul_div_assoc',mul_comm]

end Sensor
end Step
end GaussianTilts
