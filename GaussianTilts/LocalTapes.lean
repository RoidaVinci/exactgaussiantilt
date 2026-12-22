module

public import GaussianTilts.LocalForward

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Local

/-! The reverse tape and its probability law. All component laws are
independent of the oracle and of the external parameter. -/

open scoped GaussianTilts.Program

variable {d i m : ℕ} {T : Type*} [MeasurableSpace T] {μ : Measure T}

abbrev SignTape (m : ℕ) := Bool × Signs m × (Fin m → ℝ)
abbrev TailTape (d : ℕ) (T : Type*) := T × ℝ × Tests d
abbrev BranchTape (d i : ℕ) (T : Type*) :=
  ℕ × Space d × T × MatrixSample d (rows i) × SignTape (rows i) × TailTape d T
abbrev ReverseTape (d : ℕ) (T : Type*) :=
  Pair d ⊕ (Σ i : ℕ, BranchTape d i T)

abbrev uniforms (m : ℕ) := Measure.pi fun _ : Fin m => unitLaw
abbrev signLaw (m : ℕ) := fairBit.prod ((fair m).prod (uniforms m))
abbrev tailLaw (d : ℕ) (μ : Measure T) := μ.prod (unitLaw.prod (testsLaw d))
abbrev branchLaw (d i : ℕ) (μ : Measure T) :=
  (intervalLaw d i).prod ((gaussian d).prod (μ.prod
    ((columnLaw d (rows i)).prod ((signLaw (rows i)).prod (tailLaw d μ)))))

def enter (d i : ℕ) (t : BranchTape d i T) : ReverseTape d T := .inr ⟨i,t⟩
def weight (i : ℕ) := 2*Real.exp 2*coeff i
def mass (d : ℕ) := 1 + 2*Real.exp 2 * ∑ i ∈ Finset.range (lastLevel d+1), coeff i

def reverseLaw (d : ℕ) (μ : Measure T) : Measure (ReverseTape d T) :=
  (ENNReal.ofReal (mass d))⁻¹ • ((broadLaw d).map Sum.inl +
    ∑ i ∈ Finset.range (lastLevel d+1),
      ENNReal.ofReal (weight i) • (branchLaw d i μ).map (enter d i))

theorem weight_pos (i : ℕ) : 0 < weight i := mul_pos (by positivity) (coeff_pos _)

theorem mass_sum (d : ℕ) : mass d = 1 + ∑ i ∈ Finset.range (lastLevel d+1), weight i := by
  rw [mass, Finset.mul_sum]
  rfl

theorem mass_ge (d : ℕ) : 1 ≤ mass d :=
  le_add_of_nonneg_right (mul_nonneg (by positivity) (Finset.sum_nonneg
    (fun _ _ => (coeff_pos _).le)))

theorem mass_pos (d : ℕ) : 0 < mass d := lt_of_lt_of_le zero_lt_one (mass_ge d)

theorem mass_le (d : ℕ) : mass d ≤ reverseCap :=
  add_le_add le_rfl (mul_le_mul_of_nonneg_left (coeff_summable.sum_le_tsum _
    (fun _ _ => (coeff_pos _).le)) (by positivity))

theorem mass_enn (d : ℕ) :
    ENNReal.ofReal (mass d) =
      1 + ∑ i ∈ Finset.range (lastLevel d+1), ENNReal.ofReal (weight i) := by
  rw [mass_sum, ENNReal.ofReal_add zero_le_one
    (Finset.sum_nonneg (fun _ _ => (weight_pos _).le)),
    ENNReal.ofReal_one, ENNReal.ofReal_sum_of_nonneg (fun _ _ => (weight_pos _).le)]

@[fun_prop] theorem enter_measurable (d i : ℕ) : Measurable (enter (T := T) d i) := by
  have h : Measurable (Sigma.mk (β := fun i => BranchTape d i T) i) := by
    intro s hs
    exact MeasurableSpace.measurableSet_iInf.mp hs i
  exact measurable_inr.comp h

theorem reverse_lintegral (d : ℕ) (μ : Measure T)
    {f : ReverseTape d T → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ t, f t ∂reverseLaw d μ) = (ENNReal.ofReal (mass d))⁻¹ *
      ((∫⁻ p, f (.inl p) ∂broadLaw d) +
        ∑ i ∈ Finset.range (lastLevel d+1),
          ENNReal.ofReal (weight i) * ∫⁻ t, f (enter d i t) ∂branchLaw d i μ) := by
  rw [reverseLaw, lintegral_smul_measure, smul_eq_mul, lintegral_add_measure,
    lintegral_finsetSum_measure, lintegral_map hf measurable_inl]
  simp_rw [lintegral_smul_measure, smul_eq_mul, lintegral_map hf (enter_measurable _ _)]

instance reverse_probability (d : ℕ) (μ : Measure T) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (reverseLaw d μ) := by
  constructor
  have he := reverse_lintegral d μ (f := fun _ => 1) measurable_const
  simp only [lintegral_const, one_mul, measure_univ, mul_one, ← mass_enn] at he
  exact he.trans (ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (mass_pos d)).ne'
    ENNReal.ofReal_ne_top)

set_option synthInstance.maxSize 2048 in
theorem forward_standard [StandardBorelSpace T] :
    StandardBorelSpace (ForwardTape d T) := by infer_instance

set_option synthInstance.maxSize 2048 in
theorem reverse_standard [StandardBorelSpace T] :
    StandardBorelSpace (ReverseTape d T) := by infer_instance

end GaussianTilts.Local
