module

public import GaussianTilts.LocalReverse
public import GaussianTilts.LocalExponential

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Local

/-! The conditional row law in Appendix D.3. One projected row is represented
as an independent standard vector scaled by √(m-1), after conditioning on
the velocity and signs. Joint independence of the projected rows is never used. -/

variable {m d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem mode_cancel (ε : Signs m) (i : Fin m) :
    (sign (ε i)*Real.sqrt m) * mode ε i = 1 := by
  have hm := i.pos
  have h : 0 < Real.sqrt m := by positivity
  rw [mode, mul_div_assoc', mul_right_comm, ← sq, sign_sq, one_mul, div_self h.ne']

def rowMode (ε : Signs m) (i j : Fin m) :=
  (if j = i then sign (ε i)*Real.sqrt m else 0) - mode ε j

def rowWeight (ε : Signs m) (i j : Fin m) := rowMode ε i j / Real.sqrt (m-1:ℝ)

theorem rowMode_sq (ε : Signs m) (i : Fin m) : ∑ j, rowMode ε i j ^2 = m - (1:ℝ) := by
  simp only [rowMode, sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, mode_unit i.pos,
    ite_pow, zero_pow (by decide : 2 ≠ 0), Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    mul_ite, ite_mul, mul_zero, zero_mul, mul_pow, sign_sq, Real.sq_sqrt (Nat.cast_nonneg m)]
  rw [mul_assoc 2, mode_cancel]
  ring

theorem rowWeight_unit (hm : 1 < m) (ε : Signs m) (i : Fin m) :
    ∑ j, rowWeight ε i j ^2 = 1 := by
  have h : 0 < (m:ℝ)-1 := by exact sub_pos.mpr (by exact_mod_cast hm)
  simp only [rowWeight, div_pow, Real.sq_sqrt h.le, ← Finset.sum_div, rowMode_sq, div_self h.ne']

theorem rowWeight_law (hm : 1 < m) (ε : Signs m) (i : Fin m) :
    MeasurePreserving (mix (rowWeight ε i)) (columnLaw d m) (gaussian d) :=
  mix_law (rowWeight_unit hm ε i)

theorem rowMode_mix (ε : Signs m) (i : Fin m) (G : Columns (Fin m) E) :
    mix (rowMode ε i) G = (sign (ε i)*Real.sqrt m) • G i - mix (mode ε) G := by
  simp [rowMode, mix, sub_smul, Finset.sum_sub_distrib, ite_smul]

theorem rowWeight_mix (hm : 1 < m) (ε : Signs m) (i : Fin m) (G : Columns (Fin m) E) :
    Real.sqrt (m-1:ℝ) • mix (rowWeight ε i) G = mix (rowMode ε i) G := by
  have h : 0 < (m:ℝ)-1 := sub_pos.mpr (by exact_mod_cast hm)
  simp only [mix, rowWeight, Finset.smul_sum, smul_smul, mul_div_cancel₀ _ (Real.sqrt_pos.mpr h).ne']

theorem scaled_row (hm : 1 < m) (ε : Signs m) (i : Fin m) (G : Columns (Fin m) E) (w : E) :
    (sign (ε i)*Real.sqrt m) • reconstruct (mode ε) G w i =
      w + Real.sqrt (m-1:ℝ) • mix (rowWeight ε i) G := by
  change (sign (ε i)*Real.sqrt m) • (G i - mode ε i • mix (mode ε) G + mode ε i • w) = _
  rw [rowWeight_mix hm, rowMode_mix, smul_add, smul_sub, smul_smul, smul_smul, mode_cancel,
    one_smul, one_smul, add_comm]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
theorem gaussian_neg : MeasurePreserving Neg.neg (stdGaussian E) (stdGaussian E) :=
  ⟨measurable_neg, stdGaussian_map (LinearIsometryEquiv.neg ℝ)⟩

theorem gaussian_symmetry (f : E → ℝ) :
    (∫ z, f (-z) ∂stdGaussian E) = ∫ z, f z ∂stdGaussian E :=
  gaussian_neg.integral_comp (Homeomorph.neg E).measurableEmbedding f

theorem odd_center {f : E → ℝ} (h : ∀ z, f (-z) = -f z) :
    (∫ z, f z ∂stdGaussian E) = 0 := by
  have he := gaussian_symmetry f
  simp_rw [h, integral_neg] at he
  linarith

end GaussianTilts.Local
