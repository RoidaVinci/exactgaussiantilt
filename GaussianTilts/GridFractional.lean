module

public import GaussianTilts.GridBits

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section

namespace GaussianTilts.Grid

/-! Fractional-bit complexity. The displayed upper bound uses natural
logarithms and a single constant depending only on the moment order
through the robust sampling tolerance. -/

variable {d : ℕ} {L c ε r : ℝ}

def size (d : ℕ) (L ε : ℝ) :=
  1 + Real.log d + Real.log (1+L) + Real.log (1/ε)

def bitConstant (c : ℝ) := 32 + 2*Real.log (coefficient c)

theorem bitConstant_pos (c : ℝ) : 0 < bitConstant c := by
  have h := Real.log_nonneg ((by norm_num : (1:ℝ) ≤ 4).trans (coefficient_ge c))
  unfold bitConstant
  positivity

theorem log_height (hd : 0 < d) (hL : 0 ≤ L) (hε : 0 < ε) (c : ℝ) :
    Real.log (height d L ε c) ≤ 10 + Real.log (coefficient c) + Real.log (1/ε) +
      4*Real.log d + 13*Real.log (1+L) := by
  have hd' : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have hc := coefficient_pos c
  have hb := publicBudget_nonneg L
  have h₁ : Real.log (1+d : ℝ) ≤ Real.log 2 + Real.log d := by
    rw [← Real.log_mul (by norm_num) (by positivity)]
    exact Real.log_le_log (by positivity) (by linarith)
  have h₂ : Real.log (1+publicBudget L) ≤ Real.log 2 + 2*Real.log (1+L) := by
    rw [show 2 * Real.log (1+L) = Real.log ((1+L)^2) by rw [Real.log_pow]; norm_num,
      ← Real.log_mul (by norm_num) (by positivity)]
    have hc : publicBudget L < L^2+1 := Nat.ceil_lt_add_one (sq_nonneg _)
    exact Real.log_le_log (by positivity) (by nlinarith)
  have h₃ : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  unfold height modulus padding
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_mul hc.ne' (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  push_cast
  linarith

theorem bits_le (hd : 0 < d) (hL : 0 ≤ L) (hε : 0 < ε) (hε' : ε ≤ 1) (c : ℝ) :
    (bits d L ε c : ℝ) ≤ bitConstant c * size d L ε := by
  have hl := Real.log_nonneg (height_ge d hL hε hε' c)
  have h₂ : 1/2 ≤ Real.log 2 := by
    linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)]
  have hd' : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have hc := Real.log_nonneg ((by norm_num : (1:ℝ) ≤ 4).trans (coefficient_ge c))
  have hx := Real.log_nonneg hd'
  have hy := Real.log_nonneg (le_add_of_nonneg_right hL : 1 ≤ 1+L)
  have hz := Real.log_nonneg ((one_le_div hε).mpr hε')
  refine (Nat.ceil_lt_add_one (div_nonneg hl (by linarith : 0 ≤ Real.log 2))).le.trans ?_
  refine (add_le_add_left (div_le_div_of_nonneg_left hl (by norm_num) h₂) _).trans ?_
  unfold bitConstant size
  nlinarith [log_height hd hL hε c,mul_nonneg hc hx,mul_nonneg hc hy,mul_nonneg hc hz]

theorem fractional_bits (h : RobustTheorem) (hr : 1 ≤ r) :
    ∃ K D : ℝ, 0 < K ∧ 0 < D ∧ ∀ {d : ℕ} {L ε : ℝ}, 0 < d → 0 ≤ L → 0 < ε → ε ≤ 1 →
      ∃ n : ℕ, (n:ℝ) ≤ K * size d L ε ∧
        ∀ {Y : Type*} [MeasurableSpace Y] {ρ : Space d → Y}, Measurable ρ →
          Rounded d (mesh n) (mesh n) L ε r (D * scale (publicBudget L)) ρ := by
  obtain ⟨c,D,hc,hD,hR⟩ := h r hr
  refine ⟨bitConstant c,D,bitConstant_pos c,hD,?_⟩
  intro d L ε hd hL hε hε'
  obtain ⟨hb,he⟩ := bit_conditions d hL hε hε' hc
  exact ⟨bits d L ε c,bits_le hd hL hε hε' c,
    fun hρ => (rounded hR hr (mesh_pos _) (mesh_pos _).le hL
      (publicBudget_ge L) hb hρ).mono he⟩

end GaussianTilts.Grid
