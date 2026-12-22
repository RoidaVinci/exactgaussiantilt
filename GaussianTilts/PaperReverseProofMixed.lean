module

public import GaussianTilts.PaperReverseProofFailure

@[expose] public section

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal
noncomputable section
namespace GaussianTilts.Paper
namespace Reverse

variable {d m : ℕ} {U Ω : Type} [MeasurableSpace U] [MeasurableSpace Ω]

variable {p : Slot d → ℝ × ℝ} {F : E d × U → Ω} {s : E d × Ω → ℝ}
  {μ : Measure U} {Q : Measure (Unit ⊕ (E d × Ω))} {K : ℝ}

/-- Combining branch densities is pointwise before the records or
pilot outputs are integrated out. -/
theorem combine {K κ u v : ℝ} (hK : 0 < K) (hk : 0 < κ) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (b : ℝ≥0∞) :
    (ENNReal.ofReal (1+κ*K))⁻¹ *
      (ENNReal.ofReal u * b + ENNReal.ofReal (κ*K) * (ENNReal.ofReal (v/K) * b)) =
      ENNReal.ofReal ((u + κ*v)/(1+κ*K)) * b := by
  have he : ENNReal.ofReal (κ*K) * ENNReal.ofReal (v/K) = ENNReal.ofReal (κ*v) := by
    rw [← ENNReal.ofReal_mul (mul_pos hk hK).le,mul_assoc,mul_div_cancel₀ _ hK.ne']
  rw [← mul_assoc (ENNReal.ofReal (κ*K)),he,← add_mul,
    ← ENNReal.ofReal_add hu (mul_nonneg hk.le hv),← mul_assoc,
    ENNReal.ofReal_div_of_pos (by positivity),ENNReal.div_eq_inv_mul]

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure Q]

theorem mixed (hp : Measurable p) (hF : Measurable F) (hs : Measurable s)
    (h₀ : ∀ z, 0 ≤ s z) (hK : 1 ≤ K) (hQ : LocalLaw μ F s K Q) (m : ℕ) (n : ℝ) :
    Mixed p μ F s K Q m n := by
  have hK' := zero_lt_one.trans_le hK
  refine ⟨inferInstance, inferInstance, finite_extra hp hF hs h₀ hK' hQ m, ?_⟩
  intro ψ hψ
  let κ := Real.exp (-√n/2)
  have hk : 0 < κ := Real.exp_pos _
  have ht : (ENNReal.ofReal (1 + κ*K))⁻¹ ≠ ∞ :=
    ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hi : Measurable (fun z => ψ (.inr z)) := hψ.comp measurable_inr
  have hg : Measurable (fun z : Stored d m Ω => ENNReal.ofReal (R z.1) * ψ (.inr z)) :=
    (R_m.comp measurable_fst).ennreal_ofReal.mul hi
  rw [central_law hp hF hψ,separate _ hψ,rare_law hp hF hs hQ hi,
    mul_add (ENNReal.ofReal (κ*K)),← add_assoc,mul_add]
  apply congrArg₂ (· + ·)
  · rw [← lintegral_const_mul' (ENNReal.ofReal (κ*K)) _ ENNReal.ofReal_ne_top,
      ← lintegral_add_left hg,← lintegral_const_mul' _ _ ht]
    exact lintegral_congr fun z => combine hK' hk (R_pos _).le (extra_nonneg h₀ z) _
  · rw [← missing hp hF hs h₀ hK' hQ m]
    have ht' (a : ℝ) : κ / (1 + κ*K) * (K*a) = (κ*K)*a / (1 + κ*K) := by ring
    rw [ht',ENNReal.ofReal_div_of_pos (by positivity),ENNReal.div_eq_inv_mul,
      ENNReal.ofReal_mul (mul_pos hk hK').le,ofReal_measureReal]
    simp only [mul_assoc]
    rfl

end Reverse
end GaussianTilts.Paper
