module

public import GaussianTilts.TransportExtensionEnergy

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section

namespace GaussianTilts.Transport

/-! Fatou's lemma on independent pairs yields L² membership before the
variance is used. This prevents a nonintegrable test from giving a
spurious zero via the real-valued integral. -/

namespace Cutoff

variable {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω}
  {u : Ω → ℝ} {v : ℕ → Ω → ℝ} {a : ℕ → ℝ} {b : ℝ}

theorem fatou (hu : Measurable u) (hp : ∀ x, 0 ≤ u x)
    (hv : ∀ n, Measurable (v n)) (hq : ∀ n x, 0 ≤ v n x)
    (hi : ∀ n, Integrable (v n) ρ)
    (hc : ∀ x, Tendsto (fun n => v n x) atTop (𝓝 (u x)))
    (h : ∀ n, (∫ x, v n x ∂ρ) ≤ a n) (ha : Tendsto a atTop (𝓝 b)) (hb : 0 ≤ b) :
    Integrable u ρ ∧ (∫ x, u x ∂ρ) ≤ b := by
  let V := fun n x => ENNReal.ofReal (v n x)
  have ht (x : Ω) : Tendsto (fun n => V n x) atTop (𝓝 (ENNReal.ofReal (u x))) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hc x)
  have h₁ (n : ℕ) : (∫⁻ x, V n x ∂ρ) ≤ ENNReal.ofReal (a n) := by
    unfold V
    rw [← ofReal_integral_eq_lintegral_ofReal (hi n) (Eventually.of_forall (hq n))]
    exact ENNReal.ofReal_mono (h n)
  have hl : (∫⁻ x, ENNReal.ofReal (u x) ∂ρ) ≤ ENNReal.ofReal b := by
    have ht' : Tendsto (fun n => ENNReal.ofReal (a n)) atTop (𝓝 (ENNReal.ofReal b)) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp ha
    simp_rw [← fun x => (ht x).liminf_eq]
    exact (lintegral_liminf_le (μ:=ρ) (f:=V) (u:=atTop) (fun n => (hv n).ennreal_ofReal)).trans
      ((liminf_le_liminf (Eventually.of_forall h₁)).trans_eq ht'.liminf_eq)
  have hi' : Integrable u ρ := ⟨hu.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (Eventually.of_forall hp)).mpr (hl.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hi',?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff hb,ofReal_integral_eq_lintegral_ofReal hi'
    (Eventually.of_forall hp)]
  exact hl

variable {d : ℕ} {g : Space d → ℝ} {x : Space d} {μ : Measure (Space d)} {n : ℕ}

def pairDiff (g : Space d → ℝ) (p : Space d × Space d) := g p.1 - g p.2
def pairSq (g : Space d → ℝ) (p : Space d × Space d) := pairDiff g p ^ 2

theorem pair_meas (hg : Measurable g) : Measurable (pairDiff g) :=
  (hg.comp measurable_fst).sub (hg.comp measurable_snd)

theorem pair_sq_meas (hg : Measurable g) : Measurable (pairSq g) :=
  (pair_meas hg).pow_const _

theorem pair_sq_pos (g : Space d → ℝ) (p : Space d × Space d) : 0 ≤ pairSq g p :=
  sq_nonneg _

variable [IsProbabilityMeasure μ]

theorem pair_sq_integrable (hg : MemLp g 2 μ) :
    Integrable (pairSq g) (μ.prod μ) :=
  ((hg.comp_fst μ).sub (hg.comp_snd μ)).integrable_sq

theorem pair_mean (hg : MemLp g 2 μ) :
    (∫ p, pairDiff g p ∂μ.prod μ) = 0 := by
  have hi := hg.integrable (by norm_num)
  rw [show pairDiff g = fun p : Space d × Space d => g p.1 - g p.2 from rfl,
    integral_sub (hi.comp_fst μ) (hi.comp_snd μ),
    integral_fun_fst g, integral_fun_snd g, sub_self]

theorem pair_integral (hg : MemLp g 2 μ) :
    (∫ p, pairSq g p ∂μ.prod μ) = 2 * Var[g; μ] := by
  have hv : Var[pairDiff g; μ.prod μ] = Var[g; μ] + Var[-g; μ] := by
    unfold pairDiff
    simpa only [sub_eq_add_neg,Pi.neg_apply] using variance_add_prod hg hg.neg
  have hm := ((hg.comp_fst μ).sub (hg.comp_snd μ)).aemeasurable
  rw [variance_neg,variance_eq_integral (X:=pairDiff g) hm,pair_mean hg] at hv
  simpa only [pairSq,sub_zero,two_mul] using hv

/-- A single integrable section suffices. No prior existence of the
mean or of the variance of g is assumed. -/
theorem memLp_of_pair (hg : Measurable g) (hi : Integrable (pairSq g) (μ.prod μ)) :
    MemLp g 2 μ := by
  obtain ⟨y,hy⟩ := hi.prod_left_ae.exists
  have h : MemLp (fun x => g x - g y) 2 μ :=
    (memLp_two_iff_integrable_sq (hg.sub_const _).aestronglyMeasurable).mpr hy
  simpa only [Pi.add_def,sub_add_cancel] using h.add (memLp_const (g y))

end Cutoff

end GaussianTilts.Transport
