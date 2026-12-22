module

public import GaussianTilts.Concentration
public import GaussianTilts.PilotRelaxation

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section

namespace GaussianTilts.Pilot

/-! Gaussian initialization, including the fixed additive perturbation. -/

variable {d : ℕ} {L ξ : ℝ} {f g : Space d → ℝ}

def initialWidth (L : ℝ) := L^2 / 2 + 16 * L
def initialCenter (L value : ℝ) := value + L^2 / 4

theorem initialWidth_pos (hL : 1 ≤ L) : 0 < initialWidth L := by
  have : 0 < L := by linarith
  unfold initialWidth
  positivity

theorem initialWidth_le (hL : 1 ≤ L) : initialWidth L ≤ 17 * L^2 := by
  unfold initialWidth
  nlinarith

theorem logZ_mono_add {c : ℝ}
    (hf : Integrable (fun x => Real.exp (f x)) (gaussian d))
    (hg : Integrable (fun x => Real.exp (g x)) (gaussian d))
    (hle : ∀ x, f x - g x ≤ c) :
    logZ f ≤ c + logZ g := by
  have h := exp_integral_le hf hg hle Set.univ
  rw [setIntegral_univ, setIntegral_univ] at h
  rw [logZ, logZ, Real.log_le_iff_le_exp (integral_exp_pos hf), Real.exp_add,
    Real.exp_log (integral_exp_pos hg)]
  exact h

theorem logZ_lower (hf : IsInput L f) : (∫ x, f x ∂gaussian d) ≤ logZ f := by
  let m := ∫ x, f x ∂gaussian d
  have h : 1 ≤ (∫ x, Real.exp (f x) ∂gaussian d) / Real.exp m := by
    rw [← integral_div]
    have h1 : Integrable (fun x => f x - m) (gaussian d) :=
      hf.integrable.sub (integrable_const _)
    have he : (∫ x, f x - m + 1 ∂gaussian d) = 1 := by
      rw [integral_add h1 (integrable_const _), integral_sub hf.integrable (integrable_const _)]
      simp [m]
    rw [← he]
    exact integral_mono (h1.add (integrable_const _)) (hf.integrable_exp.div_const _)
      (fun x => by dsimp; rw [← Real.exp_sub]; exact Real.add_one_le_exp _)
  rw [one_le_div (Real.exp_pos _)] at h
  exact (Real.le_log_iff_exp_le (integral_exp_pos hf.integrable_exp)).mpr h

theorem logZ_upper (hL : 1 ≤ L) (hf : IsInput L f) :
    logZ f ≤ (∫ x, f x ∂gaussian d) + L^2 / 2 := by
  simpa [logZ, cgf, mgf] using gaussian_cgf_upper (by linarith) hf 1

theorem two_exp_neg : 2 * Real.exp (-18) ≤ 1 / 100 := by
  have h : (7:ℝ)^3 ≤ Real.exp 18 := by
    rw [show (18:ℝ) = (3:ℕ) * (6:ℝ) from by norm_num, Real.exp_natCast_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 6]) _
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  linarith

theorem gaussian_initial_tail (hL : 1 ≤ L) (hf : IsInput L f) :
    (gaussian d).real {x | 6*L < |f x - ∫ z, f z ∂gaussian d|} ≤ 1 / 100 := by
  have hp : 0 < L := by linarith
  have hs := gaussian_subgaussian hp.le hf
  have h1 := hs.measure_ge_le (show 0 ≤ 6*L by positivity)
  have h2 := hs.neg.measure_ge_le (show 0 ≤ 6*L by positivity)
  have he : -(6*L)^2 / (2 * (((L^2).toNNReal):ℝ)) = -18 := by
    rw [Real.coe_toNNReal _ (sq_nonneg _)]
    field_simp
    ring
  rw [he] at h1 h2
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    ((add_le_add h1 h2).trans (by rw [← two_mul]; exact two_exp_neg)))
  intro x hx
  simp only [mem_ofPred_eq, mem_union, Pi.neg_apply] at hx ⊢
  rcases lt_abs.mp hx with h|h
  · exact Or.inl h.le
  · exact Or.inr (by linarith)

theorem initial_bracket (hL : 1 ≤ L) (hξ : ξ ≤ 1) (hf : IsObserved (L^2) ξ f) :
    (gaussian d).real {x | initialWidth L / 2 < |logZ f - initialCenter L (f x)|} ≤
      1 / 100 := by
  have hi := hf.integrable_exp
  obtain ⟨_,g,hg,hclose⟩ := hf
  rw [Real.sqrt_sq (by linarith : 0 ≤ L)] at hg
  have h1 := logZ_mono_add hi hg.integrable_exp (fun x => (abs_le.mp (hclose x)).2)
  have h2 := logZ_mono_add hg.integrable_exp hi (c := ξ) (fun x =>
    by linarith [(abs_le.mp (hclose x)).1])
  refine (measureReal_mono ?_).trans (gaussian_initial_tail hL hg)
  intro x hx
  simp only [mem_ofPred_eq, initialWidth, initialCenter] at hx ⊢
  by_contra! h
  refine (not_le.mpr hx) (abs_le.mpr ?_)
  obtain ⟨hl,hu⟩ := abs_le.mp h
  obtain ⟨hl',hu'⟩ := abs_le.mp (hclose x)
  constructor <;> linarith [logZ_lower hg, logZ_upper hL hg]

end GaussianTilts.Pilot
