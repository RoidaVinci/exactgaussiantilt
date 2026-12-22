module

public import GaussianTilts.Poincare

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts

variable {d : ℕ} {H : Space d → ℝ} {L : ℝ}

theorem IsInput.const_mul (h : IsInput L H) (c : ℝ) :
    IsInput (|c| * |L|) (fun x => c * H x) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.dist_eq, ← mul_sub, abs_mul, ← Real.dist_eq, Real.coe_toNNReal _ (by positivity),
    mul_assoc]
  refine mul_le_mul_of_nonneg_left ((LipschitzWith.dist_le_mul h _ _).trans ?_) (abs_nonneg _)
  exact mul_le_mul_of_nonneg_right (by rw [Real.coe_toNNReal']; exact max_le (le_abs_self _) (abs_nonneg _))
    dist_nonneg

theorem IsInput.exp_interior (h : IsInput L H) (s : ℝ) :
    s ∈ interior (integrableExpSet H (gaussian d)) := by
  have he : integrableExpSet H (gaussian d) = Set.univ := by
    ext c
    exact iff_of_true (h.const_mul c).integrable_exp (Set.mem_univ _)
  rw [he, interior_univ]
  trivial

theorem IsInput.mul_exp_integrable (h : IsInput L H) (s : ℝ) :
    Integrable (fun x => Real.exp (s * H x) * H x) (gaussian d) := by
  simpa only [pow_one, mul_comm (H _)] using
    integrable_pow_mul_exp_of_mem_interior_integrableExpSet (h.exp_interior s) 1

theorem IsInput.integrable (h : IsInput L H) : Integrable H (gaussian d) := by
  simpa using h.mul_exp_integrable 0

namespace Interpolation
def clipTest (h : IsInput L H) (n : ℕ) : Test d where
  f x := min (max (H x) (-↑n)) ↑n
  K := L.toNNReal
  A := n
  lip := (LipschitzWith.max_const h _).min_const _
  bound x := abs_le.mpr ⟨le_min (le_max_right _ _) (by linarith), min_le_right _ _⟩

variable (h : IsInput L H)

theorem clip_le (n : ℕ) (x : Space d) : |clipTest h n x| ≤ |H x| := by
  change |min (max (H x) (-↑n)) ↑n| ≤ _
  rw [abs_le]
  exact ⟨le_min ((neg_abs_le _).trans (le_max_left _ _))
    (by have : 0 ≤ |H x| := abs_nonneg _; linarith),
    min_le_of_left_le (max_le (le_abs_self _) (by have := abs_nonneg (H x); linarith))⟩

theorem clip_exp_le (s : ℝ) (n : ℕ) (x : Space d) :
    Real.exp (s * clipTest h n x) ≤ 1 + Real.exp (s*H x) := by
  suffices h₁ : s * clipTest h n x ≤ 0 ∨ s * clipTest h n x ≤ s*H x by
    rcases h₁ with h₁|h₁
    · exact (Real.exp_le_one_iff.mpr h₁).trans (le_add_of_nonneg_right (Real.exp_pos _).le)
    · exact (Real.exp_le_exp.mpr h₁).trans (le_add_of_nonneg_left zero_le_one)
  change s * min (max (H x) (-↑n)) ↑n ≤ 0 ∨ s * min (max (H x) (-↑n)) ↑n ≤ _
  rcases le_total s 0 with hs|hs <;> rcases le_total (H x) 0 with hx|hx
  · right
    exact mul_le_mul_of_nonpos_left (le_min (le_max_left ..) (by linarith)) hs
  · left
    exact mul_nonpos_of_nonpos_of_nonneg hs (le_min (hx.trans (le_max_left _ _)) (by positivity))
  · left
    exact mul_nonpos_of_nonneg_of_nonpos hs (min_le_of_left_le (max_le hx (by linarith)))
  · right
    exact mul_le_mul_of_nonneg_left (min_le_of_left_le (max_le le_rfl (by linarith))) hs

theorem clip_eventually (x : Space d) : ∀ᶠ n : ℕ in atTop, clipTest h n x = H x := by
  obtain ⟨n,hn⟩ := exists_nat_gt |H x|
  filter_upwards [eventually_ge_atTop n] with m hm
  have ha : |H x| ≤ (m:ℝ) := hn.le.trans (by exact_mod_cast hm)
  simp only [clipTest, max_eq_left (abs_le.mp ha).1, min_eq_left (abs_le.mp ha).2]

theorem clip_integral :
    Tendsto (fun n => ∫ x, clipTest h n x ∂gaussian d) atTop (𝓝 (∫ x, H x ∂gaussian d)) := by
  refine tendsto_integral_of_dominated_convergence (fun x => |H x|)
    (fun n => (clipTest h n).measurable.aestronglyMeasurable) h.integrable.abs
    (fun n => Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact clip_le h n x)
    (Eventually.of_forall fun x => ?_)
  exact tendsto_const_nhds.congr' ((clip_eventually h x).mono fun _ hn => hn.symm)

theorem clip_Z (s : ℝ) :
    Tendsto (fun n => ∫ x, Real.exp (s * clipTest h n x) ∂gaussian d) atTop
      (𝓝 (∫ x, Real.exp (s * H x) ∂gaussian d)) := by
  refine tendsto_integral_of_dominated_convergence (fun x => 1 + Real.exp (s * H x))
    (fun n => ((clipTest h n).expTest s).int.aestronglyMeasurable)
    ((integrable_const _).add (h.const_mul s).integrable_exp)
    (fun n => Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)
  · rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact clip_exp_le h s n x
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [clip_eventually h x] with n hn
    rw [hn]

theorem clip_first (s : ℝ) :
    Tendsto (fun n => ∫ x, Real.exp (s * clipTest h n x) * clipTest h n x ∂gaussian d)
      atTop (𝓝 (∫ x, Real.exp (s * H x) * H x ∂gaussian d)) := by
  refine tendsto_integral_of_dominated_convergence
    (fun x => |H x| + |Real.exp (s*H x) * H x|)
    (fun n => (((clipTest h n).expTest s).measurable.mul (clipTest h n).measurable).aestronglyMeasurable)
    (h.integrable.abs.add (h.mul_exp_integrable s).abs)
    (fun n => Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)
  · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
      abs_of_pos (Real.exp_pos _)]
    exact (mul_le_mul (clip_exp_le h s n x) (clip_le h n x) (abs_nonneg _) (by positivity)).trans_eq
      (by ring)
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [clip_eventually h x] with n hn
    rw [hn]

end Interpolation

/-- The derivative inequality of the Gaussian estimates for arbitrary Lipschitz potentials. -/
theorem gaussian_log_derivative {s : ℝ} (hL : 0 ≤ L) (h : IsInput L H) (hs : 0 ≤ s) :
    deriv (cgf H (gaussian d)) s - (∫ x, H x ∂gaussian d) ≤ s * L^2 := by
  have hn := le_of_tendsto_of_tendsto
    ((Interpolation.clip_first h s).sub ((Interpolation.clip_Z h s).mul
      (Interpolation.clip_integral h)))
    ((Interpolation.clip_Z h s).mul_const (s * (L.toNNReal:ℝ)^2))
    (Eventually.of_forall fun n => Interpolation.weighted_cov (Interpolation.clipTest h n) hs)
  rw [Real.coe_toNNReal _ hL] at hn
  rw [deriv_cgf (h.exp_interior s), sub_le_iff_le_add, div_le_iff₀ (mgf_pos
    (h.const_mul s).integrable_exp)]
  simp only [mgf, mul_comm (H _)]
  linarith

end GaussianTilts
