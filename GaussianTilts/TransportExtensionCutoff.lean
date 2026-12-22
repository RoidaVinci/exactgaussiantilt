module

public import GaussianTilts.TransportTheorem
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section

namespace GaussianTilts.Transport

/-! A compactly supported cutoff on the graph (x,g(x)).
Using one dilation for both coordinates avoids an L² assumption on g
when controlling the derivative of the cutoff. -/

variable {d : ℕ} {g : Space d → ℝ} {x : Space d} {μ : Measure (Space d)} {n : ℕ}

namespace Cutoff

def bump (d : ℕ) : ContDiffBump (0 : Space d × ℝ) := ⟨1,2,by norm_num,by norm_num⟩
def probe (z : Space d × ℝ) := bump d z * z.2
def graph (g : Space d → ℝ) (x : Space d) := (x,g x)
def radius (n : ℕ) := (n:ℝ)+1
def trim (n : ℕ) (g : Space d → ℝ) : Space d → ℝ :=
  radius n • (probe ∘ ((radius n)⁻¹ • graph g))

theorem radius_pos (n : ℕ) : 0 < radius n := by unfold radius; positivity

theorem probe_smooth : ContDiff ℝ 1 (probe (d:=d)) :=
  ((bump d).contDiff (n:=1)).mul contDiff_snd

theorem probe_support : HasCompactSupport (probe (d:=d)) :=
  HasCompactSupport.mul_right (f' := Prod.snd) (bump d).hasCompactSupport

theorem probe_derivative (d : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z : Space d × ℝ, ‖fderiv ℝ probe z‖ ≤ K := by
  obtain ⟨K,hK⟩ := ((probe_support (d:=d)).fderiv ℝ).exists_bound_of_continuous
    (probe_smooth.continuous_fderiv one_ne_zero)
  exact ⟨K,(norm_nonneg _).trans (hK 0),hK⟩

theorem graph_smooth (hg : ContDiff ℝ 1 g) : ContDiff ℝ 1 (graph g) :=
  contDiff_id.prodMk hg

theorem smooth (hg : ContDiff ℝ 1 g) (n : ℕ) : ContDiff ℝ 1 (trim n g) :=
  (probe_smooth.comp ((graph_smooth hg).const_smul (radius n)⁻¹)).const_smul (radius n)

theorem graph_lower (g : Space d → ℝ) (x : Space d) : ‖x‖ ≤ ‖graph g x‖ := by
  rw [Prod.norm_def]
  exact le_max_left _ _

theorem trim_eq (n : ℕ) (g : Space d → ℝ) (x : Space d) :
    trim n g x = bump d ((radius n)⁻¹ • graph g x) * g x := by
  have hp := radius_pos n
  change radius n * ((bump d ((radius n)⁻¹ • graph g x)) * ((radius n)⁻¹ * g x)) = _
  field_simp

theorem support (n : ℕ) (g : Space d → ℝ) : HasCompactSupport (trim n g) := by
  apply HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : Space d) (2 * radius n))
  intro x hx
  rw [Metric.mem_closedBall,dist_zero_right]
  by_contra! he
  have hp := radius_pos n
  have hz := (bump d).zero_of_le_dist (x := (radius n)⁻¹ • graph g x) (by
    rw [dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),
      le_inv_mul_iff₀ hp]
    change radius n * 2 ≤ ‖graph g x‖
    linarith [graph_lower g x])
  apply hx
  rw [trim_eq,hz,zero_mul]

theorem compact_test (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g) : testBound g := by
  obtain ⟨K,hK⟩ := hc.exists_bound_of_continuous hg.continuous
  obtain ⟨L,hL⟩ := (hc.fderiv ℝ).exists_bound_of_continuous (hg.continuous_fderiv one_ne_zero)
  exact ⟨max K L, fun x => ⟨(Real.norm_eq_abs _).symm.trans_le
    ((hK x).trans (le_max_left _ _)),(hL x).trans (le_max_right _ _)⟩⟩

theorem bounded (hg : ContDiff ℝ 1 g) (n : ℕ) : testBound (trim n g) :=
  compact_test (smooth hg n) (support n g)

theorem near (hg : ContDiff ℝ 1 g) (x : Space d) :
    ∀ᶠ n in atTop, trim n g =ᶠ[𝓝 x] g := by
  have ht : Tendsto radius atTop atTop := by
    exact tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one)
      (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [ht.eventually (eventually_gt_atTop ‖graph g x‖)] with n hn
  filter_upwards [(graph_smooth hg).continuous.norm.continuousAt.eventually
    (gt_mem_nhds (show ‖graph g x‖ < radius n from hn))] with y hy
  have hp := radius_pos n
  have he := (bump d).one_of_mem_closedBall (x := (radius n)⁻¹ • graph g y) (by
    rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hp),inv_mul_le_iff₀ hp]
    change ‖graph g y‖ ≤ radius n * 1
    simpa using (show ‖graph g y‖ < radius n from hy).le)
  rw [trim_eq,he,one_mul]

theorem pointwise (hg : ContDiff ℝ 1 g) (x : Space d) :
    ∀ᶠ n in atTop, trim n g x = g x :=
  (near hg x).mono fun _ hn => hn.eq_of_nhds

theorem energy_eventual (hg : ContDiff ℝ 1 g) (x : Space d) :
    ∀ᶠ n in atTop, energy (trim n g) x = energy g x := by
  filter_upwards [near hg x] with n hn
  rw [energy,energy,hn.fderiv_eq]

end Cutoff

end GaussianTilts.Transport
