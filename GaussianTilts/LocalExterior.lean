module

public import GaussianTilts.LocalDilation
public import GaussianTilts.LocalReference

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Local

/-! The exterior branch. The tape is the product of two Gaussians with
independent coordinates of variance 3/2. Its likelihood and a second tilt
with coordinate variance eight give the exact 9/4 moment bound. -/

variable {d : ℕ} {s : ℝ} {p : Pair d}

def radiusSq (p : Pair d) := ‖p.1‖^2 + ‖p.2‖^2
def pairFactor (s : ℝ) (p : Pair d) := (1-s)^d * Real.exp (s*radiusSq p/2)
def broadScore (p : Pair d) := pairFactor (1/3) p
abbrev broadLaw (d : ℕ) := (dilated (1/3) d).prod (dilated (1/3) d)

theorem broad_variance : (varianceParam (1/3) : ℝ) = 3/2 := by
  rw [varianceParam_coe (by norm_num)]
  norm_num

@[fun_prop] theorem pairFactor_measurable (s : ℝ) : Measurable (pairFactor (d := d) s) := by
  unfold pairFactor radiusSq
  fun_prop
@[fun_prop] theorem broadScore_measurable : Measurable (broadScore (d := d)) :=
  pairFactor_measurable _

theorem radiusSq_nonneg (p : Pair d) : 0 ≤ radiusSq p := add_nonneg (sq_nonneg _) (sq_nonneg _)
theorem outside_radius (hp : ¬ inside p) : 256*(d:ℝ) < radiusSq p := by
  rw [← radius_sq]
  exact lt_of_not_ge hp

theorem pairFactor_pos (hs : s < 1) (p : Pair d) : 0 < pairFactor s p :=
  mul_pos (pow_pos (sub_pos.mpr hs) _) (Real.exp_pos _)

theorem broadScore_pos (p : Pair d) : 0 < broadScore p := pairFactor_pos (by norm_num) _

theorem pairFactor_log (hs : s < 1) (p : Pair d) :
    Real.log (pairFactor s p) = (d:ℝ)*Real.log (1-s) + s*radiusSq p/2 := by
  rw [pairFactor, Real.log_mul (pow_pos (sub_pos.mpr hs) _).ne' (Real.exp_pos _).ne',
    Real.log_pow, Real.log_exp]

theorem broadScore_log (p : Pair d) :
    Real.log (broadScore p) = -(d:ℝ)*Real.log (3/2) + radiusSq p/6 := by
  rw [broadScore, pairFactor_log (by norm_num),
    show (1:ℝ)-1/3 = (3/2)⁻¹ by norm_num, Real.log_inv]
  ring

theorem pairFactor_mul (hs : s < 1) (p : Pair d) :
    radialFactor s p.1 * radialFactor s p.2 = pairFactor s p := by
  rw [radialFactor, radialFactor, mul_mul_mul_comm, ← Real.exp_add, ← mul_pow, ← sq,
    Real.sq_sqrt (sub_nonneg.mpr hs.le), pairFactor, radiusSq]
  ring_nf

theorem pair_dilation (hs : s < 1) (d : ℕ) :
    (dilated s d).prod (dilated s d) =
    (pairLaw d).withDensity (fun p => ENNReal.ofReal (pairFactor s p)) := by
  have hn (x : Space d) : 0 ≤ radialFactor s x := by unfold radialFactor; positivity
  rw [radial_dilation hs, prod_withDensity (radialFactor_measurable s).ennreal_ofReal
    (radialFactor_measurable s).ennreal_ofReal]
  congr 1
  ext1 p
  rw [← ENNReal.ofReal_mul (hn _), pairFactor_mul hs]

theorem pairFactor_normalized (hs : s < 1) (d : ℕ) :
    (∫⁻ p, ENNReal.ofReal (pairFactor s p) ∂pairLaw d) = 1 := by
  have h := measure_univ (μ := (dilated s d).prod (dilated s d))
  rwa [pair_dilation hs, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h

theorem broadScore_moment_pointwise (hp : ¬ inside p) :
    broadScore p ^ order ≤ pairFactor (7/8) p := by
  rw [← Real.log_le_log_iff (Real.rpow_pos_of_pos (broadScore_pos p) _)
    (pairFactor_pos (by norm_num) _), Real.log_rpow (broadScore_pos p), broadScore_log,
    pairFactor_log (by norm_num), show (1:ℝ)-7/8 = 8⁻¹ by norm_num, Real.log_inv]
  have h₁ := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<8))
    (Nat.cast_nonneg d)
  have h₂ := mul_nonneg (Nat.cast_nonneg d) (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 3/2))
  unfold order
  linarith [outside_radius hp, Nat.cast_nonneg (α := ℝ) d]

theorem broadScore_moment (d : ℕ) :
    (∫⁻ p, ENNReal.ofReal (broadScore p ^ order) ∂outerPairs d) ≤ 1 := by
  rw [← pairFactor_normalized (by norm_num : (7:ℝ)/8 < 1) d]
  refine le_trans ?_ (setLIntegral_le_lintegral {p | inside p}ᶜ _)
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_mem (μ := pairLaw d) (inside_measurable d).compl] with p hp
  exact ENNReal.ofReal_mono (broadScore_moment_pointwise hp)

theorem broadScore_integrable (x : Space d) :
    Integrable (fun y => Real.log (broadScore (x,y))) (gaussian d) := by
  have hi := (IsGaussian.memLp_id (gaussian d) 2 (by norm_num)).norm.integrable_sq
  simp only [id_eq] at hi
  simp_rw [broadScore_log, radiusSq]
  exact (integrable_const _).add (((integrable_const _).add hi).div_const _)

theorem dist_pair (p : Pair d) : dist p.1 p.2 ≤ Real.sqrt (2*radiusSq p) := by
  rw [dist_eq_norm]
  refine (norm_sub_le _ _).trans ?_
  apply Real.le_sqrt_of_sq_le
  unfold radiusSq
  nlinarith [sq_nonneg (‖p.1‖-‖p.2‖)]

theorem broadScore_lower (hd : 0 < d) (hp : ¬ inside p) :
    dist p.1 p.2 + 2 ≤ Real.log (broadScore p) := by
  have hd' : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have hr := outside_radius hp
  have hs : Real.sqrt (2*radiusSq p) ≤ radiusSq p/8 := by
    rw [Real.sqrt_le_iff]
    constructor
    · linarith
    · nlinarith [radiusSq_nonneg p]
  have h₁ := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3/2))
    (Nat.cast_nonneg d)
  rw [broadScore_log]
  linarith [dist_pair p]

theorem Regular.exterior_log {β : Type*} [MeasurableSpace β] {ν : Measure β}
    [IsProbabilityMeasure ν] {l l₀ : Space d → β → ℝ} {δ ξ : ℝ}
    (H : Regular ν l l₀ δ ξ) (hd : 0 < d) (hξ : ξ ≤ tol d δ) (hp : ¬ inside p) :
    (energy ν (l p.1) - energy ν (l p.2))/δ ≤ Real.log (broadScore p) := by
  have he : ξ ≤ δ := by
    linarith [tol_initial hd H.δpos hξ, mul_le_mul_of_nonneg_left (halfWidth_small hd) H.δpos.le,
      H.δpos]
  refine le_trans ?_ (broadScore_lower hd hp)
  rw [div_le_iff₀ H.δpos]
  linarith [(abs_le.mp (H.energy_lip p.1 p.2)).2]

end GaussianTilts.Local
