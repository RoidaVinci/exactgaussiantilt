module

public import GaussianTilts.GaussianBasics
public import GaussianTilts.Inputs

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section

namespace GaussianTilts.Pilot

/-! Observable version of the mixture/proximal kernel. Y is standardized, and
we use the reflected residual in the inverse orthogonal transformation. -/
open Interpolation

section Bounded
variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z] {v u : X → ℝ}

/-- Bounded measurable real observables. -/
structure BM (v : X → ℝ) : Prop where
  meas : Measurable v
  bound : ∃ C : ℝ, ∀ x, |v x| ≤ C

theorem bm_const (c : ℝ) : BM (fun _ : X => c) :=
  ⟨measurable_const, |c|, fun _ => le_rfl⟩

theorem BM.comp (hv : BM v) {F : Z → X} (hF : Measurable F) :
    BM (fun z => v (F z)) := by
  obtain ⟨C,hC⟩ := hv.bound
  exact ⟨hv.meas.comp hF, C, fun _ => hC _⟩

theorem BM.mul (hv : BM v) (hu : BM u) : BM (fun x => v x * u x) := by
  obtain ⟨C,hC⟩ := hv.bound
  obtain ⟨D,hD⟩ := hu.bound
  exact ⟨hv.meas.mul hu.meas, C*D, fun x => (abs_mul _ _).trans_le
    (mul_le_mul (hC x) (hD x) (abs_nonneg _) ((abs_nonneg _).trans (hC x)))⟩

theorem BM.sq (hv : BM v) : BM (fun x => v x ^ 2) := by
  simpa only [pow_two] using hv.mul hv

theorem BM.sub (hv : BM v) (hu : BM u) : BM (fun x => v x - u x) := by
  obtain ⟨C,hC⟩ := hv.bound
  obtain ⟨D,hD⟩ := hu.bound
  exact ⟨hv.meas.sub hu.meas, C+D, fun x => (abs_sub _ _).trans (add_le_add (hC x) (hD x))⟩

theorem BM.int (hv : BM v) (μ : Measure X) [IsFiniteMeasure μ] : Integrable v μ := by
  obtain ⟨C,hC⟩ := hv.bound
  exact (integrable_const C).mono' hv.meas.aestronglyMeasurable (Eventually.of_forall fun x =>
    (Real.norm_eq_abs _).trans_le (hC x))

theorem BM.int_mul {μ : Measure X} (hu : BM u) (hv : Integrable v μ) :
    Integrable (fun x => v x * u x) μ := by
  obtain ⟨C,hC⟩ := hu.bound
  refine (hv.abs.mul_const C).mono' (hv.aestronglyMeasurable.mul
    hu.meas.aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_left (hC x) (abs_nonneg _)

theorem abs_int_le {μ : Measure X} [IsProbabilityMeasure μ] (hv : BM v)
    {C : ℝ} (hC : ∀ x, |v x| ≤ C) : |∫ x, v x ∂μ| ≤ C :=
  (abs_integral_le_integral_abs).trans
    ((integral_mono (hv.int μ).abs (integrable_const _) hC).trans_eq
      (by simp))

theorem meas_int (μ : Measure Z) [SFinite μ] {F : X → Z → ℝ}
    (hF : Measurable (Function.uncurry F)) :
    Measurable (fun x => ∫ z, F x z ∂μ) :=
  hF.stronglyMeasurable.integral_prod_right.measurable

end Bounded

def soft (t : ℝ) := Real.log (1 + Real.exp t)

@[simp] theorem exp_soft (t : ℝ) : Real.exp (soft t) = 1 + Real.exp t :=
  Real.exp_log (by positivity)

@[fun_prop] theorem soft_continuous : Continuous soft := by
  unfold soft
  exact (continuous_const.add Real.continuous_exp).log fun x =>
    (show 0 < 1 + Real.exp x by positivity).ne'

theorem soft_sub_le {x y t : ℝ} (h : x - y ≤ t) (ht : 0 ≤ t) :
    soft x - soft y ≤ t := by
  rw [sub_le_iff_le_add, ← Real.exp_le_exp, Real.exp_add, exp_soft, exp_soft, mul_add, mul_one,
      ← Real.exp_add]
  exact add_le_add (Real.one_le_exp ht) (Real.exp_le_exp.mpr (by linarith))

theorem soft_lip (x y : ℝ) : |soft x - soft y| ≤ |x-y| := by
  rw [abs_le, neg_le, neg_sub]
  exact ⟨soft_sub_le (by simpa only [abs_sub_comm] using le_abs_self (y-x)) (abs_nonneg _),
    soft_sub_le (le_abs_self _) (abs_nonneg _)⟩

def angle (L : ℝ) := π / 2 - Real.arctan L

theorem angle_sin (L : ℝ) : Real.sin (angle L) = 1 / √(1+L^2) := by
  rw [angle, sin_pi_div_two_sub, cos_arctan]

theorem angle_cos (L : ℝ) : Real.cos (angle L) = L * Real.sin (angle L) := by
  rw [angle_sin, angle, cos_pi_div_two_sub, sin_arctan]
  ring

variable {d : ℕ} {L ξ a : ℝ} {f v u : Space d → ℝ}

def observation (L : ℝ) (x z : Space d) := arc (angle L) (x,z)
def residual (L : ℝ) (y w : Space d) := arc (-angle L) (y,w)
def potential (f : Space d → ℝ) (L a : ℝ) (y w : Space d) :=
  soft (f (residual L y w) - a)

theorem residual_dist (L : ℝ) (y w z : Space d) :
    dist (residual L y w) (residual L y z) = (1 / √(1+L^2)) * dist w z := by
  simp only [residual, arc, dist_eq_norm, add_sub_add_left_eq_sub,
    ← smul_sub, norm_smul, Real.norm_eq_abs, sin_neg, abs_neg, angle_sin,
    abs_of_nonneg (show 0 ≤ 1 / √(1+L^2) by positivity)]

/-- Each adaptive posterior query has a unit Lipschitz reference, at the
original absolute oracle tolerance, uniformly over the offset and observation. -/
theorem potential_observed (hL : 1 ≤ L) (hf : IsObserved (L^2) ξ f)
    (a : ℝ) (y : Space d) : IsObserved 1 ξ (potential f L a y) := by
  obtain ⟨hm,f₀,h₀,hclose⟩ := hf
  have hpos : 0 ≤ L := by linarith
  rw [Real.sqrt_sq hpos] at h₀
  refine ⟨?_,potential f₀ L a y,?_,?_⟩
  · unfold potential residual
    fun_prop
  · apply LipschitzWith.of_dist_le_mul
    intro w z
    rw [Real.sqrt_one, Real.toNNReal_one, NNReal.coe_one, one_mul, Real.dist_eq,
      potential, potential]
    refine (soft_lip _ _).trans ?_
    rw [sub_sub_sub_cancel_right, ← Real.dist_eq]
    refine (LipschitzWith.dist_le_mul h₀ _ _).trans ?_
    rw [Real.coe_toNNReal _ hpos, residual_dist, ← mul_assoc, mul_one_div]
    exact mul_le_of_le_one_left (dist_nonneg) ((div_le_one (by positivity)).mpr
      ((le_abs_self _).trans (Real.abs_le_sqrt (by linarith))))
  · intro w
    refine (soft_lip _ _).trans ?_
    rw [sub_sub_sub_cancel_right]
    exact hclose _

def noise (L : ℝ) (u : Space d → ℝ) (x : Space d) :=
  ∫ z, u (observation L x z) ∂gaussian d

def posterior (f : Space d → ℝ) (L a : ℝ) (v : Space d → ℝ) (y : Space d) :=
  ∫ w, v (residual L y w) ∂target (potential f L a y)

def step (f : Space d → ℝ) (L a : ℝ) (v : Space d → ℝ) :=
  noise L (posterior f L a v)

theorem BM.noise (hu : BM u) (L : ℝ) : BM (Pilot.noise L u) := by
  have hm := hu.meas
  obtain ⟨C,hC⟩ := hu.bound
  refine ⟨meas_int _ ?_, C, fun x => abs_int_le (hu.comp ?_) (fun _ => hC _)⟩
  · unfold Function.uncurry observation
    fun_prop
  · unfold observation
    fun_prop

theorem posterior_eq (f : Space d → ℝ) (L a : ℝ) (v : Space d → ℝ) (y : Space d) :
    posterior f L a v y =
      (∫ w, Real.exp (potential f L a y w) * v (residual L y w) ∂gaussian d) /
        (∫ w, Real.exp (potential f L a y w) ∂gaussian d) := by
  rw [posterior, target, integral_tilted, ← integral_div]
  simp_rw [smul_eq_mul, div_mul_eq_mul_div]

theorem BM.posterior (hv : BM v) (hL : 1 ≤ L) (hf : IsObserved (L^2) ξ f) (a : ℝ) :
    BM (Pilot.posterior f L a v) := by
  have hm := hv.meas
  have hfm := hf.1
  obtain ⟨C,hC⟩ := hv.bound
  refine ⟨?_, C, fun y => ?_⟩
  · change Measurable (fun y => Pilot.posterior f L a v y)
    simp_rw [posterior_eq]
    apply Measurable.div
    all_goals
      apply meas_int
      unfold Function.uncurry potential residual
      fun_prop
  · have := (potential_observed hL hf a y).probability
    exact abs_int_le (hv.comp (by unfold residual; fun_prop)) (fun _ => hC _)

theorem BM.step (hv : BM v) (hL : 1 ≤ L) (hf : IsObserved (L^2) ξ f) (a : ℝ) :
    BM (Pilot.step f L a v) := (hv.posterior hL hf a).noise L

end GaussianTilts.Pilot
