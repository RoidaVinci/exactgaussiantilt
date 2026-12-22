module

public import GaussianTilts.HardDomain

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set Metric
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Paper.Hard

variable {d n k : ℕ} {b : E (2*n) → ℝ}

def central (d : ℕ) := closedBall (0 : E d) (√cutSq)

theorem central_compact (d : ℕ) : IsCompact (central d) := isCompact_closedBall _ _

theorem central_m (d : ℕ) : MeasurableSet (central d) :=
  (central_compact d).measurableSet

theorem central_iff (x : E d) : x ∈ central d ↔ ‖x‖^2 ≤ cutSq := by
  rw [central,mem_closedBall,dist_zero_right, Real.le_sqrt (norm_nonneg _) cut_pos.le]

def polynomial (g : E d → ℂ) (k : ℕ) (z : ℂ) :=
  ∫ u in central d, g u * (1-z*(‖u‖^2:ℝ))^k

theorem polynomial_int {g : E d → ℂ} (hg : IntegrableOn g (central d))
    (k : ℕ) (z : ℂ) : IntegrableOn (fun u => g u * (1-z*(‖u‖^2:ℝ))^k) (central d) :=
  hg.mul_continuousOn (by fun_prop) (central_compact d)

theorem polynomial_step {g : E d → ℂ} (hg : IntegrableOn g (central d)) (k : ℕ) :
    polynomial g (k+1) = fun z => polynomial g k z -
      z * polynomial (fun u => g u * (‖u‖^2:ℝ)) k z := by
  have hi : IntegrableOn (fun u => g u * (‖u‖^2:ℝ)) (central d) :=
    hg.mul_continuousOn (by fun_prop) (central_compact d)
  funext z
  rw [polynomial,polynomial,polynomial,← integral_const_mul,
      ← integral_sub (polynomial_int hg k z) ((polynomial_int hi k z).const_mul _)]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp only [pow_succ]
  ring

theorem polynomial_diff {g : E d → ℂ} (hg : IntegrableOn g (central d)) (k : ℕ) :
    Differentiable ℂ (polynomial g k) := by
  induction k generalizing g with
  | zero =>
    unfold polynomial
    simp only [pow_zero,mul_one]
    exact differentiable_const _
  | succ k ih =>
    rw [polynomial_step hg]
    exact (ih hg).sub (differentiable_id.mul (ih
      (hg.mul_continuousOn (by fun_prop) (central_compact d))))

theorem UnitWeight.complex_int (hb : UnitWeight b) :
    IntegrableOn (fun x => (b x:ℂ)) (central (2*n)) := by
  have h := hb.1
  refine (integrableOn_const (C := (1:ℝ)) (central_compact (2*n)).measure_ne_top).mono'
    (by fun_prop) (Eventually.of_forall fun x => ?_)
  rw [Complex.norm_real,Real.norm_of_nonneg (hb.2 x).1]
  exact (hb.2 x).2

def approximation (b : E (2*n) → ℝ) (k : ℕ) (z : ℂ) :=
  (scale k n:ℂ) * z^n * polynomial (fun u => (b u:ℂ)) k z

theorem UnitWeight.approx_diff (hb : UnitWeight b) (k : ℕ) :
    Differentiable ℂ (approximation b k) :=
  ((differentiable_const _).mul (differentiable_id.pow n)).mul
    (polynomial_diff hb.complex_int k)

theorem polynomial_real (b : E (2*n) → ℝ) (k : ℕ) {q : ℝ} (hq : q ≤ 7/2) :
    polynomial (fun u => (b u:ℂ)) k q =
      ((∫ u in central (2*n), b u * wt k q (‖u‖^2) : ℝ) : ℂ) := by
  rw [polynomial,← integral_complex_ofReal]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem (μ := volume) (central_m (2*n))] with u hu
  rw [inner_weight k (sq_nonneg _) ((central_iff u).mp hu) hq]
  push_cast
  rfl

end GaussianTilts.Paper.Hard
