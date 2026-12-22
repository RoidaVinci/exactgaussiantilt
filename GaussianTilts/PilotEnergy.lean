module

public import GaussianTilts.PilotDual
public import GaussianTilts.PilotGradient

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section

namespace GaussianTilts.Pilot

/-! The integrated gradient estimate and its deterministic-time consequence.
Convexity of the sequence of squared norms replaces spectral calculus. -/

open Transport

variable {d : ℕ} {L ξ a : ℝ} {f u v : Space d → ℝ}

def second (μ : Measure (Space d)) (v : Space d → ℝ) := ∫ x, v x ^ 2 ∂μ
def dirichlet (μ : Measure (Space d)) (v : Space d → ℝ) := ∫ x, ‖fderiv ℝ v x‖^2 ∂μ

theorem second_nonneg (μ : Measure (Space d)) (v : Space d → ℝ) : 0 ≤ second μ v :=
  integral_nonneg fun _ => sq_nonneg _

theorem dirichlet_nonneg (μ : Measure (Space d)) (v : Space d → ℝ) : 0 ≤ dirichlet μ v :=
  integral_nonneg fun _ => sq_nonneg _

theorem cross_le (μ : Measure (Space d)) [IsFiniteMeasure μ] (hu : BM u) (hv : BM v) :
    2 * (∫ x, u x * v x ∂μ) ≤ second μ u + second μ v := by
  rw [second, second, ← integral_const_mul, ← integral_add (hu.sq.int μ) (hv.sq.int μ)]
  exact integral_mono (((hu.mul hv).int μ).const_mul _) ((hu.sq.int μ).add (hv.sq.int μ))
    (fun x => by dsimp; nlinarith [sq_nonneg (u x - v x)])

/-- Equation gradK, with the sharp factor η = 1 / L². -/
theorem step_gradient (hL : 1 ≤ L) (hf : IsObserved (L^2) ξ f)
    (a : ℝ) (hv : BM v) :
    dirichlet (prior f a) (step f L a v) ≤
      L^2 * ((∫ x, v x * step f L a v x ∂prior f a) - second (prior f a) (step f L a v)) := by
  have := prior_finite hf a
  have hu := hv.posterior hL hf a
  have h1 := (hu.sq.noise L).int (prior f a)
  have h2 := (hv.step hL hf a).sq.int (prior f a)
  rw [← posterior_square hL hf a hv, second, ← integral_sub h1 h2, ← integral_const_mul]
  exact integral_mono (energy_integrable (noise_contDiff hu L) (noise_testBound hu L) _)
    ((h1.sub h2).const_mul _) (noise_grad_le hu L)

theorem step_dissipation (hL : 1 ≤ L) (hf : IsObserved (L^2) ξ f)
    (a : ℝ) (hv : BM v) :
    dirichlet (prior f a) (step f L a v) ≤
      L^2 * (second (prior f a) v - second (prior f a) (step f L a v)) := by
  have := prior_finite hf a
  refine (step_gradient hL hf a hv).trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  have hg := step_gradient hL hf a hv
  have hp : 0 < L^2 := pow_pos (by linarith) _
  have hh := nonneg_of_mul_nonneg_right ((dirichlet_nonneg _ _).trans hg) hp
  linarith [cross_le (prior f a) hv (hv.step hL hf a)]

theorem contraction (hL : 1 ≤ L) (hf : IsObserved (L^2) ξ f) (a : ℝ) (hv : BM v) :
    second (prior f a) (step f L a v) ≤ second (prior f a) v := by
  have hp : 0 < L := by linarith
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right
    ((dirichlet_nonneg _ _).trans (step_dissipation hL hf a hv)) (by positivity))

theorem convex_second (hL : 1 ≤ L) (hf : IsObserved (L^2) ξ f) (a : ℝ) (hv : BM v) :
    second (prior f a) (step f L a v) -
      second (prior f a) (step f L a (step f L a v)) ≤
    second (prior f a) v - second (prior f a) (step f L a v) := by
  have := prior_finite hf a
  have hc := cross_le (prior f a) hv ((hv.step hL hf a).step hL hf a)
  have he := symmetric hL hf a hv (hv.step hL hf a)
  rw [he] at hc
  simp_rw [← pow_two] at hc
  unfold second at *
  linarith

def walk (f : Space d → ℝ) (L a : ℝ) (v : Space d → ℝ) (n : ℕ) :=
  (step f L a)^[n] v

@[simp] theorem walk_zero (f : Space d → ℝ) (L a : ℝ) (v : Space d → ℝ) :
    walk f L a v 0 = v := rfl

theorem walk_succ (f : Space d → ℝ) (L a : ℝ) (v : Space d → ℝ) (n : ℕ) :
    walk f L a v (n+1) = step f L a (walk f L a v n) :=
  Function.iterate_succ_apply' _ _ _

theorem walk_succ' (f : Space d → ℝ) (L a : ℝ) (v : Space d → ℝ) (n : ℕ) :
    walk f L a v (n+1) = walk f L a (step f L a v) n :=
  Function.iterate_succ_apply _ _ _

theorem BM.walk (hv : BM v) (hL : 1 ≤ L) (hf : IsObserved (L^2) ξ f) (a : ℝ) (n : ℕ) :
    BM (Pilot.walk f L a v n) := by
  induction n with
  | zero => exact hv
  | succ n ih => rw [walk_succ]; exact ih.step hL hf a

theorem walk_stationary (hL : 1 ≤ L) (hf : IsObserved (L^2) ξ f)
    (a : ℝ) (hv : BM v) (n : ℕ) :
    (∫ x, walk f L a v n x ∂prior f a) = ∫ x, v x ∂prior f a := by
  induction n with
  | zero => rfl
  | succ n ih => rw [walk_succ, stationary hL hf a (hv.walk hL hf a n), ih]

theorem walk_positive (hL : 1 ≤ L) (hf : IsObserved (L^2) ξ f)
    (a : ℝ) (hv : BM v) (n : ℕ) :
    0 ≤ ∫ x, v x * walk f L a v n x ∂prior f a := by
  induction n using Nat.twoStepInduction generalizing v with
  | zero => exact integral_nonneg fun _ => mul_self_nonneg _
  | one => exact positive hL hf a hv
  | more n ih _ =>
    rw [walk_succ, symmetric hL hf a hv (hv.walk hL hf a _), walk_succ']
    simp_rw [mul_comm (walk _ _ _ _ _ _) (step _ _ _ _ _)]
    exact ih (hv.step hL hf a)

theorem walk_const_sub (hL : 1 ≤ L) (hf : IsObserved (L^2) ξ f)
    (a c : ℝ) (hv : BM v) (n : ℕ) :
    walk f L a (fun x => c - v x) n = fun x => c - walk f L a v n x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [walk_succ, ih, step_sub hL hf a (bm_const _) (hv.walk hL hf a n), step_const hL hf,
      walk_succ]

theorem walk_regular (hL : 1 ≤ L) (hf : IsObserved (L^2) ξ f) (a : ℝ)
    (hv : BM v) {n : ℕ} (hn : 0 < n) :
    ContDiff ℝ 1 (walk f L a v n) ∧ testBound (walk f L a v n) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [walk_succ]
  have hu := (hv.walk hL hf a k).posterior hL hf a
  exact ⟨noise_contDiff hu _, noise_testBound hu _⟩

theorem walk_drop (hL : 1 ≤ L) (hf : IsObserved (L^2) ξ f) (a : ℝ)
    (hv : BM v) (n : ℕ) :
    ((n:ℝ)+1) * (second (prior f a) (walk f L a v n) -
      second (prior f a) (walk f L a v (n+1))) ≤
        second (prior f a) v - second (prior f a) (walk f L a v (n+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hd : second (prior f a) (walk f L a v (n+1)) -
        second (prior f a) (walk f L a v (n+1+1)) ≤
        second (prior f a) (walk f L a v n) - second (prior f a) (walk f L a v (n+1)) := by
      rw [walk_succ _ _ _ _ (n+1), walk_succ]
      exact convex_second hL hf a (hv.walk hL hf a n)
    rw [Nat.cast_succ]
    linarith [mul_le_mul_of_nonneg_left hd (show 0 ≤ (n:ℝ)+1 by positivity)]

theorem walk_energy (hL : 1 ≤ L) (hf : IsObserved (L^2) ξ f) (a : ℝ)
    (hv : BM v) {n : ℕ} (hn : 0 < n) :
    dirichlet (prior f a) (walk f L a v n) ≤ L^2 * second (prior f a) v / n := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hd := walk_drop hL hf a hv k
  have hp := second_nonneg (prior f a) (walk f L a v (k+1))
  rw [walk_succ] at hd hp ⊢
  refine (step_dissipation hL hf a (hv.walk hL hf a k)).trans ?_
  rw [le_div_iff₀ (by positivity), Nat.cast_succ]
  linarith [mul_le_mul_of_nonneg_left (hd.trans (sub_le_self _ hp)) (sq_nonneg L)]

end GaussianTilts.Pilot
