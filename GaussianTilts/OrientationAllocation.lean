module

public import GaussianTilts.OrientationReport

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Allocation.SignDP

/-! Specialization to the allocation block. Here the vector consists of
the m = 2^j differences between positions in opposite halves. No distinctness
hypothesis is made on the scores, differences or records. -/

variable {j k : ℕ}

theorem numerator_turn (k : ℕ) (x : Block (j+1)) (σ : Orientation (j+1)) :
    numerator (2^j) (2*k) (signSum (differences x) σ) =
      tiltWeight k (j+1) (turn σ x) := by
  rw [tiltWeight,disparity_turn,(even_two_mul k).pow_abs]
  simp only [numerator,width_eq (show 0 < (2:ℕ)^j by positivity),
    show 2*k/2 = k by omega,regularizer,Fintype.expect_eq_sum_div_card,
    Slot,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat,Nat.add_sub_cancel,signSum]
  rfl

theorem denominator_eq (k : ℕ) (x : Block (j+1)) :
    start (2^j) (table (2*k) (differences x) 0) = orientationNorm k x := by
  rw [start_average]
  exact Finset.expect_congr rfl fun σ _ => numerator_turn k x σ

theorem density_eq (k : ℕ) (x : Block (j+1)) (σ : Orientation (j+1)) :
    density (2*k) (differences x) σ = rho k (turn σ x) := by
  rw [density,numerator_turn,denominator_eq,rho,orientationNorm_turn]

theorem sign_probability (k : ℕ) (x : Block (j+1)) (σ : Orientation (j+1)) :
    (uniforms (2^j)).real {t | (report (2*k) (differences x) t).1 = σ} =
      rho k (turn σ x) / 2^(2^j) := by
  rw [report_probability (even_two_mul k),density_eq]

theorem differences_measurable (j : ℕ) :
    Measurable (differences (j:=j)) :=
  Measurable.of_eval fun i =>
    (reward_measurable.comp ((measurable_pi_apply i).comp left_measurable)).sub
      (reward_measurable.comp ((measurable_pi_apply i).comp right_measurable))

theorem turn_joint (s : ℕ) : Measurable (Function.uncurry (turn (j:=s) (α:=ℝ))) :=
  measurable_from_prod_countable_right fun σ => turn_measurable σ

/-- Redraw using the stored scores and the independent sign tape. -/
def redraw (k : ℕ) (x : Block (j+1)) (t : Tape (2^j)) :=
  let a := report (2*k) (differences x) t
  (turn a.1 x, a.2)

theorem redraw_measurable (k j : ℕ) : Measurable (Function.uncurry (redraw (j:=j) k)) := by
  have h : Measurable (fun z : Block (j+1) × Tape (2^j) =>
      report (2*k) (differences z.1) z.2) :=
    report_meas _ ((differences_measurable _).comp measurable_fst) measurable_snd
  exact ((turn_joint (j+1)).comp (h.fst.prodMk measurable_fst)).prodMk h.snd

theorem redraw_density (k : ℕ) (x : Block (j+1)) (t : Tape (2^j)) :
    (redraw k x t).2 = rho k (redraw k x t).1 := by
  unfold redraw
  rw [report_eq (even_two_mul k)]
  exact density_eq _ _ _

theorem redraw_valid (k : ℕ) {x : Block (j+1)} (hx : valid x) (t : Tape (2^j)) :
    valid (redraw k x t).1 := hx.turn' _

theorem redraw_test (k : ℕ) (x : Block (j+1)) (φ : Block (j+1) × ℝ → ℝ) :
    (∫ t, φ (redraw k x t) ∂uniforms (2^j)) =
      𝔼 σ : Orientation (j+1), rho k (turn σ x) * φ (turn σ x,rho k (turn σ x)) := by
  have h := report_expectation (even_two_mul k) (differences x) (fun q => φ (turn q.1 x,q.2))
  exact h.trans (Finset.expect_congr rfl fun σ _ => by rw [density_eq])

end GaussianTilts.Allocation.SignDP
