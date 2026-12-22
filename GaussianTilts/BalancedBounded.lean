module

public import GaussianTilts.BalancedRefinement
public import GaussianTilts.BalancedIdealLaw

@[expose] public section

/-! A deterministic envelope for every bounded-depth record,
including every possible Gaussian and balanced pattern. -/

open MeasureTheory ProbabilityTheory Real
noncomputable section
namespace GaussianTilts.Paper.Balanced.Arc

variable {d : ℕ} {P : Parameters} {f : E d → ℝ}

theorem Basic.s_pos (hp : Basic P) (i : ℕ) : 0 < s P i :=
  mul_pos (lt_of_lt_of_le (by norm_num) hp.initial) (by positivity)

theorem Basic.s_lo (hp : Basic P) (i : ℕ) : 3.5 ≤ s P i :=
  hp.initial.trans (le_mul_of_one_le_right (lt_of_lt_of_le (by norm_num) hp.initial).le
    (one_le_pow₀ (by norm_num)))

theorem s_succ (P : Parameters) (i : ℕ) : s P (i+1) = 2 * s P i := by
  unfold s
  rw [pow_succ]
  ring

theorem Basic.mass_pos (hp : Basic P) (i : ℕ) : 0 < Arc.mass P i := by
  induction i with
  | zero => exact hp.mass
  | succ i ih => exact mul_pos ih (exp_pos _)

theorem log_mass_succ (hp : Basic P) (i : ℕ) :
    log (mass P (i+1)) = log (mass P i) - (s P i)^2/2 := by
  rw [mass,log_mul (hp.mass_pos i).ne' (exp_pos _).ne',log_exp]
  ring

theorem covered (hp : Basic P) (p : Pair d) : ∃ k, covers P p k := by
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (radius p) (by norm_num : (1:ℝ) < 2)
  refine ⟨k,hk.le.trans ?_⟩
  rw [s,← mul_assoc]
  exact le_mul_of_one_le_left (by positivity) (by linarith [hp.initial])

def floorPay (P : Parameters) : ℕ → ℝ
  | 0 => P.plain
  | i+1 => mass P i

def ceilPay (P : Parameters) : ℕ → ℝ
  | 0 => P.plain + P.first * count (halfCount P 0) + P.second * count (halfCount P 0)
  | i+1 => mass P i * (1 + count (halfCount P (i+1)))

def budget (P : Parameters) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | k+1, i => ceilPay P i + budget P k (i+1)

def logBound (P : Parameters) (k i : ℕ) :=
  |log (floorPay P i)| + |log (budget P (k+1) i)|

theorem Basic.floor_pos (hp : Basic P) (i : ℕ) : 0 < floorPay P i := by
  cases i with
  | zero => exact hp.plain
  | succ i => exact hp.mass_pos i

theorem payment_low (hp : Basic P) (i : ℕ) (ε : Word (halfCount P i)) (a : E (size P i)) :
    floorPay P i ≤ payment P i ε a := by
  cases i with
  | zero =>
    exact le_trans (le_add_of_nonneg_right (mul_nonneg hp.first.le (likelihood_pos _ _ _).le))
      (le_add_of_nonneg_right (mul_nonneg hp.second.le (likelihood_pos _ _ _).le))
  | succ i =>
    exact le_mul_of_one_le_right (hp.mass_pos _).le
      (le_add_of_nonneg_right (likelihood_pos _ _ _).le)

theorem payment_high (hp : Basic P) (i : ℕ) (ε : Word (halfCount P i)) (a : E (size P i)) :
    payment P i ε a ≤ ceilPay P i := by
  cases i with
  | zero =>
    exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (likelihood_le _ _ _) hp.first.le)) (mul_le_mul_of_nonneg_left
      (likelihood_le _ _ _) hp.second.le)
  | succ i =>
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (likelihood_le _ _ _)) (hp.mass_pos _).le

theorem budget_nonneg (hp : Basic P) (k i : ℕ) : 0 ≤ budget P k i := by
  induction k generalizing i with
  | zero => exact le_rfl
  | succ k ih =>
    obtain ⟨ε⟩ := (inferInstance : Nonempty (Word (halfCount P i)))
    exact add_nonneg ((hp.floor_pos _).le.trans
      ((payment_low hp i ε 0).trans (payment_high hp i ε 0))) (ih _)

theorem score_bounds (hp : Basic P) (f : E d → ℝ) (p : Pair d) (t : Tape P d)
    (k i j : ℕ) (b : E d) :
    0 ≤ score P f p t k i j b ∧ score P f p t k i j b ≤ budget P k i := by
  induction k generalizing i j b with
  | zero => simp [score,budget]
  | succ k ih =>
    rw [score,budget]
    dsimp only
    have hl := payment_low hp i (t i).1.1 (readings P f p i j b (t i).1)
    have hu := payment_high hp i (t i).1.1 (readings P f p i j b (t i).1)
    have hv := ih (i+1) (child j (t i).2.1) (jitter P i b (t i).2.2)
    split
    · exact ⟨add_nonneg ((hp.floor_pos _).le.trans hl) hv.1, add_le_add hu hv.2⟩
    · exact ⟨add_nonneg ((hp.floor_pos _).le.trans hl) le_rfl,
        add_le_add hu (budget_nonneg hp _ _)⟩

theorem score_low (hp : Basic P) (f : E d → ℝ) (p : Pair d) (t : Tape P d)
    (k i j : ℕ) (b : E d) :
    payment P i (t i).1.1 (readings P f p i j b (t i).1) ≤ score P f p t (k+1) i j b := by
  conv_rhs => rw [score]
  apply le_add_of_nonneg_right
  split
  · exact (score_bounds hp _ _ _ _ _ _ _).1
  · exact le_rfl

theorem score_floor (hp : Basic P) (f : E d → ℝ) (p : Pair d) (t : Tape P d)
    (k i j : ℕ) (b : E d) : floorPay P i ≤ score P f p t (k+1) i j b :=
  (payment_low hp _ _ _).trans (score_low hp _ _ _ _ _ _ _)

theorem score_pos (hp : Basic P) (f : E d → ℝ) (p : Pair d) (t : Tape P d)
    (k i j : ℕ) (b : E d) : 0 < score P f p t (k+1) i j b :=
  (hp.floor_pos _).trans_le (score_floor hp _ _ _ _ _ _ _)

theorem score_log_bound (hp : Basic P) (f : E d → ℝ) (p : Pair d) (t : Tape P d)
    (k i j : ℕ) (b : E d) : |log (score P f p t (k+1) i j b)| ≤ logBound P k i := by
  have hl := log_le_log (hp.floor_pos i) (score_floor hp f p t k i j b)
  have hu := log_le_log (score_pos hp f p t k i j b) (score_bounds hp _ _ _ _ _ _ _).2
  unfold logBound
  refine abs_le.mpr ⟨?_, hu.trans ((le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _)))⟩
  linarith [neg_le_abs (log (floorPay P i)),abs_nonneg (log (budget P (k+1) i))]

end GaussianTilts.Paper.Balanced.Arc
