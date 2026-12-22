module

public import GaussianTilts.BalancedTrial
public import GaussianTilts.BalancedNarrow

@[expose] public section

/-! Backward induction for all refined levels. A single loss constant
0.675 works for both choices of initial column count. -/

open MeasureTheory ProbabilityTheory Real
noncomputable section
namespace GaussianTilts.Paper.Balanced.Arc

variable {d : ℕ} {P : Parameters} {f : E d → ℝ}

theorem effective_lower (n : ℕ) : 2 * (n:ℝ) - 2 ≤ effectiveSize n := by
  rw [effectiveSize,le_div_iff₀ (by positivity)]
  linarith

theorem refined_size (hp : Basic P) (i : ℕ) :
    176 * ((2:ℝ)^i)^2 ≤ effectiveSize (halfCount P (i+1)) := by
  have he := size_formula P (i+1)
  rw [size,Nat.cast_mul,Nat.cast_ofNat,pow_succ (2:ℝ) i] at he
  have hh : (22:ℝ) ≤ P.halfBase := by exact_mod_cast hp.lower
  apply le_trans _ (effective_lower _)
  linarith [mul_le_mul_of_nonneg_right hh (sq_nonneg ((2:ℝ)^i))]

theorem refined_ratio (hp : Basic P) (hP : P.initial ≤ 3.6) (i : ℕ) :
    (1.15 * s P i)^2 /
      (2 * (effectiveSize (halfCount P (i+1)) + (1.15 * s P i)^2)) ≤ 0.045 := by
  have hm := effective_pos (halfCount_pos P (i+1))
  rw [div_le_iff₀ (by positivity)]
  have h : s P i ≤ 3.6 * 2^i := mul_le_mul_of_nonneg_right hP (by positivity)
  linarith only [refined_size hp i,pow_le_pow_left₀ (hp.s_pos _).le h 2,
    sq_nonneg ((2:ℝ)^i)]

theorem refined_lower (hp : Basic P) (hP : P.initial ≤ 3.6) (i : ℕ)
    {v : ℝ} (hv : 0 ≤ v) (hu : v ≤ 3.4 * s P i) :
    s P i * v - 0.675 * s P i ^ 2 ≤
      lower (halfCount P (i+1)) (1.15 * s P i) v := by
  have ht := mul_le_mul_of_nonneg_right (refined_ratio hp hP i) (sq_nonneg v)
  rw [div_mul_eq_mul_div] at ht
  unfold lower
  linarith only [ht,mul_le_mul_of_nonneg_right hu hv,
    mul_le_mul_of_nonneg_left hu (hp.s_pos i).le,sq_nonneg (s P i)]

theorem refined_gain (hp : Basic P) (i : ℕ) {v : ℝ} (hv : 3.4 * s P i < v) :
    let c := log (mass P (i+1)) - 0.675 * s P (i+1)^2 + s P (i+1) * v
    log (mass P i) ≤ c ∧
    log (mass P i) - 0.675 * s P i^2 + s P i * v ≤ log (mass P i) +
      (1 - exp (-(0.6 * s P i)^2/2)) * (c - log (mass P i)) := by
  have hl : exp (-(0.6 * s P i)^2/2) ≤ 0.2 :=
    (exp_le_exp.mpr (by linarith [pow_le_pow_left₀ (by norm_num) (hp.s_lo i) 2])).trans
      exp_continue
  dsimp only
  rw [log_mass_succ hp,s_succ]
  have h := mul_lt_mul_of_pos_left hv (hp.s_pos i)
  have hx := sq_nonneg (s P i)
  have hz : 0 ≤ (log (mass P i) - s P i ^ 2 / 2 - 0.675 * (2 * s P i) ^ 2 +
      2 * s P i * v) - log (mass P i) := by linarith
  exact ⟨sub_nonneg.mp hz,by linarith [mul_le_mul_of_nonneg_right hl hz]⟩

theorem refined (hp : Basic P) (hP : P.initial ≤ 3.6) (hd : 0 < d)
    (hf : LipschitzWith 1 f) (p : Pair d) (k i j : ℕ) (b : E d)
    (hk : covers P p (i+k)) :
    log (mass P i) - 0.675 * s P i^2 + s P i * rate P f p (i+1) j b ≤
      stage P f p k (i+1) j b := by
  induction k using Nat.strong_induction_on generalizing i j b with
  | ind k ih =>
    let v := rate P f p (i+1) j b
    rcases le_total v 0 with hv|hv
    · have h := stage_floor hp hf.continuous.measurable p k (i+1) j b
      rw [floorPay] at h
      exact le_trans (by
        change log (mass P i) - 0.675 * s P i^2 + s P i * v ≤ log (mass P i)
        linarith [mul_nonpos_of_nonneg_of_nonpos (hp.s_pos i).le hv,sq_nonneg (s P i)]) h
    rcases le_or_gt v (3.4 * s P i) with hu|hu
    · refine le_trans ?_ (stage_tilt hp hd hf p k i j b)
      change log (mass P i) - 0.675 * s P i^2 + s P i * v ≤ log (mass P i) + lower _ _ v
      linarith only [refined_lower hp hP i hv hu]
    have hr : 3.4 * s P i < radius p :=
      hu.trans_le ((le_abs_self _).trans (rate_bound hd hf P p _ _ _))
    cases k with
    | zero => exact (hr.not_ge hk).elim
    | succ k =>
      have hk' : covers P p (i+1+k) := by rwa [show i+1+k=i+(k+1) by omega]
      have hfuture := fun j' b' => ih k (Nat.lt_succ_self _) (i+1) j' b' hk'
      obtain ⟨hg,hl⟩ := refined_gain hp i hu
      exact hl.trans (stage_continue hp hd hf p k (i+1) j b
        (r := 2.8 * s P i) (u := 0.6 * s P i)
        (mul_nonneg (by norm_num) (hp.s_pos _).le)
        (by change _ ≤ v; linarith) (fun T hT => ⟨hT,hr⟩) hfuture hg)

end GaussianTilts.Paper.Balanced.Arc
