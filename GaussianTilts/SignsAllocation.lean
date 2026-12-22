module

public import GaussianTilts.SignsSensitivity
public import GaussianTilts.SignsBounds
public import GaussianTilts.OrientationTheorem

@[expose] public section

open Set
noncomputable section
namespace GaussianTilts.Paper.Signs

open scoped BigOperators

open Allocation
open MeasureTheory

variable {m p H j : ℕ}

theorem signed_eq (d : Vector ℝ m) (σ : Vector Bool m) :
    signedSum d σ = signSum d σ := by
  refine Finset.sum_congr rfl fun i _ => ?_
  cases h : σ i <;> simp [Allocation.sign]

/-- The integer table represents the moments of the real dynamic
program exactly, including every suffix and the terminal row. -/
theorem table_eq (d : Vector ℤ m) (i : Fin (m+1)) (q : Fin (p+1)) :
    (rows p d i q:ℝ) = SignDP.table p (realVec d) i q := by
  have start {n : ℕ} (a : Vector ℤ n) :
      (rows p a 0 q:ℝ) = SignDP.table p (realVec a) 0 q := by
    have hq : q.val ≤ p := Nat.lt_succ_iff.mp q.isLt
    rw [row_rule]
    simp_rw [signed_eq]
    exact (SignDP.table_moment (realVec a) hq).symm.trans (by
      rw [SignDP.get,dite_eq_left hq])
  induction m with
  | zero =>
    rw [show i = 0 from Fin.ext (by simp only [Fin.val_zero]; omega)]
    exact start d
  | succ m ih =>
    refine Fin.cases (start d) (fun j => ?_) i
    rw [show rows p d j.succ = rows p (Fin.tail d) j from congrFun (tail_rows d) j]
    exact (ih (Fin.tail d) j).trans (congrFun (congrFun
      (SignDP.table_tail p (realVec d)).symm j) q)

theorem desired_eq (hm : 0 < m) (k : ℕ) (d : Vector ℝ m) (v : Vector Bool m → ℝ) :
    desired k d v = 𝔼 σ, SignDP.density (2*k) d σ * v σ := by
  have hn (σ : Vector Bool m) : SignDP.numerator m (2*k) (signSum d σ) = weight k d σ := by
    rw [weight,signed_eq,SignDP.numerator, SignDP.width_eq hm, show 2*k/2 = k by omega]
  simp only [SignDP.density, SignDP.start_average, hn, div_mul_eq_mul_div,← Finset.expect_div]
  rfl

theorem density_eq (k : ℕ) (x : Block (j+1)) (v : Orientation (j+1) → ℝ) :
    desired k (differences x) v = 𝔼 σ : Orientation (j+1), rho k (turn σ x) * v σ := by
  rw [desired_eq (by positivity)]
  exact Finset.expect_congr rfl fun σ _ => by rw [SignDP.density_eq k x σ]

/-- A simultaneous comparison for the actual allocation acceptance
test. Only the distribution of the redraw is changed in this estimate. -/
theorem accept_error {k : ℕ} (hk : 0 < k) (w : ℕ) (hH : 0 < H)
    {x : Block (j+1)} (hx : valid x) (d : Vector ℤ (2^j))
    {A e : ℝ} (he : 0 ≤ e) (hd : ∀ i, |(d i:ℝ)/H-differences x i| ≤ e)
    (ha : ∀ i, |differences x i| ≤ A) :
    |(𝔼 u, accept k (turn (simulate k w H d u) x)) - acceptOrbit k x| ≤
      ((2^j:ℕ):ℝ)/(2:ℝ)^w + e*(2*k:ℕ)*(A+e)^(2*k-1)*((2^j:ℕ):ℝ)^k := by
  let v := fun σ : Orientation (j+1) => accept k (turn σ x)
  have h := stable_law (2^j) k w H (by positivity) hH d (differences x) A e he hd ha v
    (fun σ => accept_mem hk (hx.turn' σ))
  rw [density_eq k x v] at h
  exact h

end GaussianTilts.Paper.Signs
