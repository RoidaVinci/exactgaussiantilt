module

public import GaussianTilts.SignsStable
public import GaussianTilts.Additional

@[expose] public section

open Set
noncomputable section
namespace GaussianTilts.Paper.Signs

open scoped BigOperators

variable {m p D : ℕ}

theorem raw_bound {d : Vector ℤ m} (hd : ∀ i, |d i| ≤ (D:ℤ)) (σ : Vector Bool m) :
    |signedSum (realVec d) σ| ≤ (m:ℝ)*D := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans (b := ∑ _i : Fin m, (D:ℝ)) ?_ ?_)
  · refine Finset.sum_le_sum fun i _ => ?_
    have h : |(d i:ℝ)| ≤ (D:ℝ) := by exact_mod_cast hd i
    cases hi : σ i <;> simpa [realVec] using h
  · simp

theorem row_initial {d : Vector ℤ m} (hd : ∀ i, |d i| ≤ (D:ℤ)) (q : Fin (p+1)) :
    |rows p d 0 q| ≤ ((m:ℤ)*D)^q.val := by
  have h : |(rows p d 0 q:ℝ)| ≤ ((m:ℝ)*D)^q.val := by
    rw [row_rule]
    refine (Finset.abs_expect_le _ _).trans ((Finset.expect_le_expect
      (g := fun _ => ((m:ℝ)*D)^q.val) (fun σ _ => ?_)).trans_eq (Fintype.expect_const _))
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (raw_bound hd _) _
  exact_mod_cast h

theorem row_bound : RowBound := by
  intro m p D d hd i q
  induction m with
  | zero =>
    rw [show i = 0 from Fin.ext (by simp only [Fin.val_zero]; omega)]
    exact row_initial hd q
  | succ m ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · exact row_initial hd q
    · have ht : ∀ i, |Fin.tail d i| ≤ (D:ℤ) := fun i => hd i.succ
      rw [show rows p d j.succ = rows p (Fin.tail d) j from congrFun (tail_rows d) j]
      rw [Fin.val_succ,Nat.succ_sub_succ_eq_sub]
      exact ih (Fin.tail d) ht j

theorem shift_bound {d : Vector ℤ m} (hd : ∀ i, |d i| ≤ (D:ℤ)) (q : Fin (p+1)) (x : ℤ) :
    |shift x (rows p d 0) q| ≤ (|x|+(m:ℤ)*D)^q.val := by
  have h : |(shift x (rows p d 0) q:ℝ)| ≤ (|(x:ℝ)|+(m:ℝ)*D)^q.val := by
    rw [shift_rule _ (row_rule d)]
    refine (Finset.abs_expect_le _ _).trans ((Finset.expect_le_expect
      (g := fun _ => (|(x:ℝ)|+(m:ℝ)*D)^q.val) (fun σ _ => ?_)).trans_eq (Fintype.expect_const _))
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _)
      ((abs_add_le _ _).trans (add_le_add le_rfl (raw_bound hd _))) _
  exact_mod_cast h

end GaussianTilts.Paper.Signs
