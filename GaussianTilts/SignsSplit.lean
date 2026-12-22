module

public import GaussianTilts.Additional

@[expose] public section

open Set
noncomputable section
namespace GaussianTilts.Paper.Signs

open scoped BigOperators

variable {m p : ℕ} {α : Type}

/-- Expose the first coordinate of a vector under the uniform law. -/
theorem split [Fintype α] (f : Vector α (m+1) → ℝ) :
    (𝔼 u, f u) = 𝔼 b : α, 𝔼 t : Vector α m, f (Fin.cons b t) := by
  let e : α × Vector α m ≃ Vector α (m+1) := Fin.consEquiv (fun _ : Fin (m+1) => α)
  rw [← Fintype.expect_equiv e (fun z => f (Fin.cons z.1 z.2)) f (fun _ => rfl)]
  simp only [Fintype.expect_eq_sum_div_card,Fintype.sum_prod_type,Fintype.card_prod,
    Nat.cast_mul,← Finset.sum_div]
  ring

theorem split_bool (f : Vector Bool (m+1) → ℝ) :
    (𝔼 u, f u) = ((𝔼 t : Vector Bool m, f (Fin.cons true t)) +
      (𝔼 t : Vector Bool m, f (Fin.cons false t)))/2 := by
  rw [split,Fintype.expect_eq_sum_div_card,Fintype.sum_bool,Fintype.card_bool,Nat.cast_ofNat]

def realVec (d : Vector ℤ m) : Vector ℝ m := fun i => (d i:ℝ)

theorem sum_cons (d : Vector ℤ (m+1)) (b : Bool) (u : Vector Bool m) :
    signedSum (realVec d) (Fin.cons b u) =
      (if b then -(d 0:ℝ) else (d 0:ℝ)) + signedSum (realVec (Fin.tail d)) u := by
  rw [signedSum,Fin.sum_univ_succ]
  simp only [signedSum,realVec,Fin.tail,Fin.cons_zero,Fin.cons_succ]

theorem empty_sum (d : Vector ℤ 0) (u : Vector Bool 0) :
    signedSum (realVec d) u = 0 := by simp [signedSum]

theorem rows_zero (d : Vector ℤ (m+1)) :
    rows p d 0 = next (d 0) (rows p (Fin.tail d) 0) := by
  simp only [rows,Fin.cons_zero]

theorem tail_rows (d : Vector ℤ (m+1)) :
    Fin.tail (rows p d) = rows p (Fin.tail d) := by
  funext i
  simp only [rows,Fin.tail,Fin.cons_succ]

theorem row_one (d : Vector ℤ (m+1)) :
    rows p d (Fin.succ 0) = rows p (Fin.tail d) 0 := by
  exact congrFun (tail_rows d) 0

end GaussianTilts.Paper.Signs
