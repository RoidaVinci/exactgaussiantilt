module

public import GaussianTilts.SignsMoments

@[expose] public section

open Set
noncomputable section
namespace GaussianTilts.Paper.Signs

open scoped BigOperators

variable {m k : ℕ} {B : ℤ}

/-- The target distribution after the prefix has accumulated sum x. -/
def mean (k : ℕ) (B x : ℤ) (d : Vector ℤ m) (v : Vector Bool m → ℝ) :=
  (𝔼 σ, value B x d (2*k) σ * v σ) / total B x d (2*k)

theorem mean_range (hb : 0 < B) (k : ℕ) (x : ℤ) (d : Vector ℤ m)
    {v : Vector Bool m → ℝ} (hv : ∀ σ, v σ ∈ Icc (0:ℝ) 1) :
    mean k B x d v ∈ Icc (0:ℝ) 1 := by
  have h := total_pos hb x d k
  refine ⟨div_nonneg (Finset.expect_nonneg fun σ _ =>
    mul_nonneg (value_pos hb _ _ _ σ).le (hv σ).1) h.le,(div_le_iff₀ h).mpr ?_⟩
  rw [one_mul]
  exact Finset.expect_le_expect fun σ _ =>
    mul_le_of_le_one_right (value_pos hb _ _ _ σ).le (hv σ).2

theorem mean_empty (hb : 0 < B) (k : ℕ) (x : ℤ) (d : Vector ℤ 0) (v : Vector Bool 0 → ℝ) :
    mean k B x d v = v Fin.elim0 := by
  rw [mean, div_eq_iff (total_pos hb x d k).ne',total,Finset.mul_expect]
  exact Finset.expect_congr rfl fun σ _ => by
    rw [Subsingleton.elim σ (Fin.elim0 : Vector Bool 0),mul_comm]

def leftMass (k : ℕ) (B x : ℤ) (d : Vector ℤ (m+1)) :=
  total B (x-d 0) (Fin.tail d) (2*k)

def rightMass (k : ℕ) (B x : ℤ) (d : Vector ℤ (m+1)) :=
  total B (x+d 0) (Fin.tail d) (2*k)

def branch (k : ℕ) (B x : ℤ) (d : Vector ℤ (m+1)) :=
  leftMass k B x d / (leftMass k B x d + rightMass k B x d)

def mix (a b r : ℝ) := r*a+(1-r)*b

theorem mean_cons (hb : 0 < B) (k : ℕ) (x : ℤ) (d : Vector ℤ (m+1))
    (v : Vector Bool (m+1) → ℝ) :
    mean k B x d v =
    mix (mean k B (x-d 0) (Fin.tail d) (fun σ => v (Fin.cons true σ)))
      (mean k B (x+d 0) (Fin.tail d) (fun σ => v (Fin.cons false σ)))
      (branch k B x d) := by
  have hp := total_pos hb (x-d 0) (Fin.tail d) k
  have hq := total_pos hb (x+d 0) (Fin.tail d) k
  have h := add_pos hp hq
  have ht : total B x d (2*k) =
      (total B (x-d 0) (Fin.tail d) (2*k) + total B (x+d 0) (Fin.tail d) (2*k))/2 := by
    rw [total,split_bool]
    simp only [value_cons,addSign,ite_true,Bool.false_eq_true,ite_false,total]
  rw [mean,split_bool,ht,mix,branch,leftMass,rightMass,mean,mean]
  simp only [value_cons,addSign,ite_true,Bool.false_eq_true,ite_false]
  field_simp
  ring

/-- The integers used in both halves of the comparison are strictly positive. -/
theorem cast_mass (hb : 0 < B) (k : ℕ) (x : ℤ) (d : Vector ℤ m) :
    ((mass B x (rows (2*k) d 0)).toNat:ℝ) = total B x d (2*k) := by
  have h : 0 < (mass B x (rows (2*k) d 0):ℝ) :=
    (total_pos hb _ _ _).trans_eq (mass_rule d B x).symm
  have hp : 0 < mass B x (rows (2*k) d 0) := by exact_mod_cast h
  rw [← mass_rule]
  exact_mod_cast Int.toNat_of_nonneg hp.le

end GaussianTilts.Paper.Signs
