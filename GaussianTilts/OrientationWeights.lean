module

public import GaussianTilts.OrientationTable

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Allocation.SignDP

/-! Prefix weights. The width m is the size of the original sign vector.
A separate length l counts the remaining signs. For the unique empty vector
we use unit width so that the normalized law is still defined. -/

variable {m p l : ℕ}

def width (m : ℕ) : ℝ := max m 1

theorem width_pos (m : ℕ) : 0 < width m := zero_lt_one.trans_le (le_max_right _ _)

theorem width_eq (hm : 0 < m) : width m = m := max_eq_left (by exact_mod_cast hm)

def numerator (m p : ℕ) (u : ℝ) := (u / width m)^p + ((width m)^(p/2))⁻¹

def value (m : ℕ) (r : Row p) (u : ℝ) :=
  ((width m)^p)⁻¹ * shifted r u + ((width m)^(p/2))⁻¹

def start (m : ℕ) (r : Row p) := ((width m)^p)⁻¹ * get r p + ((width m)^(p/2))⁻¹

def branch (m : ℕ) (r : Row p) (u x : ℝ) (b : Bool) :=
  value m r (u + sign b * x)

/-- The next sign is chosen using just the two weights from the suffix row. -/
def chance (m : ℕ) (r : Row p) (u x : ℝ) (b : Bool) :=
  branch m r u x b / (branch m r u x false + branch m r u x true)

theorem numerator_pos (m : ℕ) (hp : Even p) (u : ℝ) : 0 < numerator m p u := by
  have h := width_pos m
  exact add_pos_of_nonneg_of_pos (hp.pow_nonneg _) (by positivity)

theorem value_average (m p : ℕ) (d : Coeff l) (u : ℝ) :
    value m (table p d 0) u =
      𝔼 σ : Signs l, numerator m p (u+signSum d σ) := by
  rw [value,shifted_moment,Finset.mul_expect]
  simp only [numerator,div_pow,Finset.expect_add_distrib,Finset.expect_const,Finset.univ_nonempty]
  simp only [div_eq_mul_inv,mul_comm _ ((width m ^ p)⁻¹)]

theorem start_eq (m p : ℕ) (d : Coeff l) :
    start m (table p d 0) = value m (table p d 0) 0 := by
  rw [value,shifted_zero]
  rfl

theorem start_average (m p : ℕ) (d : Coeff l) :
    start m (table p d 0) = 𝔼 σ : Signs l, numerator m p (signSum d σ) := by
  simp only [start_eq,value_average,zero_add]

theorem value_pos (m : ℕ) (hp : Even p) (d : Coeff l) (u : ℝ) :
    0 < value m (table p d 0) u := by
  rw [value_average]
  exact Finset.expect_pos (fun _ _ => numerator_pos _ hp _) Finset.univ_nonempty

theorem start_pos (m : ℕ) (hp : Even p) (d : Coeff l) :
    0 < start m (table p d 0) := by
  rw [start_eq]
  exact value_pos m hp d 0

theorem value_empty (m p : ℕ) (d : Coeff 0) (u : ℝ) :
    value m (table p d 0) u = numerator m p u := by
  simp [value_average,signSum]

theorem branch_average (m p : ℕ) (d : Coeff l) (u x : ℝ) (b : Bool) :
    branch m (table p d 0) u x b =
      𝔼 σ : Signs l, numerator m p (u+sign b*x+signSum d σ) :=
  value_average _ _ _ _

theorem branch_pos (m : ℕ) (hp : Even p) (d : Coeff l) (u x : ℝ) (b : Bool) :
    0 < branch m (table p d 0) u x b := value_pos m hp d _

theorem branch_sum (m p : ℕ) (d : Coeff (l+1)) (u : ℝ) :
    branch m (table p (Fin.tail d) 0) u (d 0) false +
      branch m (table p (Fin.tail d) 0) u (d 0) true =
      2 * value m (table p d 0) u := by
  rw [branch_average,branch_average,value_average,fair_split]
  simp only [signs_cons,add_assoc]
  ring

theorem chance_pos (m : ℕ) (hp : Even p) (d : Coeff l) (u x : ℝ) (b : Bool) :
    0 < chance m (table p d 0) u x b :=
  div_pos (branch_pos _ hp _ _ _ _) (add_pos (branch_pos _ hp _ _ _ _) (branch_pos _ hp _ _ _ _))

theorem chance_sum (m : ℕ) (hp : Even p) (d : Coeff l) (u x : ℝ) :
    chance m (table p d 0) u x false + chance m (table p d 0) u x true = 1 := by
  rw [chance,chance,← add_div, div_self (add_pos (branch_pos _ hp _ _ _ _)
    (branch_pos _ hp _ _ _ _)).ne']

theorem chance_mem (m : ℕ) (hp : Even p) (d : Coeff l) (u x : ℝ) (b : Bool) :
    chance m (table p d 0) u x b ∈ Set.Ioo (0:ℝ) 1 := by
  refine ⟨chance_pos m hp d u x b,?_⟩
  cases b <;> linarith [chance_sum m hp d u x, chance_pos m hp d u x true,
    chance_pos m hp d u x false]

/-- Conditional selection identity. The denominator is the average final
numerator over the as yet unseen fair signs multiplied by two. -/
theorem chance_identity (m p : ℕ) (d : Coeff (l+1)) (u : ℝ) (b : Bool) :
    chance m (table p (Fin.tail d) 0) u (d 0) b =
      value m (table p (Fin.tail d) 0) (u+sign b*d 0) /
        (2*value m (table p d 0) u) := by
  rw [chance,branch_sum]
  rfl

end GaussianTilts.Allocation.SignDP
