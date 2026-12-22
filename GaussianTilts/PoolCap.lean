module

public import GaussianTilts.PoolTicketLaw

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Paper.Balanced.Wrapper

namespace Leave

/-! A bounded-measure categorical rule on 17 exchangeable vectors. For
each choice of distinguished vector one computes its 16-anchor gap from
the same 17 stored scalar evaluations. -/

abbrev Index := Option (Fin 16)
abbrev Values := Index → ℝ
def rest (i : Index) (j : Fin 16) : Index := Equiv.swap none i (some j)
def mass (y : Values) (i : Index) := exp (y i)
def others (y : Values) (i : Index) := ∑ j, mass y (rest i j)
def total (y : Values) := ∑ i, mass y i
def height (y : Values) (i : Index) :=
  y i - log (𝔼 j, exp (y (rest i j)))
def limit := exp 4.25
def cap := limit + 16^2/limit
def width (p : Plan) := cap + 4.65*p.total

theorem mass_pos (y : Values) (i : Index) : 0 < mass y i := exp_pos _
theorem others_pos (y : Values) (i : Index) : 0 < others y i :=
  Finset.sum_pos (fun _ _ => mass_pos _ _) Finset.univ_nonempty
theorem total_pos (y : Values) : 0 < total y :=
  Finset.sum_pos (fun _ _ => mass_pos _ _) Finset.univ_nonempty

theorem mass_rest (y : Values) (i : Index) : mass y i + others y i = total y := by
  rw [total,← Equiv.sum_comp (Equiv.swap none i) (mass y),Fintype.sum_option,Equiv.swap_apply_left]
  rfl

theorem others_sum (y : Values) (i : Index) :
    ∑ j ∈ Finset.univ.erase i, mass y j = others y i := by
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ _)]
  exact (sub_eq_iff_eq_add.mpr ((mass_rest y i).symm.trans (add_comm _ _)))

theorem mass_le_others (y : Values) {i j : Index} (h : i ≠ j) :
    mass y i ≤ others y j := by
  rw [← others_sum]
  exact Finset.single_le_sum (f:=mass y)
    (fun k _ => (mass_pos _ _).le) (Finset.mem_erase.mpr ⟨h,Finset.mem_univ _⟩)

theorem exp_height (y : Values) (i : Index) :
    exp (height y i) = 16 * mass y i / others y i := by
  have ht : (𝔼 j, exp (y (rest i j))) = others y i / 16 := by
    simp [Fintype.expect_eq_sum_div_card,others,mass]
  rw [height,ht,exp_sub,exp_log (div_pos (others_pos _ _) (by norm_num)),mass,
    div_div_eq_mul_div,mul_comm]

theorem limit_ge : 16 ≤ limit := by
  have h : 2 ≤ exp 1 := by linarith [add_one_le_exp 1]
  have he := pow_le_pow_left₀ (by norm_num) h 4
  rw [← exp_natCast_mul] at he
  norm_num at he
  exact he.trans (exp_le_exp.mpr (by norm_num : (4:ℝ) ≤ 4.25))

theorem limit_pos : 0 < limit := exp_pos _

theorem cap_ge : 32 ≤ cap := by
  unfold cap
  rw [← sub_le_iff_le_add',le_div_iff₀ limit_pos]
  nlinarith [sq_nonneg (limit-16)]

theorem width_pos {p : Plan} (hp : p.Valid) : 0 < width p :=
  add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ)<32) cap_ge)
    (mul_pos (by norm_num) hp.total_pos)

theorem inside (y : Values) (i : Index) (h : mass y i ≤ others y i) :
    height y i ≤ 4.25 := by
  rw [← exp_le_exp,exp_height]
  exact ((div_le_iff₀ (others_pos _ _)).mpr
    (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ)≤16))).trans limit_ge

theorem small (y : Values) (i : Index) (h : mass y i ≤ others y i) :
    exp (height y i) ≤ 32 * mass y i / total y := by
  rw [exp_height,div_le_div_iff₀ (others_pos _ _) (total_pos y),← mass_rest y i]
  nlinarith [mul_le_mul_of_nonneg_left h (mass_pos y i).le]

theorem small_sum (y : Values) (h : ∀ i, mass y i ≤ others y i) :
    ∑ i, exp (height y i) ≤ cap := by
  refine (Finset.sum_le_sum fun i _ => small y i (h i)).trans ?_
  rw [← Finset.sum_div,← Finset.mul_sum]
  change 32*total y / total y ≤ cap
  rw [mul_div_cancel_right₀ _ (total_pos y).ne']
  exact cap_ge

theorem other_sum (y : Values) (i : Index) :
    ∑ j ∈ Finset.univ.erase i, exp (height y j) ≤ 16^2/exp (height y i) := by
  have h (j) (hj : j ∈ Finset.univ.erase i) :
      exp (height y j) ≤ 16 * mass y j / mass y i := by
    rw [exp_height]
    exact div_le_div_of_nonneg_left (mul_nonneg (by norm_num) (mass_pos _ _).le)
      (mass_pos _ _) (mass_le_others _ (Finset.mem_erase.mp hj).1.symm)
  refine (Finset.sum_le_sum h).trans_eq ?_
  rw [← Finset.sum_div,← Finset.mul_sum,others_sum,exp_height]
  have hm := mass_pos y i
  have ho := others_pos y i
  field_simp

theorem extreme {x : ℝ} (hx : 16 ≤ x) : min x limit + 16^2/x ≤ cap := by
  have hx' : 0 < x := by linarith
  have h := limit_ge
  have h' := limit_pos
  unfold cap
  rcases le_total x limit with he|he
  · rw [min_eq_left he]
    field_simp
    nlinarith [mul_nonneg (sub_nonneg.mpr he)
      (sub_nonneg.mpr (mul_le_mul hx h (by norm_num) hx'.le))]
  · rw [min_eq_right he]
    exact add_le_add_right (div_le_div_of_nonneg_left (by norm_num) h' he) _

def allot (p : Plan) (y : Values) (i : Index) :=
  min (exp (height y i)) limit + if 4.25 < height y i then 4.65*p.total else 0

theorem allot_small (p : Plan) (y : Values) {i : Index} (h : mass y i ≤ others y i) :
    allot p y i = exp (height y i) := by
  have he := inside y i h
  rw [allot,ite_eq_right (not_lt.mpr he),add_zero,limit,min_eq_left (exp_le_exp.mpr he)]

/-- All mandatory categorical weights fit in the available interval.
Only a dominant candidate can enter the plain branch. -/
theorem cap_bound {p : Plan} (hp : p.Valid) (y : Values) :
    ∑ i, allot p y i ≤ width p := by
  have hq : 0 ≤ 4.65*p.total := mul_nonneg (by norm_num) hp.total_pos.le
  by_cases hs : ∀ i, mass y i ≤ others y i
  · simp_rw [allot_small p y (hs _)]
    exact (small_sum _ hs).trans (le_add_of_nonneg_right hq)
  push Not at hs
  obtain ⟨i,hi⟩ := hs
  have h₁ : 16 ≤ exp (height y i) := by
    rw [exp_height,le_div_iff₀ (others_pos y i)]
    exact mul_le_mul_of_nonneg_left hi.le (by norm_num)
  have h₂ : (∑ j ∈ Finset.univ.erase i, allot p y j) ≤ 16^2/exp (height y i) := by
    refine le_trans (Finset.sum_le_sum ?_) (other_sum y i)
    intro j hj
    have hj' := (Finset.mem_erase.mp hj).1
    exact (allot_small p y ((mass_le_others y hj').trans
      (hi.le.trans (mass_le_others y hj'.symm)))).le
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),allot,width]
  have h₃ := extreme h₁
  split <;> linarith

end Leave

end GaussianTilts.Paper.Balanced.Wrapper
