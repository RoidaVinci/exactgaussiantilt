module
public import GaussianTilts.BalancedRouteMap

@[expose] public section

/-! The pool is scanned one vector at a time. Rejection is irrevocable as soon as the partial sum rules out a positive residual. The selected anchor is examined last. -/

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal BigOperators
noncomputable section
namespace GaussianTilts.Paper.Balanced.Wrapper

open Arc

variable {d : ℕ} {f : E d → ℝ}

open Finset

def perm (a : Fin 16) := Equiv.swap a (15 : Fin 16)
def next (a : Fin 16) (i : ℕ) := perm a ⟨i%16,Nat.mod_lt _ (by decide)⟩

def initialSet (a : Fin 16) (n : ℕ) := (range n).image (next a)

theorem next_apply (a : Fin 16) (j : Fin 16) : next a j = perm a j := by
  unfold next
  congr 1
  exact Fin.ext (Nat.mod_eq_of_lt j.isLt)

theorem next_inj (a : Fin 16) {i j : ℕ} (hi : i < 16) (hj : j < 16)
    (h : next a i = next a j) : i = j := by
  have he := congrArg Fin.val ((perm a).injective h)
  simpa only [Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] using he

theorem next_fresh (a : Fin 16) {n : ℕ} (hn : n < 16) :
    next a n ∉ initialSet a n := by
  intro h
  obtain ⟨j,hj,he⟩ := mem_image.mp h
  have hj' := mem_range.mp hj
  exact hj'.ne (next_inj a (by omega) hn he)

theorem initialSet_card (a : Fin 16) {n : ℕ} (hn : n ≤ 16) : (initialSet a n).card = n := by
  rw [initialSet,card_image_of_injOn,card_range]
  exact fun i hi j hj h => next_inj a ((mem_range.mp hi).trans_le hn)
    ((mem_range.mp hj).trans_le hn) h

theorem initialSet_avoid (a : Fin 16) {n : ℕ} (hn : n < 16) : a ∉ initialSet a n := by
  intro h
  obtain ⟨j,hj,he⟩ := mem_image.mp h
  have hj' := mem_range.mp hj
  have he' : next a 15 = a := by
    change perm a (15 : Fin 16) = _
    simp [perm]
  have := next_inj a (by omega) (by decide : 15 < 16) (he.trans he'.symm)
  omega

theorem initialSet_full (a : Fin 16) : initialSet a 16 = univ :=
  eq_univ_of_card _ (by rw [initialSet_card _ le_rfl,Fintype.card_fin])

def subtotal (f : E d → ℝ) (z : Pool d) (a : Fin 16) (n : ℕ) :=
  ∑ i ∈ initialSet a n, exp (f (z.2 i))
def limitSum (v : ℝ) := 16 * exp (v-4.25)
abbrev examine (f : E d → ℝ) (x : Scene d) (n : ℕ) :=
  subtotal f x.1 x.2.1 n < limitSum (f x.1.1)
def screenFee (f : E d → ℝ) (x : Scene d) :=
  1 + ∑ i ∈ range 16, if examine f x i then 1 else 0

theorem subtotal_meas (hf : Measurable f) (n : ℕ) :
    Measurable (fun x : Scene d => subtotal f x.1 x.2.1 n) :=
  switch (j := fun x : Scene d => x.2.1) (F := fun a x => subtotal f x.1 a n)
    measurable_snd.fst (fun _ => Finset.measurable_sum _ (fun i _ =>
      (hf.comp ((measurable_pi_apply i).comp measurable_fst.snd)).exp))

theorem examine_meas (hf : Measurable f) (n : ℕ) :
    MeasurableSet {x : Scene d | examine f x n} := by
  have hm : Measurable limitSum := by unfold limitSum; fun_prop
  exact measurableSet_lt (subtotal_meas hf n) (hm.comp (hf.comp measurable_fst.fst))

theorem screenFee_meas (hf : Measurable f) : Measurable (screenFee f) := by
  have h (i : ℕ) : Measurable (fun x => if examine f x i then (1:ℕ) else 0) :=
    Measurable.ite (examine_meas hf i) measurable_const measurable_const
  have hm : Measurable (fun x => ∑ i ∈ range 16, if examine f x i then (1:ℕ) else 0) :=
    Finset.measurable_sum _ (fun i _ => h i)
  exact hm.const_add 1

variable (f : E d → ℝ) (x : Scene d)

theorem subtotal_zero : subtotal f x.1 x.2.1 0 = 0 := by simp [subtotal,initialSet]

theorem subtotal_step {n : ℕ} (hn : n < 16) :
    subtotal f x.1 x.2.1 (n+1) =
      subtotal f x.1 x.2.1 n + exp (f (x.1.2 (next x.2.1 n))) := by
  have he : initialSet x.2.1 (n+1) = insert (next x.2.1 n) (initialSet x.2.1 n) := by
    rw [initialSet,initialSet,range_add_one,image_insert]
  rw [subtotal,he,sum_insert (next_fresh _ hn),add_comm]
  rfl

theorem examine_decreasing {m n : ℕ} (h : m ≤ n) (hn : examine f x n) :
    examine f x m := by
  refine lt_of_le_of_lt ?_ hn
  exact sum_le_sum_of_subset_of_nonneg (image_mono _ (range_mono h))
    (fun i _ _ => (exp_pos _).le)

theorem total_eq : subtotal f x.1 x.2.1 16 / 16 = 𝔼 a, exp (f (x.1.2 a)) := by
  rw [subtotal,initialSet_full,Fintype.expect_eq_sum_div_card,Fintype.card_fin]
  norm_num

theorem examine_last : examine f x 16 ↔ high f x.1 := by
  have hp : 0 < 𝔼 a, exp (f (x.1.2 a)) := by
    rw [Fintype.expect_eq_sum_div_card]
    exact div_pos (Finset.sum_pos (fun i _ => exp_pos _) univ_nonempty) (by positivity)
  change subtotal f x.1 x.2.1 16 < _ ↔ 4.25 < f x.1.1 - log (𝔼 a, exp (f (x.1.2 a)))
  rw [lt_sub_comm,log_lt_iff_lt_exp hp,← total_eq f x,div_lt_iff₀ (by norm_num),mul_comm]
  rfl

theorem screenFee_hi : screenFee f x ≤ 17 := by
  unfold screenFee
  have h : (∑ j ∈ range 16, if examine f x j then (1:ℕ) else 0) ≤ ∑ _j ∈ range 16, (1:ℕ) :=
    sum_le_sum (fun _ _ => by split <;> decide)
  simpa using Nat.add_le_add_left h 1

end GaussianTilts.Paper.Balanced.Wrapper
