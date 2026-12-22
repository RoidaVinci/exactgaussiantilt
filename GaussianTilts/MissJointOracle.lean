module

public import GaussianTilts.MissJointBlock
public import GaussianTilts.Cap

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Set Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Miss.Joint

open Paper

open Transport
variable {k m : ℕ} {L h R : ℝ}

abbrev Family (k m : ℕ) := Fin k → Space m

def base (y : ℝ) := min (max (4*y) 0) 1

@[fun_prop] theorem base_continuous : Continuous base := by unfold base; fun_prop

theorem base_lip (hL : 4 ≤ L) (x y : ℝ) : |base x - base y| ≤ L * ‖x-y‖ := by
  have h : LipschitzWith 4 (fun t : ℝ => 4*t) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq,← mul_sub,abs_mul,Real.dist_eq]
    norm_num
  have hh := ((h.max_const 0).min_const 1).dist_le_mul x y
  rw [Real.dist_eq,dist_eq_norm_sub] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right (by simpa using hL) (norm_nonneg _))

def signals (L h R : ℝ) (S : Finset (Fin k)) (g : Family k m)
    (x : Space (k*m+1)) : Fin (k+1) → ℝ :=
  Fin.cons (α := fun _ => ℝ) (base (x 0))
    (fun i => if i ∈ S then capPotential L h R (unitDir (g i)) (block i (rest x)) else 0)

def hard (L h R : ℝ) (S : Finset (Fin k)) (g : Family k m) (x : Space (k*m+1)) :=
  Real.log (denom (signals L h R S g x))

def hitsAt (h R : ℝ) (i : Fin k) (x : Space (k*m+1)) : Set (Space m) :=
  {v | block i (rest x) ∈ hiddenCap h R v}

theorem hitsAt_measurable (h R : ℝ) (i : Fin k) :
    MeasurableSet {p : Space m × Space (k*m+1) | p.1 ∈ hitsAt h R i p.2} :=
  by
    have hm : Measurable (fun p : Space m × Space (k*m+1) => (p.1,block (m := m) i (rest p.2))) :=
      measurable_fst.prodMk ((block_continuous (m := m) i).measurable.comp
        (rest_continuous.measurable.comp measurable_snd))
    have ht : Measurable (fun p : Space m × Space (k*m+1) =>
        project (unitDir p.1) (block (m := m) i (rest p.2))) :=
      (continuous_fst.inner (𝕜 := ℝ) continuous_snd).measurable.comp
        ((unitDir_measurable.comp measurable_fst).prodMk hm.snd)
    unfold hitsAt hiddenCap cap
    simp only [Set.mem_ofPred_eq]
    exact (measurableSet_lt measurable_const ht).inter
      (measurableSet_lt hm.snd.norm measurable_const)

theorem hard_lip (hL : 4 ≤ L) (h R : ℝ) (S : Finset (Fin k)) {g : Family k m}
    (hg : ∀ i, ‖unitDir (g i)‖ = 1) : Lip L (hard L h R S g) := by
  have hL' : 0 ≤ L := by linarith
  intro x y
  apply log_lip _ _ (by positivity)
  rw [Fin.sum_univ_succ,mul_pow]
  have hn := join_norm (rest x) (rest y) (x 0) (y 0)
  rw [join_rest,join_rest] at hn
  rw [hn,← blocks_sum (k := k) (m := m),mul_add,Finset.mul_sum]
  apply add_le_add
  · simpa only [signals, Fin.cons_zero, sq_abs,mul_pow] using
      pow_le_pow_left₀ (abs_nonneg _) (base_lip hL (x 0) (y 0)) 2
  · refine Finset.sum_le_sum fun i _ => ?_
    simp only [signals, Fin.cons_succ]
    by_cases hi : i ∈ S
    · have hl := (cap_lipschitz (h := h) (R := R) hL' (hg i)).dist_le_mul
        (block i (rest x)) (block i (rest y))
      rw [Real.dist_eq,Real.coe_toNNReal _ hL',dist_eq_norm_sub] at hl
      simpa only [hi,ite_true,sq_abs,mul_pow] using pow_le_pow_left₀ (abs_nonneg _) hl 2
    · simp only [hi,ite_false,sub_self,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow]
      positivity

theorem hard_formula (L h R : ℝ) (S : Finset (Fin k)) (g : Family k m)
    (x : Space (k*m+1)) :
    hard L h R S g x = Real.log (1 + (bump (base (x 0)) +
      ∑ i ∈ S, bump (capPotential L h R (unitDir (g i)) (block i (rest x))))) := by
  rw [hard,denom,Fin.sum_univ_succ]
  simp [signals, apply_ite bump, bump_zero]

theorem hard_exp (L h R : ℝ) (S : Finset (Fin k)) (g : Family k m)
    (x : Space (k*m+1)) :
    Real.exp (hard L h R S g x) = 1 + (bump (base (x 0)) +
      ∑ i ∈ S, bump (capPotential L h R (unitDir (g i)) (block i (rest x)))) := by
  rw [hard_formula, Real.exp_log]
  exact add_pos_of_pos_of_nonneg zero_lt_one (add_nonneg (bump_nonneg _)
    (Finset.sum_nonneg fun _ _ => bump_nonneg _))

theorem hard_measurable (L h R : ℝ) (S : Finset (Fin k)) :
    Measurable (fun p : Family k m × Space (k*m+1) => hard L h R S p.1 p.2) := by
  simp_rw [hard_formula]
  have hm (i : Fin k) : Measurable (fun p : Family k m × Space (k*m+1) =>
      capPotential L h R (unitDir (p.1 i)) (block i (rest p.2))) := by
    have hu := unitDir_measurable (d := m)
    have hb := block_continuous (m := m) i
    have hr := rest_continuous (d := k*m)
    unfold capPotential project
    fun_prop
  have hb := bump_continuous
  fun_prop

theorem hard_depends (L h R : ℝ) {S : Finset (Fin k)} {g g' : Family k m}
    (hS : ∀ i ∈ S, g i = g' i) : hard L h R S g = hard L h R S g' := by
  ext x
  rw [hard_formula,hard_formula]
  congr 3
  exact Finset.sum_congr rfl fun i hi => by rw [hS i hi]

theorem hard_agrees (L : ℝ) {S T : Finset (Fin k)} {g : Family k m}
    {x : Space (k*m+1)}
    (hh : ∀ i, g i ∈ hitsAt h R i x → (i ∈ S ↔ i ∈ T)) :
    hard L h R S g x = hard L h R T g x := by
  have hs : signals L h R S g x = signals L h R T g x := by
    funext i
    cases i using Fin.cases with
    | zero => simp [signals]
    | succ j =>
      simp only [signals,Fin.cons_succ]
      by_cases hj : g j ∈ hitsAt h R j x
      · simp only [hh j hj]
      · have hz : capPotential L h R (unitDir (g j)) (block j (rest x)) = 0 :=
          cap_vanishes hj
        simp [hz]
  rw [hard,hard,hs]

end GaussianTilts.Miss.Joint
