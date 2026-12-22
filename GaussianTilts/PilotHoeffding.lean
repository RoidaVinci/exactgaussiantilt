module

public import GaussianTilts.PilotCost

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section

namespace GaussianTilts.Pilot

/-! Independent arrays of standard Gaussian seeds. Hoeffding's bound applies
both to the estimated label mean and to the number of failed pilot runs. -/

abbrev seeds (n : ℕ) := Measure.pi (fun _ : Fin n => seedLaw)

variable {X : ℝ → ℝ} {n : ℕ} {τ α : ℝ}

theorem seed_eval_mean (hX : Measurable X) (i : Fin n) :
    (∫ t, X (t i) ∂seeds n) = ∫ z, X z ∂seedLaw := by
  have hm := measurePreserving_eval (fun _ : Fin n => seedLaw) i
  exact (integral_map hm.measurable.aemeasurable hX.aestronglyMeasurable).symm.trans
    (by rw [hm.map_eq])

theorem seed_sum_subgaussian (hX : Measurable X) (hx : ∀ t, X t ∈ Icc (-1:ℝ) 1) (n : ℕ) :
    HasSubgaussianMGF (fun t => (∑ i : Fin n, X (t i)) - (n:ℝ)*(∫ z, X z ∂seedLaw))
      (n:ℝ≥0) (seeds n) := by
  let F : Fin n → (Fin n → ℝ) → ℝ := fun i t => X (t i) - ∫ z, X z ∂seedLaw
  have hI : iIndepFun F (seeds n) :=
    iIndepFun_pi (X := fun _ z => X z - ∫ u, X u ∂seedLaw)
      (μ := fun _ : Fin n => seedLaw) (fun _ => (hX.sub_const _).aemeasurable)
  have hS (i : Fin n) : HasSubgaussianMGF (F i) 1 (seeds n) := by
    have h := hasSubgaussianMGF_of_mem_Icc
      (μ := seeds n) (X := fun t => X (t i)) (hX.comp (measurable_pi_apply i)).aemeasurable
      (Eventually.of_forall fun _ => hx _)
    rw [seed_eval_mean hX] at h
    norm_num [← NNReal.coe_inj] at h
    exact h
  have h := HasSubgaussianMGF.sum_of_iIndepFun hI (s := Finset.univ) (c := fun _ => 1)
    (fun i _ => hS i)
  simpa [F, Finset.sum_sub_distrib] using h

theorem seed_upper_tail (hX : Measurable X) (hx : ∀ t, X t ∈ Icc (-1:ℝ) 1) (hn : 0 < n)
    {ε : ℝ} (hε : 0 ≤ ε) :
    (seeds n).real {t | (n:ℝ)*ε ≤ (∑ i, X (t i)) - (n:ℝ)*(∫ z, X z ∂seedLaw)} ≤
      Real.exp (-(n:ℝ)*ε^2/2) := by
  refine ((seed_sum_subgaussian hX hx n).measure_ge_le
    (show 0 ≤ (n:ℝ)*ε by positivity)).trans_eq ?_
  congr 1
  rw [NNReal.coe_natCast]
  field_simp

theorem seed_lower_tail (hX : Measurable X) (hx : ∀ t, X t ∈ Icc (-1:ℝ) 1) (hn : 0 < n)
    {ε : ℝ} (hε : 0 ≤ ε) :
    (seeds n).real {t | (n:ℝ)*ε ≤ -((∑ i, X (t i)) - (n:ℝ)*(∫ z, X z ∂seedLaw))} ≤
      Real.exp (-(n:ℝ)*ε^2/2) := by
  refine ((seed_sum_subgaussian hX hx n).neg.measure_ge_le
    (show 0 ≤ (n:ℝ)*ε by positivity)).trans_eq ?_
  congr 1
  rw [NNReal.coe_natCast]
  field_simp

theorem seed_average_tail (hX : Measurable X) (hx : ∀ t, X t ∈ Icc (-1:ℝ) 1)
    (hn : 0 < n) {ε : ℝ} (hε : 0 ≤ ε) :
    (seeds n).real {t | ε < |(∑ i, X (t i))/(n:ℝ) - (∫ z, X z ∂seedLaw)|} ≤
      2 * Real.exp (-(n:ℝ)*ε^2/2) := by
  rw [two_mul]
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    (add_le_add (seed_upper_tail hX hx hn hε) (seed_lower_tail hX hx hn hε)))
  intro t ht
  simp only [mem_ofPred_eq, mem_union] at ht ⊢
  have hp : 0 < (n:ℝ) := by positivity
  rcases lt_abs.mp ht with h|h
  · rw [lt_sub_iff_add_lt, lt_div_iff₀ hp] at h
    exact Or.inl (by linarith)
  · rw [lt_neg, sub_lt_iff_lt_add, div_lt_iff₀ hp] at h
    exact Or.inr (by linarith)

def bit (b : Bool) : ℝ := if b then 1 else 0
def average (y : Fin n → Bool) := (∑ i, bit (y i)) / (n:ℝ)

@[fun_prop] theorem bit_measurable : Measurable bit := measurable_of_countable _
@[fun_prop] theorem average_measurable : Measurable (@average n) := by
  unfold average
  fun_prop

theorem bit_bounds (b : Bool) : bit b ∈ Icc (-1:ℝ) 1 := by
  cases b <;> norm_num [bit]

theorem bit_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Y : Ω → Bool} (hY : Measurable Y) :
    (∫ t, bit (Y t) ∂μ) = μ.real {t | Y t = true} := by
  rw [← integral_indicator_one (measurableSet_eq_fun hY measurable_const)]
  simp [indicator, bit]

theorem label_average {Y : ℝ → Bool} (hY : Measurable Y) (hτ : 0 < τ) :
    (seeds (sampleCount τ)).real
      {t | labelTol τ < |average (fun i => Y (t i)) - seedLaw.real {z | Y z = true}|} ≤
        1 / 100 := by
  have hd := labelTol_pos hτ
  rw [← bit_integral hY]
  refine (seed_average_tail (X := fun t => bit (Y t)) (bit_measurable.comp hY)
    (fun _ => bit_bounds _) (sampleCount_pos hτ) hd.le).trans ?_
  refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)) two_exp_neg
  have hc : 36/(labelTol τ)^2 ≤ (sampleCount τ : ℝ) := Nat.le_ceil _
  rw [div_le_iff₀ (by positivity)] at hc
  linarith

theorem seed_bad_majority (hX : Measurable X) (hx : ∀ t, X t ∈ Icc (-1:ℝ) 1)
    (hμ : (∫ z, X z ∂seedLaw) ≤ 1/4) (hα : 0 < α) (hα' : α ≤ 1/4) :
    (seeds (boostCount α)).real {t | (boostCount α:ℝ)/2 ≤ ∑ i, X (t i)} ≤ α := by
  refine (measureReal_mono ?_).trans ((seed_upper_tail hX hx (boostCount_pos hα hα')
    (show (0:ℝ) ≤ 1/4 by norm_num)).trans ?_)
  · intro t ht
    simp only [mem_ofPred_eq] at ht ⊢
    linarith [mul_le_mul_of_nonneg_left hμ (Nat.cast_nonneg (α := ℝ) (boostCount α))]
  · rw [← Real.le_log_iff_exp_le hα]
    have h : 32 * Real.log (1/α) ≤ (boostCount α:ℝ) := Nat.le_ceil _
    rw [one_div, Real.log_inv] at h
    linarith

end GaussianTilts.Pilot
