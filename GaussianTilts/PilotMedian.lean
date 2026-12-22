module

public import GaussianTilts.PilotHoeffding

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section

namespace GaussianTilts.Pilot

/-! The lower sample median is written as a finite maximum of minima, which
also gives measurability for free. Ties are permitted. -/

abbrev Majority (n : ℕ) := {s : Finset (Fin n) // n < 2*s.card}

def median {n : ℕ} (y : Fin n → ℝ) :=
  ⨆ s : Majority n, ⨅ i : s.val, y i.val

@[fun_prop] theorem median_measurable (n : ℕ) : Measurable (@median n) :=
  Measurable.iSup fun _ => Measurable.iInf fun i => measurable_pi_apply i.val

def failure (m τ x : ℝ) : ℝ := if τ < |x-m| then 1 else 0

theorem failure_meas (m τ : ℝ) : Measurable (failure m τ) :=
  Measurable.ite (measurableSet_lt measurable_const (measurable_id.sub_const _).abs)
    measurable_const measurable_const

theorem failure_bounds (m τ x : ℝ) : failure m τ x ∈ Icc (-1:ℝ) 1 := by
  unfold failure
  split <;> norm_num

theorem failure_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} (hX : Measurable X) (m τ : ℝ) :
    (∫ t, failure m τ (X t) ∂μ) = μ.real {t | τ < |X t - m|} := by
  rw [← integral_indicator_one (measurableSet_lt measurable_const (hX.sub_const _).abs)]
  simp [indicator, failure]

variable {m τ α : ℝ} {n : ℕ}

theorem median_good {y : Fin n → ℝ}
    (h : (∑ i, failure m τ (y i)) < (n:ℝ)/2) :
    |median y - m| ≤ τ := by
  let B := fun i => τ < |y i - m|
  let bad := Finset.univ.filter B
  let good := Finset.univ.filter (fun i => ¬B i)
  have hbad : 2*bad.card < n := by
    unfold failure at h
    rw [Finset.sum_boole] at h
    have hh : 2 * (bad.card : ℝ) < n := by
      unfold bad B
      linarith
    exact_mod_cast hh
  have htot : bad.card + good.card = n := by
    rw [show bad.card + good.card = Finset.univ.card from
      Finset.card_filter_add_card_filter_not B, Finset.card_univ, Fintype.card_fin]
  have hg : n < 2*good.card := by omega
  let G : Majority n := ⟨good,hg⟩
  have : Nonempty (Majority n) := ⟨G⟩
  rw [abs_le]
  constructor
  · rw [le_sub_iff_add_le]
    have hgood : Nonempty G.val := Finset.nonempty_coe_sort.mpr
      (Finset.card_pos.mp (show 0 < good.card by omega))
    refine le_trans ?_ (le_ciSup (finite_range _).bddAbove G)
    refine le_ciInf fun i => ?_
    have hi : |y i.val - m| ≤ τ := not_lt.mp (Finset.mem_filter.mp i.property).2
    linarith [(abs_le.mp hi).1]
  · rw [sub_le_iff_le_add]
    refine ciSup_le fun s => ?_
    have hs : ∃ i : s.val, ¬B i.val := by
      by_contra! hc
      have hsub : s.val ⊆ bad := fun i hi =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc ⟨i,hi⟩⟩
      have := Finset.card_le_card hsub
      have := s.property
      omega
    obtain ⟨i,hi⟩ := hs
    have he : |y i.val - m| ≤ τ := not_lt.mp hi
    refine (ciInf_le (finite_range _).bddBelow i).trans ?_
    linarith [(abs_le.mp he).2]

theorem median_confidence {X : ℝ → ℝ} (hX : Measurable X)
    (hμ : seedLaw.real {t | τ < |X t - m|} ≤ 1/4) (hα : 0 < α) (hα' : α ≤ 1/4) :
    (seeds (boostCount α)).real {t | τ < |median (fun i => X (t i)) - m|} ≤ α := by
  rw [← failure_integral hX] at hμ
  refine (measureReal_mono ?_).trans (seed_bad_majority
    ((failure_meas m τ).comp hX) (fun _ => failure_bounds _ _ _) hμ hα hα')
  intro t ht
  simp only [mem_ofPred_eq, Function.comp_apply] at ht ⊢
  exact le_of_not_gt fun hc => (not_le.mpr ht)
    (median_good (y := fun i => X (t i)) hc)

end GaussianTilts.Pilot
