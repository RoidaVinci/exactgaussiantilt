module

public import GaussianTilts.MissSparse

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Set Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Miss

open Paper

variable {d M : ℕ} {L : ℝ} {A : Fin d → Set ℝ}

theorem gapsSum_bounds (A : Fin d → Set ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    (x : E d) : 0 ≤ gapsSum A δ x ∧ gapsSum A δ x ≤ d * δ := by
  constructor
  · exact Finset.sum_nonneg fun _ _ => gap_nonneg _ hδ _
  · calc
      _ ≤ ∑ _i : Fin d, δ := Finset.sum_le_sum fun _ _ => min_le_right _ _
      _ = _ := by simp

theorem average_gaps (i : Fin d) (hM : 1 ≤ M) (hA : ∀ j, Sparse (A j) M)
    (c : ℝ) (hc : 0 ≤ c) {f : E d → ℝ} (hf : Integrable f (gaussian d))
    (hn : ∀ x, 0 ≤ f x) (he : ∀ x ∈ coordEvent i strip, f x = c * gapsSum A (spacing M) x) :
    c * (d * spacing M) / 1458 ≤ ∫ x, f x ∂gaussian d := by
  let W (j : Fin d) := coordEvent i strip ∩ coordEvent j (gaps (A j) (spacing M))
  let Y := fun j : Fin d => (W j).indicator (fun _ => c * spacing M)
  have hδ := spacing_pos hM
  have hm (j : Fin d) : MeasurableSet (W j) :=
    (ms_coord i ms_strip).inter (ms_coord j (ms_gaps _ _))
  have hy (j : Fin d) : Integrable (Y j) (gaussian d) :=
    (integrable_const _).indicator (hm j)
  have hle (j : Fin d) : (c * spacing M)/1458 ≤ ∫ x, Y j x ∂gaussian d := by
    unfold Y
    rw [integral_indicator (hm j),setIntegral_const,smul_eq_mul]
    exact (show c * spacing M / 1458 = 1/1458 * (c * spacing M) by ring).le.trans
      (mul_le_mul_of_nonneg_right (strip_gaps hM (hA j) i j) (by positivity))
  calc
    _ = ∑ _j : Fin d, (c * spacing M)/1458 := by simp; ring
    _ ≤ ∑ j : Fin d, ∫ x, Y j x ∂gaussian d := Finset.sum_le_sum fun j _ => hle j
    _ = ∫ x, ∑ j : Fin d, Y j x ∂gaussian d :=
      (integral_finsetSum _ (fun j _ => hy j)).symm
    _ ≤ _ := by
      refine integral_mono (integrable_finsetSum _ (fun j _ => hy j)) hf ?_
      intro x
      by_cases hx : x ∈ coordEvent i strip
      · rw [he x hx,gapsSum,Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ => ?_
        unfold Y
        by_cases hw : x ∈ W j
        · rw [indicator_of_mem hw]
          exact mul_le_mul_of_nonneg_left (le_min hw.2.2 le_rfl) hc
        · rw [indicator_of_notMem hw]
          exact mul_nonneg hc (gap_nonneg _ hδ.le _)
      · refine le_trans ?_ (hn x)
        refine Finset.sum_nonpos fun j _ => ?_
        exact (indicator_of_notMem (show x ∉ W j from fun h => hx h.1) _).le

/-- Averaging clipped coordinate distances retains the square-root dependence on
dimension. This avoids a tail estimate for the number of missed grid coordinates. -/
theorem sparse_witness (i : Fin d) (hL : 1 ≤ L) (hM : 1 ≤ M)
    (hA : ∀ j, Sparse (A j) M) :
    ∃ f, Witness i L (min 1 (L * √d / M)) f ∧
      ∀ x : E d, (∀ j, x j ∈ A j) → f x = 0 := by
  have hd : 0 < d := Nat.zero_lt_of_lt i.isLt
  have hd' : 0 < (d:ℝ) := by positivity
  have hm : 0 < (M:ℝ) := by positivity
  have hl := zero_le_one.trans hL
  have hδ := spacing_pos hM
  let θ := min 1 (L * √d / M)
  let c := θ * M / d
  have hθ : 0 ≤ θ := by unfold θ; positivity
  have hc : 0 ≤ c := by unfold c; positivity
  have hc₁ : c * √d ≤ L := by
    have ht : θ * (M:ℝ) ≤ L * √d := (le_div_iff₀ hm).mp (min_le_right _ _)
    unfold c
    rw [div_mul_eq_mul_div,div_le_iff₀ hd']
    refine (mul_le_mul_of_nonneg_right ht (Real.sqrt_nonneg _)).trans ?_
    rw [mul_assoc, Real.mul_self_sqrt hd'.le]
  have hc₂ : c * (d * spacing M) = θ/8 := by
    unfold c spacing
    field_simp
  let h := fun x : E d => c * gapsSum A (spacing M) x
  have hn (x : E d) : 0 ≤ h x :=
    mul_nonneg hc (gapsSum_bounds _ hδ.le x).1
  have hu (x : E d) : h x ≤ 1/2 := by
    refine (mul_le_mul_of_nonneg_left (gapsSum_bounds A hδ.le x).2 hc).trans ?_
    rw [hc₂]
    linarith [show θ ≤ 1 from min_le_left _ _]
  have hh : Lip L h := by
    intro x y
    unfold h
    rw [← mul_sub,abs_mul,abs_of_nonneg hc]
    refine (mul_le_mul_of_nonneg_left (gapsSum_lip A (spacing M) x y) hc).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hc₁ (norm_nonneg _)
  let f := signal i h
  have hf : Lip L f := signal_lip hL i hh
  have hb (x : E d) : 0 ≤ f x ∧ f x ≤ 1 :=
    ⟨signal_nonneg i hn x,(min_le_right _ _).trans ((hu x).trans (by norm_num))⟩
  refine ⟨f,⟨hf,hb,signal_vanish i hn,?_⟩,?_⟩
  · refine le_trans ?_ (average_gaps i hM hA c hc (bounded_integrable hl hf hb)
      (fun x => (hb x).1) (signal_strip i hu))
    rw [hc₂]
    change θ / 11664 ≤ _
    linarith
  · intro x hx
    have he : h x = 0 := by
      have he (j : Fin d) : gap (A j) (spacing M) (x j) = 0 := by
        rw [gap,Metric.infDist_zero_of_mem (hx j),min_eq_left hδ.le]
      simp [h,gapsSum,he]
    exact le_antisymm ((min_le_right _ (h x)).trans he.le) (hb x).1

end GaussianTilts.Miss
