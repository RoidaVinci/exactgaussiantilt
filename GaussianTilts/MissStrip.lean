module

public import GaussianTilts.Additional
public import GaussianTilts.MissRounding
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Set Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Miss

open Paper

/-! Quantitative mass of a strip with finitely many holes. -/

theorem exp_one_le_three : Real.exp 1 ≤ 3 := by
  have h : 7/8 ≤ Real.exp (-(1/8)) := by linarith [Real.add_one_le_exp (-(1/8))]
  have k := pow_le_pow_left₀ (by norm_num) h 8
  rw [← Real.exp_natCast_mul, show ((8:ℕ):ℝ) * -(1/8) = -1 by norm_num, Real.exp_neg,
    le_inv_comm₀ (by norm_num) (Real.exp_pos _)] at k
  exact k.trans (by norm_num)

def strip : Set ℝ := Icc 1 2

theorem ms_strip : MeasurableSet strip := measurableSet_Icc

theorem strip_pdf {x : ℝ} (hx : x ∈ strip) :
    1/27 ≤ gaussianPDFReal 0 1 x := by
  have hs : √(2*π) ≤ 3 := Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith [Real.pi_lt_four]⟩
  have hn : 1/3 ≤ (√(2*π))⁻¹ := by
    rw [← one_div]
    exact one_div_le_one_div_of_le (by positivity) hs
  have hq : Real.exp 2 ≤ 9 := by
    rw [show (2:ℝ) = 1+1 by norm_num, Real.exp_add]
    nlinarith [exp_one_le_three, Real.exp_pos 1]
  have ht : 1/9 ≤ Real.exp (-x^2/2) := by
    have hh : -2 ≤ -x^2/2 := by
      have := hx.1
      have h' := hx.2
      nlinarith
    refine le_trans ?_ (Real.exp_le_exp.mpr hh)
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) hq
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  exact (show (1:ℝ)/27 = 1/3 * (1/9) by norm_num).le.trans
    (mul_le_mul hn ht (by norm_num) (by positivity))

theorem strip_prob {s : Set ℝ} (hs : MeasurableSet s) (h : s ⊆ strip) :
    volume.real s / 27 ≤ seedLaw.real s := by
  have hs' : volume s ≠ ∞ :=
    ne_top_of_le_ne_top (show volume strip ≠ ∞ by unfold strip; finiteness) (measure_mono h)
  have hi := setIntegral_mono_on (μ := volume)
    (integrableOn_const (C := (1:ℝ)/27) hs')
    (integrable_gaussianPDFReal 0 1).integrableOn hs fun _ hx => strip_pdf (h hx)
  rw [setIntegral_const, smul_eq_mul] at hi
  rw [seedLaw, gaussian_real_density]
  linarith

theorem strip_lower : (1:ℝ)/27 ≤ seedLaw.real strip := by
  have hi := strip_prob ms_strip Subset.rfl
  norm_num [strip] at hi ⊢
  exact hi

variable {d M : ℕ} {A : Set ℝ} {δ : ℝ}

def spacing (M : ℕ) : ℝ := 1 / (8 * (M:ℝ))

theorem spacing_pos (hM : 1 ≤ M) : 0 < spacing M := by
  have : 0 < (M:ℝ) := by positivity
  unfold spacing
  positivity

/-- Only sites near the monitored strip are counted. The alphabet itself may be infinite. -/
def Sparse (A : Set ℝ) (M : ℕ) : Prop :=
  A.Nonempty ∧ ∃ K : Finset ℝ, K.card ≤ 2*M ∧
    ∀ a ∈ A, 1 - spacing M < a → a < 2 + spacing M → a ∈ K

def gaps (A : Set ℝ) (δ : ℝ) := strip ∩ {x | δ ≤ Metric.infDist x A}

theorem ms_gaps (A : Set ℝ) (δ : ℝ) : MeasurableSet (gaps A δ) :=
  ms_strip.inter (measurableSet_le measurable_const
    (Metric.lipschitz_infDist_pt A).continuous.measurable)

theorem gaps_lower (hM : 1 ≤ M) (hA : Sparse A M) :
    (1:ℝ)/54 ≤ seedLaw.real (gaps A (spacing M)) := by
  obtain ⟨hne,K,hK,hs⟩ := hA
  have hδ := spacing_pos hM
  let B := fun a : ℝ => Ioo (a-spacing M) (a+spacing M) ∩ strip
  let U := ⋃ a ∈ K, B a
  have hU : U ⊆ strip := iUnion₂_subset fun _ _ => inter_subset_right
  have hmu : MeasurableSet U :=
    K.measurableSet_biUnion fun _ _ => measurableSet_Ioo.inter ms_strip
  have hvol : volume.real U ≤ 1/2 := by
    have hle (a : ℝ) : volume.real (B a) ≤ 2 * spacing M := by
      refine (measureReal_mono inter_subset_left).trans ?_
      rw [Real.volume_real_Ioo]
      exact max_le (by linarith) (by positivity)
    calc
      _ ≤ ∑ a ∈ K, volume.real (B a) := measureReal_biUnion_finset_le K B
      _ ≤ ∑ _a ∈ K, 2 * spacing M := Finset.sum_le_sum fun a _ => hle a
      _ = K.card * (2 * spacing M) := by simp
      _ ≤ (2*(M:ℝ)) * (2 * spacing M) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hK) (by positivity)
      _ = 1/2 := by
        have : 0 < (M:ℝ) := by positivity
        unfold spacing
        field_simp
        ring
  have hsub : strip \ U ⊆ gaps A (spacing M) := by
    rintro x ⟨hx,hx'⟩
    refine ⟨hx, (Metric.le_infDist hne).mpr ?_⟩
    intro y hy
    rw [Real.dist_eq]
    by_contra! hlt
    obtain ⟨h1,h2⟩ := abs_lt.mp hlt
    have hy' := hs y hy (by linarith [hx.1]) (by linarith [hx.2])
    exact hx' (mem_iUnion₂.mpr ⟨y,hy',⟨by constructor <;> linarith,hx⟩⟩)
  refine le_trans ?_ (measureReal_mono hsub)
  refine le_trans ?_ (strip_prob (ms_strip.diff hmu) sdiff_subset)
  rw [measureReal_sdiff hU hmu (by unfold strip; finiteness)]
  have : volume.real strip = 1 := by norm_num [strip]
  linarith

def coordEvent (i : Fin d) (s : Set ℝ) : Set (E d) := (fun x : E d => x i) ⁻¹' s

theorem ms_coord (i : Fin d) {s : Set ℝ} (hs : MeasurableSet s) :
    MeasurableSet (coordEvent i s) :=
  hs.preimage (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) i).measurable

theorem coordProb (i : Fin d) {s : Set ℝ} (hs : MeasurableSet s) :
    (gaussian d).real (coordEvent i s) = seedLaw.real s := by
  rw [gaussian, ← map_pi_eq_stdGaussian, measureReal_def, Measure.map_apply
    (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).measurable (ms_coord i hs)]
  exact (measurePreserving_eval (fun _ : Fin d => seedLaw) i).measureReal_preimage
    hs.nullMeasurableSet

theorem coordProd {i j : Fin d} (hij : i ≠ j)
    {s t : Set ℝ} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    (gaussian d).real (coordEvent i s ∩ coordEvent j t) = seedLaw.real s * seedLaw.real t := by
  let μ := fun _ : Fin d => seedLaw
  have hi := (iIndepFun_pi (μ := μ) (X := fun _ => id)
    (fun _ => aemeasurable_id)).indepFun hij
  rw [gaussian, ← map_pi_eq_stdGaussian, measureReal_def, Measure.map_apply
    (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).measurable
    ((ms_coord i hs).inter (ms_coord j ht))]
  change ((Measure.pi μ) (((fun ω => id (ω i)) ⁻¹' s) ∩ ((fun ω => id (ω j)) ⁻¹' t))).toReal = _
  rw [show (Measure.pi μ) _ = _ from hi.measure_inter_preimage_eq_mul s t hs ht,
    ENNReal.toReal_mul]
  exact congrArg₂ _ ((measurePreserving_eval μ i).measureReal_preimage hs.nullMeasurableSet)
    ((measurePreserving_eval μ j).measureReal_preimage ht.nullMeasurableSet)

theorem strip_gaps (hM : 1 ≤ M) (hA : Sparse A M) (i j : Fin d) :
    (1:ℝ)/1458 ≤ (gaussian d).real
      (coordEvent i strip ∩ coordEvent j (gaps A (spacing M))) := by
  by_cases hij : i = j
  · subst j
    have hsub : coordEvent i (gaps A (spacing M)) ⊆ coordEvent i strip :=
      preimage_mono inter_subset_left
    rw [inter_eq_self_of_subset_right hsub, coordProb i (ms_gaps _ _)]
    exact (show (1:ℝ)/1458 ≤ 1/54 by norm_num).trans (gaps_lower hM hA)
  · rw [coordProd hij ms_strip (ms_gaps _ _)]
    exact (show (1:ℝ)/1458 = (1/27) * (1/54) by norm_num).le.trans
      (mul_le_mul strip_lower (gaps_lower hM hA) (by norm_num) measureReal_nonneg)

end GaussianTilts.Miss
