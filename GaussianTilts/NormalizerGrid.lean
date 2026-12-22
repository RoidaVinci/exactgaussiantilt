module

public import GaussianTilts.Basic

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Normalizer

/-! The normalizer grid, cell multiplicities and deterministic weights. -/

def copies (k : ℕ) := (k+1)^2
def rem (B : ℝ) (k : ℕ) := max (B-k) 0
def beta (B : ℝ) (k : ℕ) := Real.sqrt (rem B k / B)
def accuracy (k : ℕ) : ℝ := 1 / (8 * (copies k : ℝ))

abbrev Cell (B : ℝ) := Σ k : Fin ⌈B⌉₊, Fin (copies k)
abbrev Table (B : ℝ) := Cell B → unitInterval

variable {B : ℝ}

def index (i : Cell B) := i.1.val
def weight (i : Cell B) := 1 / (copies (index i) : ℝ)
def A (B : ℝ) (a : Table B) := ∑ i, weight i * (a i : ℝ)

theorem copies_pos (k : ℕ) : 0 < copies k := by unfold copies; positivity
theorem copies_coe_pos (k : ℕ) : 0 < (copies k : ℝ) := by exact_mod_cast copies_pos k
theorem copies_one (k : ℕ) : 1 ≤ (copies k : ℝ) := by exact_mod_cast copies_pos k

theorem accuracy_pos (k : ℕ) : 0 < accuracy k := by
  have := copies_coe_pos k
  unfold accuracy
  positivity

theorem accuracy_small (k : ℕ) : accuracy k ≤ 1/4 := by
  have := copies_coe_pos k
  rw [accuracy,div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith [copies_one k]

theorem accuracy_le (k : ℕ) : accuracy k ≤ 1 := (accuracy_small k).trans (by norm_num)

theorem index_lt (i : Cell B) : (index i : ℝ) < B := Nat.lt_ceil.mp i.1.isLt

theorem weight_pos (i : Cell B) : 0 < weight i := one_div_pos.mpr (copies_coe_pos _)

theorem weight_le (i : Cell B) : weight i ≤ 1 :=
  (div_le_one (copies_coe_pos _)).mpr (copies_one _)

theorem rem_nonneg (B : ℝ) (k : ℕ) : 0 ≤ rem B k := le_max_right _ _

theorem rem_le (hB : 0 ≤ B) (k : ℕ) : rem B k ≤ B :=
  max_le (sub_le_self _ (Nat.cast_nonneg _)) hB

theorem rem_eq (i : Cell B) : rem B (index i) = B - index i :=
  max_eq_left (sub_nonneg.mpr (index_lt i).le)

theorem rem_antitone (B : ℝ) : Antitone (rem B) := by
  intro i j hij
  exact max_le_max (sub_le_sub_left (Nat.cast_le.mpr hij) _) le_rfl

theorem rem_increment (B : ℝ) (k : ℕ) : rem B k - rem B (k+1) ≤ 1 := by
  unfold rem
  push_cast
  have := le_max_left (B-((k:ℝ)+1)) 0
  have := le_max_right (B-((k:ℝ)+1)) 0
  rw [sub_le_iff_le_add]
  exact max_le (by linarith) (by linarith)

theorem beta_nonneg (B : ℝ) (k : ℕ) : 0 ≤ beta B k := Real.sqrt_nonneg _

theorem beta_zero (hB : 0 < B) : beta B 0 = 1 := by
  simp [beta,rem,max_eq_left hB.le, div_self hB.ne']

theorem beta_end (B : ℝ) : beta B ⌈B⌉₊ = 0 := by
  simp [beta,rem,max_eq_right (sub_nonpos.mpr (Nat.le_ceil B))]

theorem beta_le (hB : 0 < B) (k : ℕ) : beta B k ≤ 1 := by
  rw [beta,Real.sqrt_le_one]
  exact (div_le_one hB).mpr (rem_le hB.le k)

theorem beta_antitone (hB : 0 ≤ B) : Antitone (beta B) := by
  intro i j hij
  exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (rem_antitone B hij) hB)

theorem beta_sq (hB : 0 < B) (k : ℕ) : beta B k ^ 2 * B = rem B k := by
  rw [beta, Real.sq_sqrt (div_nonneg (rem_nonneg _ _) hB.le), div_mul_cancel₀ _ hB.ne']

theorem beta_scale (hB : 0 < B) (k : ℕ) :
    beta B k * √B = √(rem B k) := by
  rw [beta,← Real.sqrt_mul (div_nonneg (rem_nonneg _ _) hB.le),div_mul_cancel₀ _ hB.ne']

theorem sum_cells (f : ℕ → ℝ) :
    (∑ i : Cell B, f (index i)) =
      ∑ k ∈ Finset.range ⌈B⌉₊, (copies k : ℝ) * f k := by
  rw [Fintype.sum_sigma,← Fin.sum_univ_eq_sum_range]
  simp only [index,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem sum_weighted (f : ℕ → ℝ) :
    (∑ i : Cell B, weight i * f (index i)) = ∑ k ∈ Finset.range ⌈B⌉₊, f k := by
  refine (sum_cells (B := B) (fun k => (1/(copies k : ℝ))*f k)).trans ?_
  refine Finset.sum_congr rfl fun k _ => ?_
  have := copies_coe_pos k
  field_simp

theorem sum_weight (B : ℝ) : (∑ i : Cell B, weight i) = ⌈B⌉₊ := by
  simpa using sum_weighted (B := B) (fun _ => 1)

theorem sum_weight_sq (B : ℝ) : ∑ i : Cell B, weight i ^ 2 ≤ 2 := by
  let g := fun k : ℕ => 1 / ((k:ℝ)+1)
  have h (k : ℕ) : 1 / (copies k : ℝ) ≤ 2 * (g k - g (k+1)) := by
    unfold g copies
    push_cast
    field_simp
    linarith
  simp only [sq,weight]
  refine (sum_weighted (B := B) (fun k => 1 / (copies k : ℝ))).trans_le ?_
  refine (Finset.sum_le_sum (fun k _ => h k)).trans ?_
  rw [← Finset.mul_sum, Finset.sum_range_sub']
  have hg : 0 ≤ g ⌈B⌉₊ := by unfold g; positivity
  have h0 : g 0 = 1 := by norm_num [g]
  linarith

theorem A_measurable (B : ℝ) : Measurable (A B) :=
  Finset.measurable_sum _ (f := fun i (a : Table B) => weight i * (a i : ℝ))
    (fun i _ => measurable_const.mul ((measurable_pi_apply i).subtypeVal))

theorem A_nonneg (a : Table B) : 0 ≤ A B a :=
  Finset.sum_nonneg fun i _ => mul_nonneg (weight_pos i).le (a i).property.1

theorem A_le (a : Table B) : A B a ≤ (⌈B⌉₊ : ℝ) :=
  (Finset.sum_le_sum (fun i _ => mul_le_of_le_one_right (weight_pos i).le
    (a i).property.2)).trans_eq (sum_weight B)

theorem A_integrable (μ : Measure (Table B)) [IsFiniteMeasure μ] : Integrable (A B) μ := by
  refine (integrable_const (μ := μ) (⌈B⌉₊ : ℝ)).mono' (A_measurable B).aestronglyMeasurable ?_
  exact Eventually.of_forall fun a => (Real.norm_of_nonneg (A_nonneg a)).trans_le (A_le a)

end GaussianTilts.Normalizer
