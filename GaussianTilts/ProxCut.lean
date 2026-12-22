module

public import GaussianTilts.ProxStationary

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Paper.Prox

open Pilot
open scoped MeasureTheory

def clip (n : ℕ) (t : ℝ) := max (-(n:ℝ)) (min t (n:ℝ))

theorem clip_bound (n : ℕ) (t : ℝ) : |clip n t| ≤ n :=
  abs_le.mpr ⟨le_max_left _ _,max_le (by simp) (min_le_right _ _)⟩

theorem clip_dist (n : ℕ) (t s : ℝ) : |clip n t - clip n s| ≤ |t-s| := by
  have h (a b c : ℝ) : |max c a - max c b| ≤ |a-b| := by
    simp only [max_def]
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith [le_abs_self (a-b),neg_le_abs (a-b)]
  have g (a b c : ℝ) : |min a c - min b c| ≤ |a-b| := by
    simp only [min_def]
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith [le_abs_self (a-b),neg_le_abs (a-b)]
  exact (h _ _ _).trans (g _ _ _)

theorem clip_le (n : ℕ) (s : ℝ) : |clip n s| ≤ |s| := by
  have h : clip n 0 = 0 := by simp [clip]
  simpa only [h,sub_zero] using clip_dist n s 0

theorem clip_eventually (t : ℝ) : ∀ᶠ n : ℕ in atTop, clip n t = t := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop |t|)] with n hn
  obtain ⟨h₁,h₂⟩ := abs_le.mp hn
  rw [clip,min_eq_left h₂,max_eq_right h₁]

theorem clip_lim (t : ℝ) : Tendsto (fun n => clip n t) atTop (𝓝 t) :=
  tendsto_const_nhds.congr' ((clip_eventually t).mono fun _ h => h.symm)

variable {X : Type} [MeasurableSpace X] {μ : Measure X} {f : X → ℝ}

theorem clip_bm (hf : Measurable f) (n : ℕ) : BM (fun x => clip n (f x)) :=
  ⟨by unfold clip; fun_prop,n,fun _ => clip_bound _ _⟩

theorem clip_int (hf : Measurable f) (hi : Integrable f μ) :
    Tendsto (fun n => ∫ x, clip n (f x) ∂μ) atTop (𝓝 (∫ x, f x ∂μ)) := by
  refine tendsto_integral_of_dominated_convergence (fun x => |f x|)
    (fun n => (clip_bm hf n).meas.aestronglyMeasurable) hi.abs
    (fun n => Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => clip_lim _)
  rw [Real.norm_eq_abs]
  exact clip_le _ _

theorem clip_sq_int (hf : Measurable f) (hi : MemLp f 2 μ) :
    Tendsto (fun n => ∫ x, clip n (f x)^2 ∂μ) atTop (𝓝 (∫ x, (f x)^2 ∂μ)) := by
  refine tendsto_integral_of_dominated_convergence (fun x => f x ^ 2)
    (fun n => (clip_bm hf n).sq.meas.aestronglyMeasurable) hi.integrable_sq
    (fun n => Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => (clip_lim _).pow 2)
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  exact sq_le_sq.mpr (clip_le _ _)

theorem clip_var [IsProbabilityMeasure μ] (hf : Measurable f) (hi : MemLp f 2 μ) :
    Tendsto (fun n => Var[fun x => clip n (f x); μ]) atTop (𝓝 (Var[f; μ])) := by
  rw [variance_eq_sub hi]
  have he (n : ℕ) := (clip_bm hf n).variance (μ := μ)
  simp_rw [he]
  exact (clip_sq_int hf hi).sub ((clip_int hf (hi.integrable (by norm_num))).pow 2)

end GaussianTilts.Paper.Prox
