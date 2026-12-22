module

public import GaussianTilts.MissWordClip
public import GaussianTilts.PaperIntegerProof
public import GaussianTilts.MissRounding

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Set Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Miss.Word

open Paper

variable {d n u B b : ℕ} {f : E d → ℝ} {R : Fin d → ℝ → ℝ}

def replyRange (d B u : ℕ) := 2+B*d*u

theorem sqrt_le (n : ℕ) : √(n:ℝ) ≤ n := by
  apply Real.sqrt_le_iff.mpr
  exact ⟨by positivity, by exact_mod_cast Nat.le_self_pow (by norm_num : 2 ≠ 0) n⟩

theorem point_norm (x : CodePoint d (u * 2^n)) :
    ‖decodePoint n x‖ ≤ (d:ℝ)*u := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (sqrt_le d) (Nat.cast_nonneg u))
  apply le_of_sq_le_sq _ (by positivity)
  rw [EuclideanSpace.norm_sq_eq,mul_pow,Real.sq_sqrt (by positivity)]
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    pow_le_pow_left₀ (abs_nonneg _) (signed_bound (x i)) 2)
  simpa only [decodePoint,PiLp.toLp_apply,Real.norm_eq_abs,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using hh

theorem abs_le_abs_sub_add_abs (x y : ℝ) : |x| ≤ |x-y| + |y| := by
  simpa using abs_add_le (x-y) y

theorem fits_of_bounded {y : ℝ} (hu : |y| + 1 ≤ u) (n : ℕ) :
    |signedValue n (pack (u*2^n) ⌊(2:ℝ)^n * y⌋) - y| ≤ 1/(2:ℝ)^n := by
  have hi : |(1/(2:ℝ)^n)*(⌊(2:ℝ)^n*y⌋:ℝ)-y| ≤ 1/(2:ℝ)^n := by
    rw [abs_le]
    have hl := Int.floor_le ((2:ℝ)^n*y)
    have hh := Int.lt_floor_add_one ((2:ℝ)^n*y)
    constructor <;> field_simp <;> linarith
  have hb : 1/(2:ℝ)^n ≤ 1 :=
    div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity)
  have h : |(1/(2:ℝ)^n)*(⌊(2:ℝ)^n*y⌋:ℝ)| ≤ u :=
    le_trans (abs_le_abs_sub_add_abs ((1/(2:ℝ)^n)*(⌊(2:ℝ)^n*y⌋:ℝ)) y) (by linarith)
  rw [signed_pack,scaled,stopAt_self h]
  exact hi

theorem table_exists (n u : ℕ) (hf : Lip (√(B:ℝ)) f) (hf₀ : |f 0| ≤ 1) :
    ∃ v : CodePoint d (u*2^n) → Code (replyRange d B u * 2^n), FitsTable n f v := by
  refine ⟨fun x => pack _ ⌊(2:ℝ)^n * f (decodePoint n x)⌋,fun x => fits_of_bounded ?_ n⟩
  have he := hf (decodePoint n x) 0
  rw [sub_zero] at he
  have h' := he.trans (mul_le_mul (sqrt_le B) (point_norm x) (norm_nonneg _) (by positivity))
  unfold replyRange
  push_cast
  linarith [abs_le_abs_sub_add_abs (f (decodePoint n x)) (f 0)]

def output (u b : ℕ) (R : Fin d → ℝ → ℝ) (x : E d) : CodePoint d ((u+1)*2^b) :=
  fun i => pack _ ⌊(2:ℝ)^b * R i (x i)⌋

theorem output_measurable (u : ℕ) (hR : ∀ i, Nearest b (R i)) :
    Measurable (output u b R) := by
  refine Measurable.of_eval fun i => ?_
  have hm := (hR i).1.comp (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) i).measurable
  exact (measurable_of_countable (pack _)).comp ((measurable_const.mul hm).floor)

theorem output_decode (hR : ∀ i, Nearest b (R i)) {x : E d} (hx : ‖x‖ ≤ u) :
    decodePoint b (output u b R x) = roundCoordinates R x := by
  ext i
  have hb : |x i| ≤ u := by
    rw [← congrArg (fun z : E d => z i) (clip_eq hx)]
    exact stopAt_bound _ (by positivity) _
  have hr := (hR i).2.2 (x i)
  have ht : 1/(2*(2:ℝ)^b) ≤ 1 := by
    rw [div_le_iff₀ (by positivity)]
    linarith [one_le_pow₀ (n := b) (by norm_num : (1:ℝ) ≤ 2)]
  have h : |R i (x i)| ≤ (↑(u+1:ℕ):ℝ) := by
    push_cast
    linarith [abs_le_abs_sub_add_abs (R i (x i)) (x i)]
  have he : (1/(2:ℝ)^b)*(⌊(2:ℝ)^b*R i (x i)⌋ : ℝ) = R i (x i) := by
    obtain ⟨z,hz⟩ := (hR i).2.1 (x i)
    rw [hz,mul_div_cancel₀ _ (by positivity),Int.floor_intCast]
    ring
  change signedValue b (pack ((u+1)*2^b) ⌊(2:ℝ)^b * R i (x i)⌋) = R i (x i)
  rw [signed_pack,scaled,he,stopAt_self h]

end GaussianTilts.Miss.Word
