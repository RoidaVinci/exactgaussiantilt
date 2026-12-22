module

public import GaussianTilts.Additional
public import GaussianTilts.PaperMinimax

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Set Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Miss.Word

open Paper

variable {d n M u : ℕ}

def stopAt (a x : ℝ) := min (max x (-a)) a

theorem stopAt_bound (a : ℝ) (ha : 0 ≤ a) (x : ℝ) : |stopAt a x| ≤ a := by
  rw [abs_le]
  exact ⟨le_min (le_max_right _ _) (by linarith),min_le_right _ _⟩

theorem stopAt_self {a x : ℝ} (h : |x| ≤ a) : stopAt a x = x := by
  rw [stopAt,max_eq_left (abs_le.mp h).1,min_eq_left (abs_le.mp h).2]

theorem stopAt_lip (a x y : ℝ) : ‖stopAt a x - stopAt a y‖ ≤ ‖x-y‖ := by
  have hl : LipschitzWith 1 (stopAt a) :=
    ((LipschitzWith.id).max_const (-a)).min_const a
  simpa only [dist_eq_norm_sub,NNReal.coe_one,one_mul] using hl.dist_le_mul x y

def clip (u : ℕ) (x : E d) : E d :=
  WithLp.toLp 2 (fun i => stopAt u (x i))

theorem clip_lip (u : ℕ) (x y : E d) : ‖clip u x - clip u y‖ ≤ ‖x-y‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
  exact Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (stopAt_lip u (x i) (y i)) _

theorem clip_eq {x : E d} (hx : ‖x‖ ≤ u) : clip u x = x := by
  ext i
  apply stopAt_self
  refine le_trans ?_ hx
  rw [← Real.norm_eq_abs]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [EuclideanSpace.norm_sq_eq]
  exact Finset.single_le_sum (f := fun j => ‖x j‖^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

theorem clip_input {L : ℝ} {f : E d → ℝ} (u : ℕ) (hL : 0 ≤ L) (hf : Lip L f) :
    Lip L (f ∘ clip u) :=
  fun x y => (hf _ _).trans (mul_le_mul_of_nonneg_left (clip_lip u x y) hL)

/-- A signed integer clipped to the range [-M,M], offset by M. -/
def pack (M : ℕ) (z : ℤ) : Code M :=
  ⟨min (2*M) (z+(M:ℤ)).toNat,by omega⟩

theorem pack_cast {z : ℤ} (hl : -(M:ℤ) ≤ z) (hu : z ≤ M) :
    ((pack M z).val : ℝ) - M = z := by
  have he : ((pack M z).val : ℤ) - M = z := by unfold pack; simp only; omega
  exact_mod_cast he

theorem signed_pack (n M : ℕ) (z : ℤ) :
    signedValue n (pack M z) =
      stopAt ((1/(2:ℝ)^n)*M) ((1/(2:ℝ)^n)*(z:ℝ)) := by
  let a := 1/(2:ℝ)^n
  have ha : 0 ≤ a := by unfold a; positivity
  change a * (↑(pack M z).val-M) = stopAt (a*M) (a*z)
  rcases le_total z (-(M:ℤ)) with h | h
  · have he : (pack M z).val = 0 := by unfold pack; simp only; omega
    have hl : (z:ℝ) ≤ -(M:ℝ) := by exact_mod_cast h
    have ht := mul_le_mul_of_nonneg_left hl ha
    rw [mul_neg] at ht
    rw [he,stopAt,max_eq_right ht,min_eq_left (neg_le_self (by positivity))]
    simp
  rcases le_total z (M:ℤ) with h' | h'
  · have hb : |(z:ℝ)| ≤ M := by
      exact abs_le.mpr ⟨by exact_mod_cast h,by exact_mod_cast h'⟩
    rw [pack_cast h h',stopAt_self (by
      rw [abs_mul,abs_of_nonneg ha]; exact mul_le_mul_of_nonneg_left hb ha)]
  · have he : (pack M z).val = 2*M := by unfold pack; simp only; omega
    have hl : (M:ℝ) ≤ z := by exact_mod_cast h'
    rw [he,stopAt,min_eq_right ((mul_le_mul_of_nonneg_left hl ha).trans (le_max_left _ _))]
    push_cast
    ring

theorem scaled (u n : ℕ) : (1/(2:ℝ)^n) * (↑(u*2^n : ℕ) : ℝ) = u := by
  push_cast
  field_simp

theorem signed_bound (x : Code (u * 2^n)) : |signedValue n x| ≤ u := by
  have hu : (x.val : ℝ) ≤ 2 * (↑(u * 2^n : ℕ) : ℝ) := by
    exact_mod_cast (Nat.le_of_lt_succ x.isLt)
  rw [signedValue,abs_mul,abs_of_pos (by positivity : 0 < 1/(2:ℝ)^n)]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) (scaled u n).le
  rw [abs_le]
  constructor <;> linarith [(Nat.cast_nonneg (α := ℝ) x.val)]

def gridPoint (n : ℕ) (z : Fin d → ℤ) : E d :=
  WithLp.toLp 2 (fun i => (1/(2:ℝ)^n)*(z i : ℝ))

theorem query_decode (u n : ℕ) (z : Fin d → ℤ) :
    decodePoint n (pack (u * 2^n) ∘ z) = clip u (gridPoint n z) := by
  ext i
  change signedValue n (pack (u*2^n) (z i)) = stopAt u ((1/(2:ℝ)^n)*(z i : ℝ))
  rw [signed_pack,scaled]

end GaussianTilts.Miss.Word
