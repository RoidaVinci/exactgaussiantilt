module

public import GaussianTilts.BalancedLattice

@[expose] public section

/-! Convex comparison of two finite Gibbs laws. Holley's inequality on
the positive-index lattice compares the endpoint laws directly. -/

open Real Finset
open scoped BigOperators
noncomputable section
namespace GaussianTilts.Paper.Balanced

theorem positive_parts_le {ι : Type*} [Fintype ι] [DistribLattice ι] {f g : ι → ℝ}
    (hf : 0 ≤ f) (hg : 0 ≤ g) (hm : Monotone f) (he : ∑ a, f a = ∑ a, g a)
    (hcross : ∀ a b, f a * g b ≤ f (a ⊓ b) * g (a ⊔ b)) (c : ℝ) :
    (𝔼 a, max (f a - c) 0) ≤ 𝔼 a, max (g a - c) 0 := by
  let h := fun a => if c < f a then (1:ℝ) else 0
  have hp : 0 ≤ h := fun a => by dsimp [h]; split <;> norm_num
  have hm' : Monotone h := by
    intro a b hab
    dsimp [h]
    split_ifs with h₁ h₂
    · exact le_rfl
    · exact (h₂ (h₁.trans_le (hm hab))).elim
    · exact zero_le_one
    · exact le_rfl
  have hsum := holley f g h hp hf hg hm' he hcross
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card]
  apply div_le_div_of_nonneg_right _ (by positivity)
  calc
    _ = ∑ i, (h i * f i - h i*c) := by
      refine sum_congr rfl fun i _ => ?_
      unfold h
      split
      · rename_i h₁
        rw [max_eq_left (sub_nonneg.mpr h₁.le),one_mul,one_mul]
      · rename_i h₁
        rw [max_eq_right (sub_nonpos.mpr (not_lt.mp h₁)),zero_mul,zero_mul,sub_zero]
    _ ≤ ∑ i, (h i * g i - h i*c) := by
      rw [sum_sub_distrib,sum_sub_distrib]
      exact sub_le_sub hsum le_rfl
    _ ≤ _ := by
      refine sum_le_sum fun i _ => ?_
      unfold h
      split
      · rw [one_mul,one_mul]
        exact le_max_left _ _
      · rw [zero_mul,zero_mul,sub_zero]
        exact le_max_right _ _

variable {n : ℕ} {l : ℝ} {x y : E (2*n)}

theorem statistic_sub (ε : Word n) (x y : E (2*n)) :
    statistic ε (y-x) = statistic ε y - statistic ε x := by
  simp only [statistic,PiLp.sub_apply,mul_sub,sum_sub_distrib]

theorem crossed (hl : 0 ≤ l) (hd : Monotone (y-x).ofLp) (a b : Sorted n) :
    likelihood (label a) l x * likelihood (label b) l y ≤
      likelihood (label (a ⊓ b)) l x * likelihood (label (a ⊔ b)) l y := by
  have hs := statistic_mono hd (show b ≤ a ⊔ b from le_sup_right)
  dsimp only at hs
  rw [statistic_sub, statistic_sub] at hs
  simp only [likelihood,div_mul_div_comm,← exp_add,← mul_add]
  refine div_le_div_of_nonneg_right (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left ?_ hl)) (mul_nonneg (normalizer_pos _ _ _).le
      (normalizer_pos _ _ _).le)
  linarith [statistic_modular x a b]

theorem likelihood_count (n : ℕ) (l : ℝ) (x : E (2*n)) :
    (∑ f : Sorted n, likelihood (label f) l x) = (Fintype.card (Word n) : ℝ) := by
  have h := likelihood_mean n l x
  rw [Fintype.expect_eq_sum_div_card,div_eq_iff (by positivity), one_mul] at h
  exact (Equiv.sum_comp label (fun ε => likelihood ε l x)).trans h

def variation (n : ℕ) (l c : ℝ) (x : E (2*n)) :=
  𝔼 ε, max (likelihood ε l x - c) 0

theorem variation_sorted (n : ℕ) (l c : ℝ) (x : E (2*n)) :
    variation n l c x = 𝔼 f : Sorted n, max (likelihood (label f) l x - c) 0 :=
  (Fintype.expect_equiv label _ _ (fun _ => rfl)).symm

theorem variation_compare (hl : 0 ≤ l) (hx : Monotone x.ofLp) (hd : Monotone (y-x).ofLp)
    (c : ℝ) : variation n l c x ≤ variation n l c y := by
  rw [variation_sorted,variation_sorted]
  refine positive_parts_le (f := fun a : Sorted n => likelihood (label a) l x)
    (g := fun b => likelihood (label b) l y) (fun _ => (likelihood_pos _ _ _).le)
    (fun _ => (likelihood_pos _ _ _).le) ?_
    ((likelihood_count n l x).trans (likelihood_count n l y).symm) (crossed (x:=x) (y:=y) hl hd) c
  intro a b hab
  exact div_le_div_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (statistic_mono hx hab) hl))
      (normalizer_pos _ _ _).le

def reorder (σ : Equiv.Perm (Fin (2*n))) (x : E (2*n)) : E (2*n) :=
  WithLp.toLp 2 (x.ofLp ∘ σ)

theorem statistic_reorder (ε : Word n) (σ : Equiv.Perm (Fin (2*n))) (x : E (2*n)) :
    statistic ε (reorder σ x) = statistic (permuteWord σ ε) x := by
  rw [statistic,statistic,← Equiv.sum_comp σ
    (fun i => weight (permuteWord σ ε) i * x i)]
  simp only [weight,bit_permute]
  rfl

theorem normalizer_reorder (σ : Equiv.Perm (Fin (2*n))) (x : E (2*n)) (l : ℝ) :
    normalizer n l (reorder σ x) = normalizer n l x :=
  Fintype.expect_equiv (permuteWord σ) _ _ fun ε => by rw [statistic_reorder]

theorem likelihood_reorder (ε : Word n) (σ : Equiv.Perm (Fin (2*n))) (x : E (2*n)) (l : ℝ) :
    likelihood ε l (reorder σ x) = likelihood (permuteWord σ ε) l x := by
  rw [likelihood,likelihood,statistic_reorder,normalizer_reorder]

theorem variation_reorder (σ : Equiv.Perm (Fin (2*n))) (x : E (2*n)) (l c : ℝ) :
    variation n l c (reorder σ x) = variation n l c x :=
  Fintype.expect_equiv (permuteWord σ) _ _ fun ε => by rw [likelihood_reorder]

def applyAll {m : ℕ} (f : ℝ → ℝ) (x : E m) : E m := WithLp.toLp 2 (f ∘ x.ofLp)

theorem variation_contract {f : ℝ → ℝ} (hf : Monotone f) (hlip : LipschitzWith 1 f)
    (hl : 0 ≤ l) (x : E (2*n)) (c : ℝ) :
    variation n l c (applyAll f x) ≤ variation n l c x := by
  let σ := Tuple.sort x.ofLp
  have hs : Monotone (reorder σ x).ofLp := Tuple.monotone_sort x.ofLp
  rw [← variation_reorder σ (applyAll f x), ← variation_reorder σ x]
  refine variation_compare (x := reorder σ (applyAll f x)) (y := reorder σ x) hl
    (hf.comp hs) ?_ c
  intro i j hij
  let a := reorder σ x i
  let b := reorder σ x j
  have h : a ≤ b := hs hij
  have h₁ := hlip.dist_le_mul b a
  rw [NNReal.coe_one,one_mul, Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr h)] at h₁
  change a - f a ≤ b - f b
  linarith [(le_abs_self _).trans h₁]

end GaussianTilts.Paper.Balanced
