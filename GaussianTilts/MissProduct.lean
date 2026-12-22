module

public import GaussianTilts.MissNoise

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Set Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Miss

/-! Comparing independent conditional misses to an exponential. -/

variable {n d : ℕ} {v : Fin n → Space d} {s : ℝ}

theorem exp_taylor {p : ℝ} (hp : 0 ≤ p) :
    Real.exp (-p) ≤ 1 - p + p^2 := by
  have h : 0 < 1 + p := by positivity
  rw [Real.exp_neg,← one_div]
  refine (one_div_le_one_div_of_le h (by linarith [Real.add_one_le_exp p])).trans ?_
  rw [div_le_iff₀ h]
  nlinarith [pow_nonneg hp 3]

theorem product_compare (p : Fin n → ℝ) (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, p i ≤ 1)
    (S : Finset (Fin n)) :
    Real.exp (-(∑ i ∈ S, p i)) ≤ (∏ i ∈ S, (1-p i)) + ∑ i ∈ S, (p i)^2 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi,Finset.prod_insert hi,Finset.sum_insert hi,
      neg_add,Real.exp_add]
    have hn : 0 ≤ ∏ i ∈ S, (1-p i) :=
      Finset.prod_nonneg fun i _ => sub_nonneg.mpr (hp' i)
    have hu : (∏ i ∈ S, (1-p i)) ≤ 1 :=
      Finset.prod_le_one₀ (fun i _ => sub_nonneg.mpr (hp' i)) fun i _ =>
        sub_le_self _ (hp i)
    have he : Real.exp (-p i) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hp i))
    refine (mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le).trans ?_
    rw [mul_add]
    have hk := mul_le_mul_of_nonneg_right (exp_taylor (hp i)) hn
    have ht := mul_le_mul_of_nonneg_left hu (sq_nonneg (p i))
    have hl := mul_le_of_le_one_left
      (show 0 ≤ ∑ i ∈ S, (p i)^2 from Finset.sum_nonneg fun _ _ => sq_nonneg _) he
    linarith

theorem exp_tangent (a b : ℝ) :
    Real.exp (-a) * ((1+a)-b) ≤ Real.exp (-b) := by
  calc
    _ ≤ Real.exp (-a) * Real.exp (a-b) :=
      mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (a-b)]) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; ring_nf

theorem smooth_lower (hv : ∀ i, ‖v i‖ = 1) (hs : 0 < s) (u : ℝ) :
    Real.exp (-((n:ℝ)*tail u)) - n*tail (ratio s * u) ≤ smooth v u s := by
  let p (i : Fin n) (x : Space d) := tail (level (v i) u s x)
  let A := (n:ℝ)*tail u
  let W := fun x => ∑ i, p i x
  let B := fun x => ∑ i, p i x ^ 2
  have hW : Integrable W (gaussian d) :=
    integrable_finsetSum _ fun i _ => tail_integrable (v i) u s
  have hB : Integrable B (gaussian d) :=
    integrable_finsetSum _ fun i _ => tail_sq_int (v i) u s
  have hm : (∫ x, W x ∂gaussian d) = A := by
    unfold W p
    rw [integral_finsetSum _ (fun _ _ => tail_integrable _ _ _)]
    simp [noise_mean (hv _) hs,A]
  have he : (∫ x, B x ∂gaussian d) ≤ n*tail (ratio s * u) := by
    unfold B p
    rw [integral_finsetSum _ (fun _ _ => tail_sq_int _ _ _)]
    exact (Finset.sum_le_sum (s := Finset.univ)
      (fun i _ => noise_second (hv i) hs u)).trans_eq (by simp)
  have hpt (x : Space d) : Real.exp (-A) * ((1+A)-W x) ≤
      box v u s Finset.univ x + B x := by
    refine (exp_tangent A (W x)).trans ?_
    have h := product_compare (fun i => p i x)
      (fun _ => (tail_pos _).le) (fun _ => tail_le _) Finset.univ
    have hk (i : Fin n) : 1-p i x = Phi (level (v i) u s x) := by
      unfold p
      rw [tail_eq]
      ring
    simp_rw [hk] at h
    exact h
  have hi := integral_mono (μ := gaussian d)
    (((integrable_const (1+A)).sub hW).const_mul (Real.exp (-A)))
    ((box_good v u s Finset.univ).int.add hB) hpt
  simp only [Pi.sub_apply,Pi.add_apply,integral_const_mul,integral_sub (integrable_const _) hW,
    integral_const,probReal_univ,one_smul,hm,add_sub_cancel_right,mul_one,
    integral_add (box_good _ _ _ _).int hB] at hi
  change Real.exp (-A) - _ ≤ _
  exact sub_le_iff_le_add.mpr (hi.trans (add_le_add_right he _))

end GaussianTilts.Miss
