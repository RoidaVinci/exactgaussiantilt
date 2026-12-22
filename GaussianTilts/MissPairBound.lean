module

public import GaussianTilts.MissSlope
public import GaussianTilts.MissEnvelope

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Set Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Miss

variable {d n : ℕ} {u s : ℝ} {v : Fin n → Space d}

/-- Dropping the squared difference of the two coordinates leaves one Gaussian
projection, and only increases the pair density. -/
theorem pair_bound (v : Fin n → Space d) (u : ℝ) (_hs : 0 < s) (i j : Fin n)
    (x : Space d) :
    pair v u s i j x ≤
      Real.exp (-(mag s*u - project ((1/2:ℝ) • (v j + v i)) x)^2/s^2) := by
  let a := level (v j) u s x
  let b := level (v i) u s x
  have hp (t : ℝ) : pdf t ≤ Real.exp (-t^2/2) :=
    mul_le_of_le_one_left (Real.exp_pos _).le normal_bound
  have he : ((a+b)/2) = (mag s*u-project ((1/2:ℝ) • (v j + v i)) x)/s := by
    unfold a b level project
    rw [real_inner_smul_left,inner_add_left]
    ring
  calc
    _ ≤ pdf a * pdf b :=
      mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_left (pdf_pos _).le ((box_good _ _ _ _).le _)) (pdf_pos _).le
    _ ≤ Real.exp (-a^2/2) * Real.exp (-b^2/2) :=
      mul_le_mul (hp a) (hp b) (pdf_pos _).le (Real.exp_pos _).le
    _ ≤ Real.exp (-((a+b)/2)^2) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (a-b)])
    _ = _ := by rw [he,div_pow,neg_div]

theorem term_bound (hv : ∀ i, ‖v i‖ = 1) (hs : 0 < s) (hu : 0 < u) (i j : Fin n) :
    (∫ x, term v u s i j x ∂gaussian d) ≤ Real.exp (-u^2) / u^2 := by
  by_cases h : 0 ≤ project (v j) (v i)
  · refine le_trans (integral_nonpos fun x => ?_) (by positivity)
    exact mul_nonpos_of_nonneg_of_nonpos ((pair_good v u s i j).nonneg x)
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr h)
        (mul_nonneg hs.le (sq_nonneg _)))
  let a := -project (v j) (v i)
  let y := (1/2:ℝ) • (v j + v i)
  let q := s^2+2*‖y‖^2
  let F := fun x => Real.exp (-(mag s*u-project y x)^2/s^2)
  have hq : 0 < q := by unfold q; positivity
  have ha : 0 ≤ a := neg_nonneg.mpr (not_le.mp h).le
  have hm : q = mag s^2-a := by
    unfold q y a project
    rw [mag_sq,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 1/2),
      mul_pow,norm_add_sq_real,hv,hv]
    ring
  have hi : Integrable F (gaussian d) := by
    refine (integrable_const (1:ℝ)).mono' ?_ (Eventually.of_forall fun x => ?_)
    · exact (show Continuous F by unfold F project; fun_prop).aestronglyMeasurable
    · rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (sq_nonneg _))
  have hz : 0 ≤ a / (s * mag s^2) := by positivity
  calc
    _ = a / (s * mag s^2) * (∫ x, pair v u s i j x ∂gaussian d) := by
      unfold term a
      rw [integral_mul_const,mul_comm]
    _ ≤ a / (s * mag s^2) * (∫ x, F x ∂gaussian d) :=
      mul_le_mul_of_nonneg_left (integral_mono (pair_good _ _ _ _ _).int hi
        (pair_bound v u hs i j)) hz
    _ = a / (s * mag s^2) * (s/√q * Real.exp (-(mag s*u)^2/q)) :=
      congrArg (fun x => a / (s * mag s^2) * x)
        (projected_gaussian (mag s*u) y hs (q := q) rfl)
    _ ≤ _ := pair_envelope hs hu ha (mag_one s) hq hm

theorem slope_bound (hv : ∀ i, ‖v i‖ = 1) (hs : 0 < s) (hu : 0 < u)
    (hl : Real.exp (-u^2) / u^2 ≤ 8*π * (tail u)^2) :
    (∑ i, ∫ x, score v u s i x ∂gaussian d) ≤ 8*π*((n:ℝ)*tail u)^2 := by
  have hb : 0 ≤ 8*π * (tail u)^2 := by positivity
  calc
    _ ≤ ∑ _i : Fin n, (n:ℝ) * (8*π*(tail u)^2) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [score_pairs hv u hs]
      calc
        _ ≤ ∑ _j ∈ Finset.univ.erase i, 8*π*(tail u)^2 := Finset.sum_le_sum fun j _ =>
          (term_bound hv hs hu i j).trans hl
        _ ≤ _ := by
          rw [Finset.sum_const, nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right ?_ hb
          exact_mod_cast (Finset.card_le_univ (Finset.univ.erase i)).trans_eq
            (Fintype.card_fin n)
    _ = _ := by simp; ring

end GaussianTilts.Miss
