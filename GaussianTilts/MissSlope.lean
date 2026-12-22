module

public import GaussianTilts.MissTime

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Set Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Miss

open Interpolation

variable {d n : ℕ} {u s : ℝ} {v : Fin n → Space d}

theorem level_line (w x y : Space d) (u s : ℝ) :
    HasDerivAt (fun t : ℝ => level w u s (x + t • y)) (-project w y/s) 0 := by
  have h := ((((hasDerivAt_id' (0:ℝ)).mul_const (project w y)).const_add (project w x)).const_sub (mag s*u)).div_const s
  simpa only [level,project,inner_add_right,real_inner_smul_right,one_mul] using h

theorem box_line (v : Fin n → Space d) (u s : ℝ) (S : Finset (Fin n)) (x y : Space d) :
    HasDerivAt (fun t : ℝ => box v u s S (x+t • y))
      (∑ j ∈ S, box v u s (S.erase j) x *
        (pdf (level (v j) u s x) * (-project (v j) y / s))) 0 := by
  have h := HasDerivAt.fun_finsetProd (u := S)
    (f := fun j t => Phi (level (v j) u s (x + t • y)))
    (f' := fun j => pdf (level (v j) u s (x+(0:ℝ) • y)) * (-project (v j) y/s))
    (fun j _ => (Phi_deriv _).comp 0 (level_line (v j) x y u s))
  simpa only [zero_smul,add_zero,box,smul_eq_mul] using h

/-- The only contributions to the derivative of the orthant probability are pair terms. -/
def term (v : Fin n → Space d) (u s : ℝ) (i j : Fin n) (x : Space d) :=
  pair v u s i j x * (-project (v j) (v i) / (s * (mag s)^2))

theorem term_int (v : Fin n → Space d) (u s : ℝ) (i j : Fin n) :
    Integrable (term v u s i j) (gaussian d) :=
  (pair_good _ _ _ _ _).int.mul_const _

theorem row_line (hv : ∀ i, ‖v i‖ = 1) (u : ℝ) (hs : 0 < s)
    (i : Fin n) (x : Space d) :
    HasDerivAt (fun t : ℝ => row v u s i (x + t • v i))
      ((row v u s i x * (mag s * u) - row v u s i x * project (v i) x) / s^2 +
        mag s ^ 2 * ∑ j ∈ Finset.univ.erase i, term v u s i j x) 0 := by
  have h := (box_line v u s (Finset.univ.erase i) x (v i)).mul
    ((pdf_deriv _).comp 0 (level_line (v i) x (v i) u s))
  refine h.congr_deriv ?_
  symm
  simp only [Function.comp_apply,zero_smul,add_zero,Finset.mul_sum,Finset.sum_mul,
    show project (v i) (v i) = 1 by simp [project,hv]]
  rw [add_comm]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    have hp := mag_pos s
    unfold term pair
    field_simp
  · unfold row level
    field_simp

theorem score_algebra {A B C : ℝ} (hs : 0 < s)
    (he : A = (B * (mag s * u) - A)/s^2 + mag s^2 * C) :
    (A - B * (u / mag s))/s^2 = C := by
  have hp := mag_pos s
  have hm := mag_sq s
  have ha := (eq_div_iff (pow_ne_zero 2 hs.ne')).mp
    (show A - mag s^2*C = (B*(mag s*u)-A)/s^2 from sub_eq_iff_eq_add.mpr he)
  have hb : A * mag s - B*u = C*mag s*s^2 := by
    apply mul_right_cancel₀ hp.ne'
    linear_combination ha + A * hm
  field_simp
  linarith

theorem score_pairs (hv : ∀ i, ‖v i‖ = 1) (u : ℝ) (hs : 0 < s) (i : Fin n) :
    (∫ x, score v u s i x ∂gaussian d) =
      ∑ j ∈ Finset.univ.erase i, ∫ x, term v u s i j x ∂gaussian d := by
  have h := ibp_line (row_good v u s i).test (v i) _ (row_line hv u hs i)
  have hl := row_linear v u s i
  have hi := (row_good v u s i).int
  have hm : Integrable (fun x => row v u s i x * (mag s*u) -
      row v u s i x * project (v i) x) (gaussian d) := (hi.mul_const _).sub hl
  have hc : Integrable (fun x => ∑ j ∈ Finset.univ.erase i, term v u s i j x) (gaussian d) :=
    integrable_finsetSum _ (fun _ _ => term_int _ _ _ _ _)
  simp only [Good.test] at h
  rw [integral_add (hm.div_const _) (hc.const_mul _),integral_const_mul,integral_div,
    integral_sub (hi.mul_const _) hl,integral_mul_const] at h
  rw [← integral_finsetSum _ (fun _ _ => term_int _ _ _ _ _)]
  rw [score_eq]
  rw [integral_div,integral_sub hl (hi.mul_const _),integral_mul_const]
  exact score_algebra hs h

end GaussianTilts.Miss
