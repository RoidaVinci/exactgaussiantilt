module

public import GaussianTilts.MissNormal
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Set Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Miss

open Interpolation

/-! Smoothing by independent coordinate noise of standard deviation s. -/

variable {d n : ℕ} {u s : ℝ} {v : Fin n → Space d}

structure Good (f : Space d → ℝ) : Prop where
  lip : ∃ K : ℝ≥0, LipschitzWith K f
  nonneg : ∀ x, 0 ≤ f x
  le : ∀ x, f x ≤ 1

namespace Good
variable {f g : Space d → ℝ}

theorem abs_le (hf : Good f) (x : Space d) : |f x| ≤ 1 :=
  by rw [abs_of_nonneg (hf.nonneg _)]; exact hf.le x

theorem mul (hf : Good f) (hg : Good g) : Good (fun x => f x * g x) := by
  refine ⟨?_,fun x => mul_nonneg (hf.nonneg _) (hg.nonneg _),
    fun x => (mul_le_of_le_one_left (hg.nonneg x) (hf.le x)).trans (hg.le x)⟩
  obtain ⟨K,hK⟩ := hf.lip
  obtain ⟨J,hJ⟩ := hg.lip
  refine ⟨K+J,LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  rw [Real.dist_eq,show f x*g x - f y*g y =
    (f x-f y)*g x + f y*(g x-g y) by ring,NNReal.coe_add,add_mul]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hg.abs_le _)).trans
      (by rw [← Real.dist_eq]; exact hK.dist_le_mul _ _)
  · rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hf.abs_le _)).trans
      (by rw [← Real.dist_eq]; exact hJ.dist_le_mul _ _)

theorem prod (S : Finset (Fin n)) (f : Fin n → Space d → ℝ) (hf : ∀ i, Good (f i)) :
    Good (fun x => ∏ i ∈ S, f i x) := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact ⟨⟨0,LipschitzWith.of_dist_le_mul fun _ _ => by simp⟩,fun _ => zero_le_one,fun _ => le_rfl⟩
  | @insert i S hi ih =>
    simp only [Finset.prod_insert hi]
    exact (hf i).mul ih

def test (hf : Good f) : Test d :=
  ⟨f,hf.lip.choose,1,hf.lip.choose_spec,hf.abs_le⟩

theorem cont (hf : Good f) : Continuous f := hf.test.continuous
theorem int (hf : Good f) : Integrable f (gaussian d) := hf.test.int

end Good

def mag (s : ℝ) := √(1+s^2)

theorem mag_one (s : ℝ) : 1 ≤ mag s :=
  Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg _))

theorem mag_pos (s : ℝ) : 0 < mag s := zero_lt_one.trans_le (mag_one _)

theorem mag_sq (s : ℝ) : mag s ^ 2 = 1 + s^2 :=
  Real.sq_sqrt (by positivity)

theorem mag_deriv (s : ℝ) : HasDerivAt mag (s / mag s) s := by
  have h := (((hasDerivAt_id' s).pow 2).const_add 1).sqrt
    (by simp only [Pi.pow_apply]; positivity)
  unfold mag
  convert h using 1
  simp only [Pi.pow_apply]
  ring

def level (w : Space d) (u s : ℝ) (x : Space d) := (mag s*u-project w x)/s

def box (v : Fin n → Space d) (u s : ℝ) (S : Finset (Fin n)) (x : Space d) :=
  ∏ j ∈ S, Phi (level (v j) u s x)

def row (v : Fin n → Space d) (u s : ℝ) (i : Fin n) (x : Space d) :=
  box v u s (Finset.univ.erase i) x * pdf (level (v i) u s x)

def pair (v : Fin n → Space d) (u s : ℝ) (i j : Fin n) (x : Space d) :=
  box v u s ((Finset.univ.erase i).erase j) x *
    pdf (level (v j) u s x) * pdf (level (v i) u s x)

def smooth (v : Fin n → Space d) (u s : ℝ) :=
  ∫ x, box v u s Finset.univ x ∂gaussian d

theorem level_lip (w : Space d) (u s : ℝ) :
    ∃ K : ℝ≥0, LipschitzWith K (level w u s) := by
  refine ⟨Real.nnabs (s⁻¹) * ‖w‖₊,LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  rw [Real.dist_eq,level,level,← sub_div,sub_sub_sub_cancel_left,div_eq_inv_mul,
    abs_mul,abs_sub_comm,← Real.dist_eq,NNReal.coe_mul,Real.coe_nnabs,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((project_lipschitz w).dist_le_mul _ _) (abs_nonneg _)

theorem level_Phi_good (w : Space d) (u s : ℝ) :
    Good (fun x => Phi (level w u s x)) := by
  obtain ⟨K,hK⟩ := level_lip w u s
  exact ⟨⟨1*K,Phi_lip.comp hK⟩, fun _ => (Phi_pos _).le, fun _ => Phi_le _⟩

theorem level_pdf_good (w : Space d) (u s : ℝ) :
    Good (fun x => pdf (level w u s x)) := by
  obtain ⟨K,hK⟩ := level_lip w u s
  exact ⟨⟨1*K,pdf_lip.comp hK⟩, fun _ => (pdf_pos _).le, fun _ => pdf_le _⟩

theorem box_good (v : Fin n → Space d) (u s : ℝ) (S : Finset (Fin n)) :
    Good (box v u s S) :=
  Good.prod S (fun j x => Phi (level (v j) u s x)) (fun _ => level_Phi_good _ _ _)

theorem row_good (v : Fin n → Space d) (u s : ℝ) (i : Fin n) :
    Good (row v u s i) :=
  (box_good _ _ _ _).mul (level_pdf_good _ _ _)

theorem pair_good (v : Fin n → Space d) (u s : ℝ) (i j : Fin n) :
    Good (pair v u s i j) :=
  ((box_good _ _ _ _).mul (level_pdf_good _ _ _)).mul (level_pdf_good _ _ _)

theorem level_deriv (w x : Space d) (u : ℝ) (hs : 0 < s) :
    HasDerivAt (fun t => level w u t x) ((project w x-u/mag s)/s^2) s := by
  have h := (((mag_deriv s).mul_const u).sub_const (project w x)).div (hasDerivAt_id' s) hs.ne'
  have hp := mag_pos s
  have he : (project w x-u/mag s)/s^2 =
      (s / mag s * u * s - (mag s * u - project w x) * 1) / s ^ 2 := by
    field_simp
    linear_combination u * (mag_sq s)
  rw [he]
  exact h

def score (v : Fin n → Space d) (u s : ℝ) (i : Fin n) (x : Space d) :=
  row v u s i x * ((project (v i) x - u / mag s)/s^2)

theorem box_deriv (v : Fin n → Space d) (u : ℝ) (x : Space d) (hs : 0 < s) :
    HasDerivAt (fun t => box v u t Finset.univ x) (∑ i, score v u s i x) s := by
  have h := HasDerivAt.fun_finsetProd (u := Finset.univ)
    (f := fun i t => Phi (level (v i) u t x))
    (f' := fun i => pdf (level (v i) u s x) * ((project (v i) x - u/mag s)/s^2))
    (fun i _ => (Phi_deriv _).comp s (level_deriv (v i) x u hs))
  simpa only [box,score,row,smul_eq_mul,mul_assoc] using h

end GaussianTilts.Miss
