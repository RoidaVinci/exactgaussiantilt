module
public import GaussianTilts.Additional
public import Mathlib.Probability.Moments.MGFAnalytic

@[expose] public section

/-! Gaussian integration of polynomial envelopes by the moment recursion. -/

open MeasureTheory ProbabilityTheory Real
open scoped NNReal
noncomputable section
namespace GaussianTilts.Paper.Balanced.Moments

variable {m : ℝ} {v : ℝ≥0}

def F (m : ℝ) (v : ℝ≥0) (k : ℕ) := iteratedDeriv k (mgf id (gaussianReal m v))

def M (m : ℝ) (v : ℝ≥0) (k : ℕ) := ∫ x, x ^ k ∂gaussianReal m v

theorem at_zero (k : ℕ) : F m v k 0 = M m v k := by
  simpa [F,M,Pi.pow_apply] using iteratedDeriv_mgf_zero
    (X := id) (μ := gaussianReal m v) (by simp [integrableExpSet_id_gaussianReal]) k

theorem deriv_F (k : ℕ) (t : ℝ) : HasDerivAt (F m v k) (F m v (k+1) t) t := by
  have h : t ∈ interior (integrableExpSet id (gaussianReal m v)) := by
    simp [integrableExpSet_id_gaussianReal]
  unfold F
  rw [iteratedDeriv_mgf h (k+1)]
  exact hasDerivAt_iteratedDeriv_mgf h _

theorem first (t : ℝ) : F m v 1 t = (m+v*t) * F m v 0 t := by
  apply (deriv_F 0 t).unique
  rw [show F m v 0 = fun t => exp (m*t+v*t^2/2) by
    simp [F,mgf_id_gaussianReal]]
  have ht := hasDerivAt_id' t
  convert ((ht.const_mul m).add (((ht.pow 2).const_mul (v:ℝ)).div_const 2)).exp using 1
  simp only [Pi.add_apply, Pi.pow_apply]
  ring

theorem recurse (k : ℕ) (t : ℝ) :
    F m v (k+2) t = (m+v*t) * F m v (k+1) t + (k+1:ℝ)*v*F m v k t := by
  induction k generalizing t with
  | zero =>
    apply (deriv_F 1 t).unique
    conv => arg 1; rw [show F m v 1 = fun x => (m+v*x) * F m v 0 x by ext; exact first _]
    convert ((((hasDerivAt_id' t).const_mul (v:ℝ)).const_add m).mul (deriv_F (m := m) (v := v) 0 t)) using 1
    ring
  | succ k ih =>
    apply (deriv_F (k+2) t).unique
    conv => arg 1; rw [funext ih]
    convert ((((hasDerivAt_id' t).const_mul (v:ℝ)).const_add m).mul
      (deriv_F (m := m) (v := v) (k+1) t)).add ((deriv_F (m := m) (v := v) k t).const_mul ((k+1:ℝ)*v)) using 1
    push_cast
    ring

theorem base : M m v 0 = 1 := by simp [M]
theorem mean : M m v 1 = m := by simpa [at_zero,base] using first (m := m) (v := v) 0

theorem recursion (k : ℕ) :
    M m v (k+2) = m * M m v (k+1) + (k+1:ℝ) * v * M m v k := by
  simpa only [at_zero,mul_zero,add_zero] using recurse (m := m) (v := v) k 0

theorem int_pow (m : ℝ) (v : ℝ≥0) (k : ℕ) : Integrable (fun x => x^k) (gaussianReal m v) := by
  simpa using integrable_pow_of_mem_interior_integrableExpSet (X := id)
    (μ := gaussianReal m v) (by simp [integrableExpSet_id_gaussianReal]) k

def eval (x : ℝ) (k : ℕ) : List ℝ → ℝ
  | [] => 0
  | a::cs => a * x^k + eval x (k+1) cs

def average (m v : ℝ) : ℕ → ℝ → ℝ → List ℝ → ℝ
  | _,_,_,[] => 0
  | k,t,u,a::cs => a*t + average m v (k+1) u (m*u + (k+1:ℝ)*v*t) cs

theorem eval_int (m : ℝ) (v : ℝ≥0) (cs : List ℝ) (k : ℕ) :
    Integrable (fun x => eval x k cs) (gaussianReal m v) := by
  induction cs generalizing k with
  | nil => simp [eval]
  | cons a cs ih => exact ((int_pow m v k).const_mul a).add (ih _)

theorem avg (m : ℝ) (v : ℝ≥0) (cs : List ℝ) (k : ℕ) :
    ∫ x, eval x k cs ∂gaussianReal m v = average m v k (M m v k) (M m v (k+1)) cs := by
  induction cs generalizing k with
  | nil => simp [eval,average]
  | cons a cs ih =>
    simp only [eval,average]
    rw [integral_add ((int_pow m v k).const_mul a) (eval_int _ _ _ _),
      integral_const_mul,ih,recursion]
    rfl

theorem avg_zero (m : ℝ) (v : ℝ≥0) (cs : List ℝ) :
    ∫ x, eval x 0 cs ∂gaussianReal m v = average m v 0 1 m cs := by
  rw [avg,base,mean]

def variance (l : ℝ) : ℝ≥0 := ⟨l^2/48, by positivity⟩

theorem scalar_law (l v : ℝ) :
    MeasurePreserving (scalar 24 l v) (gaussianReal 0 1)
      (gaussianReal (l*v/48) (variance l)) := by
  have hs : (scalar 24 l v) = (fun z => z+l*v/48) ∘ (fun g => (l/√48)*g) := by
    funext x
    norm_num [scalar]
    field_simp
    ring_nf
    rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 48)]
    ring
  rw [hs]
  constructor
  · fun_prop
  · rw [← Measure.map_map (by fun_prop) (by fun_prop),
        gaussianReal_map_const_mul,gaussianReal_map_add_const,mul_zero,zero_add,mul_one]
    congr 1
    ext
    norm_num [variance,div_pow]
    rfl

theorem scalar_int (l v : ℝ) (cs : List ℝ) :
    Integrable (fun g => eval (scalar 24 l v g) 0 cs) (gaussianReal 0 1) :=
  (scalar_law l v).integrable_comp_of_integrable (eval_int _ _ _ _)

theorem scalar_avg (l v : ℝ) (cs : List ℝ) :
    ∫ g, eval (scalar 24 l v g) 0 cs ∂gaussianReal 0 1 =
      average (l*v/48) (l^2/48) 0 1 (l*v/48) cs := by
  have e := avg_zero (l*v/48) (variance l) cs
  have hi := eval_int (l*v/48) (variance l) cs 0
  rw [← (scalar_law l v).map_eq] at hi e
  rw [integral_map (scalar_law l v).measurable.aemeasurable hi.aestronglyMeasurable] at e
  exact e

end GaussianTilts.Paper.Balanced.Moments
