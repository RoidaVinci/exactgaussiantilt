module

public import GaussianTilts.MissShift

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Set Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Miss

open Paper

/-! Centering at the rounded zero-mean Gaussian removes any dependence on tie conventions. -/

def bias (R : ℝ → ℝ) (x : ℝ) := R x - x
def center (R : ℝ → ℝ) := ∫ x, bias R x ∂seedLaw
def component (R : ℝ → ℝ) (t x : ℝ) := R (t+x) - center R

variable {b : ℕ} {R : ℝ → ℝ}

theorem bias_bound (hR : Nearest b R) (x : ℝ) : |bias R x| ≤ 1/2 := by
  refine (hR.2.2 x).trans ?_
  exact one_div_le_one_div_of_le (by norm_num)
    (le_mul_of_one_le_right (by norm_num) (one_le_pow₀ (by norm_num)))

theorem bias_measurable (hR : Nearest b R) : Measurable (bias R) :=
  hR.1.sub measurable_id

theorem center_bound (hR : Nearest b R) : |center R| ≤ 1/2 := by
  have hi : Integrable (fun z => |bias R z|) seedLaw :=
    (integrable_const (1/2:ℝ)).mono' (bias_measurable hR).abs.aestronglyMeasurable
      (Eventually.of_forall fun z => by simpa using bias_bound hR z)
  calc
    _ ≤ ∫ z, |bias R z| ∂seedLaw := abs_integral_le_integral_abs
    _ ≤ ∫ _z, (1/2:ℝ) ∂seedLaw := integral_mono hi (integrable_const _) (bias_bound hR)
    _ = _ := by simp

theorem bias_moment (hR : Nearest b R) (t : ℝ) :
    MemLp (fun z => bias R (t+z)) 2 seedLaw := by
  refine (memLp_const (1/2:ℝ)).mono' ?_ (Eventually.of_forall fun x => ?_)
  · exact ((bias_measurable hR).comp (measurable_const_add t)).aestronglyMeasurable
  · rw [Real.norm_eq_abs]
    exact bias_bound hR _

theorem component_eq (R : ℝ → ℝ) (t : ℝ) :
    component R t = fun z => (z + bias R (t+z)) + (t - center R) := by
  funext z
  unfold component bias
  ring

theorem component_moment (hR : Nearest b R) (t : ℝ) :
    MemLp (component R t) 2 seedLaw := by
  rw [component_eq]
  exact (IsGaussian.memLp_two_id.add (bias_moment hR t)).add (memLp_const _)

theorem component_variance (hR : Nearest b R) (t : ℝ) :
    Var[component R t; seedLaw] ≤ 5/2 := by
  have h : MemLp (fun z => z + bias R (t+z)) 2 seedLaw :=
    IsGaussian.memLp_two_id.add (bias_moment hR t)
  rw [component_eq,variance_add_const h.aestronglyMeasurable]
  refine (variance_le_expectation_sq h.aestronglyMeasurable).trans ?_
  have hi : Integrable (fun z : ℝ => z^2) seedLaw :=
    IsGaussian.memLp_two_id.integrable_sq
  calc
    _ ≤ ∫ z, 2*z^2+1/2 ∂seedLaw := by
      refine integral_mono h.integrable_sq ((hi.const_mul _).add (integrable_const _))
        (fun z => ?_)
      change (z+bias R (t+z))^2 ≤ _
      have ht := pow_le_pow_left₀ (abs_nonneg _) (bias_bound hR (t+z)) 2
      rw [sq_abs] at ht
      nlinarith [sq_nonneg (z-bias R (t+z))]
    _ = _ := by
      rw [integral_add (hi.const_mul _) (integrable_const _),integral_const_mul,
        seed_second,integral_const,probReal_univ,one_smul]
      norm_num

theorem component_mean (hR : Nearest b R) (t : ℝ) :
    |(∫ z, component R t z ∂seedLaw) - t| ≤ |t|/2 := by
  have hi := (bias_moment hR t).integrable one_le_two
  have hz : Integrable (fun z : ℝ => z) seedLaw := IsGaussian.integrable_fun_id
  have ha : Integrable (fun z => z+bias R (t+z)) seedLaw := hz.add hi
  rw [component_eq,integral_add ha (integrable_const _),
    integral_add hz hi,integral_const,probReal_univ,one_smul]
  have hzero : (∫ z, z ∂seedLaw) = 0 := by simp [seedLaw,integral_id_gaussianReal]
  rw [hzero,zero_add,add_sub_assoc,sub_right_comm t,sub_self,zero_sub,← sub_eq_add_neg]
  exact shift_error t (bias_measurable hR) (bias_bound hR)

theorem component_project (hR : Nearest b R) {L : ℝ} (hL : 0 < L) (a : ℝ) :
    (L/2)*a^2 ≤ a * ∫ z, component R (L*a) z ∂seedLaw := by
  have h := mul_le_mul_of_nonneg_left (component_mean hR (L*a)) (abs_nonneg a)
  rw [abs_mul L a,abs_of_pos hL,← abs_mul] at h
  have hh := (abs_le.mp h).1
  have hsq : L * |a|^2 = L * a^2 := by rw [sq_abs]
  nlinarith

end GaussianTilts.Miss
