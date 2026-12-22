module

public import GaussianTilts.Additional
public import GaussianTilts.ProxLower
public import GaussianTilts.TransportExtensionFatou

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Paper.Prox

open Pilot
open scoped MeasureTheory

variable {d : ℕ} {ρ μ : Measure (E d)} [IsProbabilityMeasure ρ] [IsProbabilityMeasure μ]
  {v : E d → ℝ}

def dual (ρ μ : Measure (E d)) (b : ℝ) :=
  ∀ v, BM v → 2 * ((∫ x, v x ∂ρ) - (∫ x, v x ∂μ)) ≤ b + Var[v; μ]

theorem imbalance_m (ρ μ : Measure (E d)) :
    Measurable (imbalance ρ μ) := (Measure.measurable_rnDeriv ρ μ).ennreal_toReal.sub_const _

theorem pairing (ha : ρ ≪ μ) (hv : BM v) :
    (∫ x, imbalance ρ μ x * v x ∂μ) = (∫ x, v x ∂ρ) - ∫ x, v x ∂μ := by
  have : ρ.HaveLebesgueDecomposition μ := Measure.haveLebesgueDecomposition_of_sigmaFinite _ _
  simp only [imbalance,sub_mul,one_mul]
  rw [integral_sub ((integrable_toReal_rnDeriv_mul_iff ha).mpr (hv.int ρ))
    (hv.int μ), integral_toReal_rnDeriv_mul ha]

theorem imbalance_int (ha : ρ ≪ μ) : Integrable (imbalance ρ μ) μ := by
  have : ρ.HaveLebesgueDecomposition μ := Measure.haveLebesgueDecomposition_of_sigmaFinite _ _
  have hi := (integrable_toReal_rnDeriv_mul_iff ha).mpr (integrable_const 1)
  simp only [mul_one] at hi
  exact hi.sub (integrable_const _)

theorem imbalance_mean (ha : ρ ≪ μ) : (∫ x, imbalance ρ μ x ∂μ) = 0 := by
  simpa using pairing ha (bm_const 1)

theorem dual_of_finite (ha : ρ ≪ μ) (hi : MemLp (imbalance ρ μ) 2 μ) :
    dual ρ μ (∫ x, (imbalance ρ μ x)^2 ∂μ) := by
  intro v hv
  have ht := variance_nonneg (imbalance ρ μ - v) μ
  rw [variance_sub hi (hv.mem_two _),variance_eq_sub hi,covariance_eq_sub hi (hv.mem_two _),
    imbalance_mean ha] at ht
  simp only [Pi.mul_apply,Pi.pow_apply,zero_mul,sub_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_pow] at ht
  rw [← pairing ha hv]
  linarith

theorem clip_pair (n : ℕ) (t : ℝ) : clip n t ^ 2 ≤ t * clip n t := by
  have hn : (0:ℝ) ≤ n := Nat.cast_nonneg _
  unfold clip
  rcases le_total t (n:ℝ) with ht|ht
  · rw [min_eq_left ht]
    rcases le_total (-(n:ℝ)) t with hh|hh
    · rw [max_eq_right hh,sq]
    · rw [max_eq_left hh,sq]
      exact mul_le_mul_of_nonpos_right hh (by linarith)
  · rw [min_eq_right ht,max_eq_right (by linarith),sq]
    exact mul_le_mul_of_nonneg_right ht hn

theorem clip_charge {b : ℝ} (ha : ρ ≪ μ) (hb : dual ρ μ b) (n : ℕ) :
    (∫ x, (clip n (imbalance ρ μ x))^2 ∂μ) ≤ b := by
  have hv := clip_bm (imbalance_m ρ μ) n
  have he := hb _ hv
  rw [← pairing ha hv,hv.variance] at he
  have h' := integral_mono (hv.sq.int μ) (hv.int_mul (imbalance_int ha))
    (fun x => clip_pair _ _)
  linarith [sq_nonneg (∫ x, clip n (imbalance ρ μ x) ∂μ)]

theorem finite_of_dual {b : ℝ} (ha : ρ ≪ μ) (hb : 0 ≤ b) (hd : dual ρ μ b) :
    MemLp (imbalance ρ μ) 2 μ ∧ (∫ x, (imbalance ρ μ x)^2 ∂μ) ≤ b := by
  have hm := imbalance_m ρ μ
  have ht (n : ℕ) := (clip_bm hm n).sq
  obtain ⟨hi,he⟩ := Transport.Cutoff.fatou (ρ := μ)
    (u := fun x => imbalance ρ μ x ^ 2) (v := fun n x => clip n (imbalance ρ μ x)^2)
    (a := fun _ => b) (hm.pow_const _) (fun _ => sq_nonneg _) (fun n => (ht n).meas)
    (fun _ _ => sq_nonneg _) (fun n => (ht n).int _) (fun _ => (clip_lim _).pow 2)
    (clip_charge ha hd) tendsto_const_nhds hb
  exact ⟨(memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr hi,he⟩

end GaussianTilts.Paper.Prox
