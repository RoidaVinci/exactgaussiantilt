module
public import GaussianTilts.BalancedReverse
public import GaussianTilts.BalancedForward

@[expose] public section

/-! The reverse operation implements the full score-biased law on the ordinary pool and forward tape after the nonconstant terms are summed. -/

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal BigOperators
noncomputable section
namespace GaussianTilts.Paper.Balanced.Wrapper

open Arc

variable {d : ℕ} {f : E d → ℝ}

open Classical
set_option synthInstance.maxSize 4096

def weightedTest (f : E d → ℝ) (i : ℕ) (b : Bool) (G : Scene d → ℝ≥0∞) :=
  ∫⁻ x, ENNReal.ofReal (weightAt f x i b) * G x ∂sceneLaw d

def lifted (f : E d → ℝ) (φ : Pool d × ℝ × ℝ → ℝ≥0∞) (x : Scene d) :=
  if high f x.1 then φ (x.1,H f x.1,output f x) else 0

theorem lifted_meas (hf : Measurable f) {φ : Pool d × ℝ × ℝ → ℝ≥0∞} (hφ : Measurable φ) :
    Measurable (lifted f φ) :=
  Measurable.ite (measurable_fst (high_meas hf)) (hφ.comp
    (measurable_fst.prodMk (((H_meas hf).comp measurable_fst).prodMk (output_meas hf))))
    measurable_const

theorem observe_meas {φ : Pool d × ℝ × ℝ → ℝ≥0∞} (hφ : Measurable φ) :
    Measurable (observe φ) := measurable_const.sumElim hφ

theorem piece_meas (hf : Measurable f) (i : ℕ) (b : Bool) :
    Measurable (fun x => piece f x i b) :=
  Measurable.ite (reach_meas hf i) (measurable_const.mul (weightAt_meas hf i b)) measurable_const

theorem piece_identity (f : E d → ℝ) (φ : Pool d × ℝ × ℝ → ℝ≥0∞) (i : ℕ) (b : Bool)
    (x : Scene d) :
    ENNReal.ofReal (amplitude i b) *
      (ENNReal.ofReal (weightAt f x i b) * observe φ (notice f i x)) =
        ENNReal.ofReal (piece f x i b) * lifted f φ x := by
  by_cases hr : reach f x i <;> by_cases ht : high f x.1 <;>
    simp [notice,keep,hr,ht,observe,piece,lifted,ENNReal.ofReal_mul (amplitude_pos i b).le,
      mul_assoc]

theorem piece_integral (hd : 0 < d) (hf : Measurable f)
    {φ : Pool d × ℝ × ℝ → ℝ≥0∞} (hφ : Measurable φ) (i : ℕ) (b : Bool) :
    weighted (fun u => observe φ (hit f u)) i b =
      ∫⁻ x, ENNReal.ofReal (piece f x i b) * lifted f φ x ∂sceneLaw d := by
  have he (p : Branch d i) : hit f (put i b p) = notice f i (promote f i b p) :=
    unfold_put _ _ i b p
  have hn : Measurable (fun x => observe φ (notice f i x)) :=
    (observe_meas hφ).comp (notice_meas hf i)
  simp only [weighted,he]
  rw [promote_density hd hf i b hn,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_congr (piece_identity _ _ _ _)

theorem sum_pieces (hf : Measurable f) {G : Scene d → ℝ≥0∞} (hG : Measurable G) :
    (∑' i, ((∫⁻ x, ENNReal.ofReal (piece f x i false) * G x ∂sceneLaw d) +
      ∫⁻ x, ENNReal.ofReal (piece f x i true) * G x ∂sceneLaw d)) =
        ∫⁻ x, ENNReal.ofReal (output f x - 4.65) * G x ∂sceneLaw d := by
  let Z := fun (i : ℕ) (b : Bool) (x : Scene d) => ENNReal.ofReal (piece f x i b) * G x
  have h (i : ℕ) (b : Bool) : Measurable (Z i b) := (piece_meas hf i b).ennreal_ofReal.mul hG
  change (∑' i, ((∫⁻ x, Z i false x ∂sceneLaw d) +
      ∫⁻ x, Z i true x ∂sceneLaw d)) = _
  simp_rw [← lintegral_add_left (h _ false)]
  have hm (i : ℕ) : Measurable (fun x => Z i false x + Z i true x) :=
    (h i false).add (h i true)
  rw [← lintegral_tsum (fun i => (hm i).aemeasurable)]
  refine lintegral_congr (fun x => ?_)
  rw [total_pieces,← ENNReal.tsum_mul_right]
  exact tsum_congr (fun _ => (add_mul _ _ _).symm)

theorem pooled_law (hd : 0 < d) (hf : Measurable f)
    {φ : Pool d × ℝ × ℝ → ℝ≥0∞} (hφ : Measurable φ) :
    (∫⁻ u, observe φ (hit f u) ∂reverseLaw d) =
      ∫⁻ x, ENNReal.ofReal (output f x - 4.65) * lifted f φ x ∂sceneLaw d := by
  have h : Measurable (fun u => observe φ (hit f u)) := (observe_meas hφ).comp (hit_meas hf)
  rw [reverse_integral h,show observe φ (hit f (.inl ())) = 0 from rfl,mul_zero,zero_add]
  simp_rw [piece_integral hd hf hφ]
  exact sum_pieces hf (lifted_meas hf hφ)

theorem implemented (hd : 0 < d) (rearrange : Ehrhard) (comparison : Pinelis) (hl : Lip 1 f) :
    Implements (primitives d) f (values (lip_one hl).continuous.measurable)
      (forwardLaw d) (reverseLaw d) := by
  let := forward_probability hd
  have hf := (lip_one hl).continuous.measurable
  refine ⟨fun z t => (scanForward_runs f (z,t)).le, reverse_runs f, output_int hd hf,
    output_log_int hd hf, forward_log hd rearrange comparison hl, ?_⟩
  intro φ hφ
  refine (pooled_law hd hf hφ).trans ?_
  have hm : Measurable (fun x => ENNReal.ofReal (output f x - 4.65) * lifted f φ x) :=
    ((output_meas hf).sub measurable_const).ennreal_ofReal.mul (lifted_meas hf hφ)
  rw [lintegral_prod _ hm.aemeasurable]
  refine lintegral_congr (fun z => ?_)
  by_cases hz : high f z
  · rw [ite_eq_left hz]
    refine lintegral_congr fun u => ?_
    simp only [lifted,hz,ite_true]
    rfl
  · simp only [lifted,hz,ite_false,mul_zero,lintegral_zero]

end GaussianTilts.Paper.Balanced.Wrapper
