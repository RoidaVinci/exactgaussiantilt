module

public import GaussianTilts.MissSignal

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Set Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Miss

open Paper

variable {b d : ℕ} {R : Fin d → ℝ → ℝ} {i : Fin d}
  {L θ : ℝ} {f : E d → ℝ}

def positive (i : Fin d) := coordEvent i (Ioi 0)

theorem positive_ms (i : Fin d) : MeasurableSet (positive i) :=
  ms_coord i measurableSet_Ioi

theorem positive_prob (hR : ∀ j, Nearest b (R j)) (i : Fin d) :
    (gaussian d).real (roundCoordinates R ⁻¹' positive i) ≤ 1/2 := by
  rw [← seed_positive,← coordProb i measurableSet_Ioi]
  exact measureReal_mono fun x hx => (round_sign hR i (x i)).2 hx

theorem positive_preimage (hR : ∀ j, Nearest b (R j)) (hf : Witness i L θ f)
    (x : E d) (hx : x ∉ roundCoordinates R ⁻¹' positive i) : f x = 0 :=
  hf.vanish x (le_of_not_gt fun h => hx ((round_sign hR i (x i)).1 h))

theorem tilt_zero_real (s : Set (E d)) : (tilt (fun _ : E d => 0)).real s =
    (gaussian d).real s := by
  change ((gaussian d).tilted (fun _ : E d => 0)).real s = _
  rw [tilted_real_apply (input_zero d 0).integrable_exp]
  simp

theorem Witness.integrable_exp (hL : 0 ≤ L) (hf : Witness i L θ f) :
    Integrable (fun x => Real.exp (f x)) (gaussian d) := by
  have h : IsInput L f := LipschitzWith.of_dist_le_mul fun x y => by
    rw [Real.dist_eq,dist_eq_norm,Real.coe_toNNReal L hL]
    exact hf.lip x y
  exact h.integrable_exp

theorem Witness.Z_bounds (hL : 0 ≤ L) (hf : Witness i L θ f) :
    θ/11664+1 ≤ Z f ∧ Z f ≤ 3 := by
  have hi := bounded_integrable hL hf.lip hf.bound
  have he := hf.integrable_exp hL
  change θ/11664+1 ≤ ∫ x, Real.exp (f x) ∂gaussian d ∧ _
  constructor
  · have h := integral_mono (hi.add (integrable_const (1:ℝ))) he
      (fun x => Real.add_one_le_exp (f x))
    simp only [Pi.add_apply,integral_add hi (integrable_const _)] at h
    simpa using le_trans (add_le_add_left hf.mean _) h
  · have h := integral_mono he (integrable_const (3:ℝ))
      (fun x => (Real.exp_le_exp.mpr (hf.bound x).2).trans exp_one_le_three)
    simpa [Z,gaussian] using h

/-- A single event detects the tilt, uniformly in all rounding precisions. -/
theorem positive_gain (hR : ∀ j, Nearest b (R j))
    (hL : 0 ≤ L) (hθ : 0 ≤ θ) (hf : Witness i L θ f) :
    θ / 80000 ≤ ((tilt f).map (roundCoordinates R)).real (positive i) -
      ((tilt (fun _ : E d => 0)).map (roundCoordinates R)).real (positive i) := by
  let S := roundCoordinates R ⁻¹' positive i
  have hm := round_measurable hR
  have hs := (positive_ms i).preimage hm
  have hp : (gaussian d).real S ≤ 1/2 := positive_prob hR i
  have he := hf.integrable_exp hL
  have ht : (tilt f).real S = ((Z f - 1) + (gaussian d).real S) / Z f := by
    change ((gaussian d).tilted f).real S = _
    rw [tilted_real_apply he]
    have hcomp : (∫ x in Sᶜ, Real.exp (f x) ∂gaussian d) = 1 - (gaussian d).real S := by
      rw [← probReal_compl_eq_one_sub hs]
      calc
        _ = ∫ _x in Sᶜ, (1:ℝ) ∂gaussian d := by
          refine setIntegral_congr_fun hs.compl fun x hx => ?_
          rw [positive_preimage hR hf x hx, Real.exp_zero]
        _ = _ := by simp [S]
    have h := integral_add_compl hs he
    rw [hcomp] at h
    congr 1
    change _ = ((∫ x, Real.exp (f x) ∂gaussian d) - 1) + _
    linarith
  rw [measureReal_def,Measure.map_apply hm (positive_ms i),measureReal_def,
    Measure.map_apply hm (positive_ms i)]
  change _ ≤ (tilt f).real S - (tilt (fun _ : E d => 0)).real S
  rw [ht,tilt_zero_real]
  obtain ⟨hz,hz'⟩ := hf.Z_bounds hL
  have hzpos : 0 < Z f := by linarith
  rw [le_sub_iff_add_le,le_div_iff₀ hzpos]
  have h₁ := mul_le_mul_of_nonneg_right hp (show 0 ≤ Z f - 1 by linarith)
  have h₂ := mul_le_mul_of_nonneg_left hz' hθ
  nlinarith

end GaussianTilts.Miss
