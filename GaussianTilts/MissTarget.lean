module

public import GaussianTilts.MissProjection
public import GaussianTilts.PilotTranslation
public import GaussianTilts.Proposition3

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Set Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Miss

open Paper

/-! The hidden cap remains detectable after any of the permitted output roundings. -/

variable {b d : ℕ} {R : Fin d → ℝ → ℝ} {v : Space d} {L a h r : ℝ}

def detection (R : Fin d → ℝ → ℝ) (L r : ℝ) (v : Space d) : Set (Space d) :=
  (fun z => z - offset R) ⁻¹' cap (L/4) (3*r) v

theorem detection_ms (R : Fin d → ℝ → ℝ) (L r : ℝ) (v : Space d) :
    MeasurableSet (detection R L r v) :=
  (cap_measurable v).preimage (measurable_id.sub_const _)

def reliable (R : Fin d → ℝ → ℝ) (v : Space d) (L a : ℝ) : Set (Space d) :=
  (badRadius d a ∪ ({z | L/4 ≤ |project v z|} ∪ low R v L))ᶜ

theorem reliable_ms (hR : ∀ i, Nearest b (R i)) (v : Space d) (L a : ℝ) :
    MeasurableSet (reliable R v L a) :=
  (badRadius_measurable.union ((measurableSet_le measurable_const
    (project_continuous _).abs.measurable).union (low_ms hR _ _))).compl

theorem reliable_prob (hR : ∀ i, Nearest b (R i)) (hv : ‖v‖ = 1) (hL : 0 < L) (ha : 0 < a) :
    1 - (radialError a + 56/L^2) ≤ (gaussian d).real (reliable R v L a) := by
  have hd : 0 < d := by
    by_contra! h
    have : d = 0 := by omega
    subst d
    have he : v = 0 := by ext i; exact Fin.elim0 i
    simp [he] at hv
  have hm : MeasurableSet (badRadius d a ∪ ({z | L/4 ≤ |project v z|} ∪ low R v L)) :=
    badRadius_measurable.union ((measurableSet_le measurable_const
      (project_continuous _).abs.measurable).union (low_ms hR _ _))
  rw [reliable,probReal_compl_eq_one_sub hm]
  refine sub_le_sub_left ((measureReal_union_le _ _).trans (add_le_add
    (radial_tail hd ha) ((measureReal_union_le _ _).trans ?_))) _
  refine (add_le_add (projection_tail hv hL) (low_bound hR hv hL)).trans_eq ?_
  ring

theorem reliable_point (hR : ∀ i, Nearest b (R i)) (hv : ‖v‖ = 1) (hL : 0 < L)
    (ha : 0 < a) (hh : L/4 ≤ h) (hh' : h ≤ 3*L/4)
    (hr : √d + a + 2*L ≤ r) {z : Space d} (hz : z ∈ reliable R v L a) :
    roundCoordinates R (L • v + z) ∈ detection R L r v ∧
    L^2/2 - L*h + Pilot.shiftLog (L • v) (L • v + z) =
      capPotential L h r v (L • v + z) := by
  have hz₁ : |‖z‖ - √d| < a := not_le.mp fun ht => hz (Or.inl ht)
  have hz₂ : |project v z| < L/4 := not_le.mp fun ht => hz (Or.inr (Or.inl ht))
  have hz₃ : L/4 < project v (reported R (L • v + z)) :=
    not_le.mp fun ht => hz (Or.inr (Or.inr ht))
  have hn : ‖L • v‖ = L := by simp [norm_smul,hv,abs_of_pos hL]
  have hu : ‖L • v + z‖ ≤ L + (√d+a) :=
    (norm_add_le _ _).trans (by rw [hn]; linarith [(abs_lt.mp hz₁).2])
  have hp : project v (L • v + z) = L + project v z := by
    simp [project,inner_add_right,real_inner_smul_right,hv]
  constructor
  · refine ⟨hz₃,?_⟩
    change ‖reported R (L • v + z)‖ < 3*r
    linarith [reported_norm hR (L • v + z),Real.sqrt_nonneg (d:ℝ)]
  · have hb : 0 ≤ project v (L • v + z) - h := by linarith [(abs_lt.mp hz₂).1]
    have hk : project v (L • v + z) - h ≤ r - ‖L • v + z‖ := by
      linarith [(abs_lt.mp hz₂).2]
    rw [capPotential,max_eq_left hb,min_eq_left (hk.trans (le_max_left _ _)),
      Pilot.shiftLog,hn,real_inner_smul_left,project]
    ring

theorem translate_event (t : Space d) {S : Set (Space d)} (hs : MeasurableSet S) :
    (gaussian d).real S =
      ∫ x, Real.exp (Pilot.shiftLog t x) * S.indicator (1 : Space d → ℝ) (x-t) ∂gaussian d := by
  rw [← Pilot.translate_integral t (v := fun x => S.indicator (1 : Space d → ℝ) (x-t))
    ((measurable_one.indicator hs).comp (measurable_id.sub_const _))]
  simp only [add_sub_cancel_left,integral_indicator_one hs]

theorem detected_mass (hR : ∀ i, Nearest b (R i)) (hv : ‖v‖ = 1) (hL : 0 < L)
    (ha : 0 < a) (hh : L/4 ≤ h) (hh' : h ≤ 3*L/4) (hr : √d + a + 2*L ≤ r) :
    Real.exp (L^2/2-L*h) * (1 - (radialError a + 56/L^2)) ≤
      ∫ x in roundCoordinates R ⁻¹' detection R L r v,
        Real.exp (capPotential L h r v x) ∂gaussian d := by
  have hs := (detection_ms R L r v).preimage (round_measurable hR)
  have hi := (cap_lipschitz (R := r) (h := h) hL.le hv).integrable_exp
  refine (mul_le_mul_of_nonneg_left (reliable_prob hR hv hL ha) (Real.exp_pos _).le).trans ?_
  rw [translate_event (L • v) (reliable_ms hR v L a),← integral_const_mul,
    ← integral_indicator hs]
  refine integral_mono_of_nonneg (Eventually.of_forall fun x => ?_)
    (hi.indicator hs) (Eventually.of_forall fun x => ?_)
  · exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (Real.exp_pos _).le
      (indicator_nonneg (fun _ _ => zero_le_one) _))
  · dsimp only
    by_cases hx : x - L • v ∈ reliable R v L a
    · obtain ⟨hmem,he⟩ := reliable_point hR hv hL ha hh hh' hr hx
      rw [add_sub_cancel] at hmem he
      rw [indicator_of_mem hx,indicator_of_mem (show x ∈ roundCoordinates R ⁻¹'
        detection R L r v from hmem),Pi.one_apply,mul_one,← Real.exp_add,he]
    · rw [indicator_of_notMem hx,mul_zero,mul_zero]
      exact indicator_nonneg (fun _ _ => (Real.exp_pos _).le) _

def detected (L h a : ℝ) :=
  Real.exp (L^2/2-L*h) * (1 - (radialError a + 56/L^2)) / capZ L h

theorem detected_probability (hR : ∀ i, Nearest b (R i)) (hv : ‖v‖ = 1)
    (hL : 0 < L) (ha : 0 < a) (hh : L/4 ≤ h) (hh' : h ≤ 3*L/4)
    (hr : √d + a + 2*L ≤ r) :
    detected L h a ≤
    ((tilt (capPotential L h r v)).map (roundCoordinates R)).real (detection R L r v) := by
  have hi := (cap_lipschitz (R := r) (h := h) hL.le hv).integrable_exp
  rw [measureReal_def,Measure.map_apply (round_measurable hR) (detection_ms _ _ _ _)]
  change _ ≤ ((gaussian d).tilted (capPotential L h r v)).real
    (roundCoordinates R ⁻¹' detection R L r v)
  rw [tilted_real_apply hi,detected]
  refine div_le_div₀ (integral_nonneg (fun _ => (Real.exp_pos _).le))
    (detected_mass hR hv hL ha hh hh' hr) (integral_exp_pos hi) ?_
  rw [← projected_hinge_Z hv]
  exact integral_mono hi (projected_hinge_integrable hv _ _)
    (fun _ => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (min_le_left _ _) hL.le))

end GaussianTilts.Miss
