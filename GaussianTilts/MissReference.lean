module

public import GaussianTilts.MissAdaptive
public import GaussianTilts.MissTarget

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Set Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Miss

open Paper

variable {b d : ℕ} {R : Fin d → ℝ → ℝ} {L h r a ε : ℝ}

def zeroReport (P : Sampler d) (R : Fin d → ℝ → ℝ) (z : ℝ) :=
  P.out (zeroOracle d) z - offset R

theorem zeroReport_ms (P : Sampler d) (R : Fin d → ℝ → ℝ) :
    Measurable (zeroReport P R) :=
  (P.out_measurable (f := zeroOracle d) measurable_const).sub_const _

def referenceEvent (P : Sampler d) (R : Fin d → ℝ → ℝ) (L r : ℝ) :
    Set (ℝ × Space d) :=
  {z | zeroReport P R z.1 ∈ hiddenCap (L/4) (3*r) z.2}

theorem referenceEvent_ms (P : Sampler d) (R : Fin d → ℝ → ℝ) (L r : ℝ) :
    MeasurableSet (referenceEvent P R L r) := by
  let g : ℝ × Space d → Space d × Space d := fun z => (z.2,zeroReport P R z.1)
  have hm : Measurable g :=
    measurable_snd.prodMk ((zeroReport_ms P R).comp measurable_fst)
  have he : referenceEvent P R L r =
      g ⁻¹' {z : Space d × Space d | z.2 ∈ hiddenCap (L/4) (3*r) z.1} := rfl
  rw [he]
  exact hm (hiddenCap_measurable d (L/4) (3*r))

theorem referenceEvent_prob (P : Sampler d) (R : Fin d → ℝ → ℝ)
    (hd : 0 < d) (hL : 0 < L) (ha : 0 < a) (hr : r ≤ 2*(√d-a)) :
    (seedLaw.prod (gaussian d)).real (referenceEvent P R L r) ≤ tail (L/24) + radialError a := by
  have hc : (L/24)*(3*r) ≤ (L/4)*(√d-a) := by
    linarith only [mul_le_mul_of_nonneg_left hr hL.le]
  have hq (z : ℝ) :
      (gaussian d).real (Prod.mk z ⁻¹' referenceEvent P R L r) ≤ tail (L/24) + radialError a :=
    (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _)
      (add_nonneg (tail_pos _).le (radialError_nonneg _))).mp
        (cap_query_bound hd (show 0 < L/4 by positivity) (show 0 < L/24 by positivity)
          ha hc (zeroReport P R z))
  rw [sections _ _ (referenceEvent_ms P R L r)]
  exact (integral_mono_of_nonneg (Eventually.of_forall (fun _ => measureReal_nonneg))
    (integrable_const _) (Eventually.of_forall hq)).trans_eq (by simp)

theorem cap_zero (v : Space d) (hh : 0 < h) (L r : ℝ) :
    capPotential L h r v 0 = 0 := by
  apply cap_vanishes
  intro hx
  have ht : h < project v 0 := hx.1
  simp [project] at ht
  exact hh.not_gt ht

theorem reference_capture (P : Sampler d)
    (hz : ∀ᵐ z ∂seedLaw, P.Terminates (zeroOracle d) z)
    (R : Fin d → ℝ → ℝ) (g : Space d) (L h r : ℝ) :
    seedLaw ((P.out (capPotential L h r (unitDir g))) ⁻¹' detection R L r (unitDir g)) ≤
      seedLaw ((fun z => (z,g)) ⁻¹'
        (hits P (hiddenCap h r) ∪ referenceEvent P R L r)) := by
  apply measure_mono_ae
  filter_upwards [hz] with z ht
  intro hu
  by_cases hx : (z,g) ∈ hits P (hiddenCap h r)
  · exact Or.inl hx
  · have hag := agree_until_hit P (g := capPotential L h r (unitDir g)) ht hx
      (fun _ hmiss => cap_vanishes hmiss)
    right
    change P.out (zeroOracle d) z ∈ detection R L r (unitDir g)
    rw [← hag]
    exact hu

end GaussianTilts.Miss
