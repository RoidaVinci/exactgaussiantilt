module

public import GaussianTilts.LatencyShrink
public import GaussianTilts.ProgramCompile

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Latency

open Bounded Allocation.Restart

namespace Retry
variable {X : Type} [MeasurableSpace X] [StandardBorelSpace X]
    {d : ℕ} {μ : Measure X} [IsProbabilityMeasure μ] {E : Set X} {w : X → ℕ}
    {out : X → Space d} {f : Space d → ℝ} {ν : Measure (Space d)}
    {P : Program (Space d) X (Unit ⊕ Space d)} {u v D M : ℝ}

/-- Repeated trials, charged until success, on a single Gaussian seed. -/
def loop (P : Program (Space d) X (Unit ⊕ Space d)) (μ : Measure X)
    [IsProbabilityMeasure μ] : Sampler d := P.repeatTrials.compile (stream μ)

def Guarantee (P : Sampler d) (f : Space d → ℝ) (ν : Measure (Space d)) (u : ℝ) : Prop :=
  (∀ᵐ t ∂seedLaw, P.Terminates f t) ∧ seedLaw.map (P.out f) = ν ∧
    (∫⁻ t, xp (u*P.count f t) ∂seedLaw) ≤ 2

theorem small (hu : 0 ≤ u) (hv : 0 < v) (hD : 0 < D)
    (hb : 2*u*M*D ≤ v) {a p : ℝ≥0∞}
    (ha : a ≤ ENNReal.ofReal M) (hp : 1 ≤ ENNReal.ofReal D * p) :
    2 * (ENNReal.ofReal (u/v) * a) ≤ p := by
  apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hD).ne' ENNReal.ofReal_ne_top).mp
  refine le_trans ?_ hp
  have h : D * (2 * ((u/v) * M)) ≤ 1 := by
    rw [show D * (2 * ((u/v) * M)) = (2*u*M*D)/v by ring]
    exact (div_le_one hv).mpr hb
  have h' := ENNReal.ofReal_le_one.mpr h
  rw [ENNReal.ofReal_mul hD.le,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),
    ENNReal.ofReal_mul (div_nonneg hu hv.le)] at h'
  norm_num at h'
  exact (mul_le_mul' le_rfl (mul_le_mul' le_rfl (mul_le_mul' le_rfl ha))).trans h'

theorem loop_correct (hE : MeasurableSet E) (hw : Measurable w) (ho : Measurable out)
    (hr : ∀ᵐ x ∂μ, P.RunsLE f x (Program.answer E out x) (w x))
    (hl : (μ.restrict E).map out = μ E • ν)
    (hp : 1 ≤ ENNReal.ofReal D * μ E)
    (hm : (∫⁻ x, charge w v x ∂μ) ≤ ENNReal.ofReal M)
    (hD : 0 < D) (hu : 0 ≤ u) (huv : u ≤ v) (hv : 0 < v) (hb : 2*u*M*D ≤ v) :
    Guarantee (loop P μ) f ν u := by
  have hs : μ E ≠ 0 := by
    intro h
    simp [h] at hp
  have hr' := Program.runsLE_repeat_ae hE hs hr
  refine ⟨Program.compile_terminates hr',?_,?_⟩
  · rw [loop,Program.compile_law hr' (report_measurable hE ho),
      report_law μ hE hs ho,hl,smul_smul,ENNReal.inv_mul_cancel hs (measure_ne_top μ E),
      one_smul]
  · have hwork := restart hE hw hs hu huv hv (small hu hv hD hb hm hp)
    change (∫⁻ t, charge (count E w) u t ∂stream μ) ≤ 2 at hwork
    rw [← (Program.decode_law (stream μ)).lintegral_comp
      (charge_m (count_measurable hE hw) u)] at hwork
    refine le_trans (lintegral_mono_ae ?_) hwork
    filter_upwards [Program.compile_ae hr'] with t ht
    exact xp_mono (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ht.2.2) hu)

end Retry

end GaussianTilts.Latency
