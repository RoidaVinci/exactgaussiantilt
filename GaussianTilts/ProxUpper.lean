module

public import GaussianTilts.ProxConditional
public import GaussianTilts.ProxForm
public import GaussianTilts.TransportExtensionVariance

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Paper.Prox

open Pilot
open scoped MeasureTheory

open Transport
variable {d : ℕ} {G α b : ℝ} {V v : E d → ℝ}
  {K : Kernel (E d) (E d)} [IsMarkovKernel K]

theorem smooth_bm (hv : ContDiff ℝ 1 v) (hb : testBound v) : BM v := by
  obtain ⟨C,hC⟩ := hb
  exact ⟨hv.continuous.measurable,C,fun x => (hC x).1⟩

theorem average_conditional (hG : 0 < G) (h : Lip G V)
    (hv : ContDiff ℝ 1 v) (hb : testBound v) (x : E d) :
    step G V (fun t => v t ^ 2) x - blur G (fun y => (cond G V v y)^2) x ≤
      4/G^2 * step G V (energy v) x := by
  have hm := smooth_bm hv hb
  have h₁ := ((cond_bm hG h hm.sq).comp (shift_m G x)).int (gaussian d)
  have h₂ := ((cond_bm hG h hm).sq.comp (shift_m G x)).int (gaussian d)
  have h₃ := ((cond_bm hG h (energy_test hb)).comp (shift_m G x)).int (gaussian d)
  unfold step blur
  rw [← integral_sub h₁ h₂,← integral_const_mul]
  exact integral_mono (h₁.sub h₂) (h₃.const_mul _) fun _ => conditional_pi hG h hv hb _

theorem form_le (hG : 0 < G) (h : admissible G V) (hK : Transition G V K)
    (hv : ContDiff ℝ 1 v) (hb : testBound v) :
    form (equilibrium V) K v ≤ 4/G^2 * ∫ x, energy v x ∂equilibrium V := by
  have := equilibrium_prob h
  have hm := smooth_bm hv hb
  have h₁ := (step_bm hG h.1 hm.sq).int (equilibrium V)
  have h₂ := (blur_bm G (cond_bm hG h.1 hm).sq).int (equilibrium V)
  have h₃ := (step_bm hG h.1 (energy_test hb)).int (equilibrium V)
  rw [form_bm hG h hK hm,cross_eq hG h hm,← stationary hG h hm.sq,
    ← stationary hG h (energy_test hb),← integral_sub h₁ h₂,← integral_const_mul]
  exact integral_mono (h₁.sub h₂) (h₃.const_mul _) (average_conditional hG h.1 hv hb)

/-- Extension from compact test functions avoids assuming a minimizer
for the Poincaré quotient. -/
theorem upper (hG : 0 < G) (h : admissible G V) (hK : Transition G V K)
    (ha : optimal (equilibrium V) α) (hg : hasGap (equilibrium V) K b) :
    b ≤ 4*α/G^2 := by
  have := equilibrium_prob h
  have ha' := ha.1
  rcases le_or_gt b 0 with hb|hb
  · exact hb.trans (by positivity)
  have hp : CompactPoincare (equilibrium V) (b * G^2/4)⁻¹ := by
    refine ⟨by positivity,fun v hv hc => ?_⟩
    have ht := Cutoff.compact_test hv hc
    have he := (hg v ((smooth_bm hv ht).mem_two _)).trans (form_le hG h hK hv ht)
    refine ((le_inv_mul_iff₀ hb).mpr he).trans_eq ?_
    change b⁻¹*(4/G^2*(∫ x, energy v x ∂equilibrium V)) =
      (b*G^2/4)⁻¹*(∫ x, energy v x ∂equilibrium V)
    field_simp
  have hh := ha.2.2 (b * G^2/4) (by positivity) hp.extend
  rw [le_div_iff₀ (by positivity : 0 < G^2)]
  linarith

end GaussianTilts.Paper.Prox
