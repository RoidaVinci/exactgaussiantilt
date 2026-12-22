module

public import GaussianTilts.FreshAccepted
public import GaussianTilts.Complete

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter
open scoped ENNReal
noncomputable section
namespace GaussianTilts.Paper

namespace Fresh
open Allocation
variable {d : ℕ} {K : Kernel (E d) ℝ} [IsMarkovKernel K]
  {f : E d → ℝ} {ξ B r D : ℝ} {Y : E d → unitInterval → ℝ}
  {P : Proposal d}

def factor (r D : ℝ) := (r / Real.exp (-4)) * (D+2)

theorem Fit.repeats (hp : Fit P K f) (h : Support K f ξ) (hξ : ξ ≤ 1)
    (hf : Lip (√B) f) (hY : Measurable (Function.uncurry Y)) (hlaw : ∀ x, volume.map (Y x) = K x)
    (hr : 1 ≤ r) (hD : 0 < D) (hB : 0 ≤ B)
    (hc : queryCost ((tables P.site K).prod P.tree.μ) P.N r ≤ ENNReal.ofReal (D * scale B)) :
    P.Repeats K Y r (ENNReal.ofReal (factor r D * (1+√B) * Real.exp (B/8))) := by
  have hm := P.accept_m hY
  have hm' := hp.success h hξ hf hY hlaw
  have hp' := (hp.mass_lower h hξ hf).trans_eq hm'.symm
  have hne := (lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (Real.exp_pos _)) hp').ne'
  refine ⟨Restart.index (P.accept Y), Restart.index_measurable hm,
    (Restart.stops_ae (P.law K) hm hne).mono (fun _ ht => Restart.hit_index ht),
    Restart.report_measurable hm P.output_m, Restart.count_measurable hm P.paid_m, ?_, ?_⟩
  · refine (Restart.report_law _ hm hne P.output_m).trans ?_
    rw [hp.accepted h hξ hf hY hlaw, ← hm', smul_smul,
      ENNReal.inv_mul_cancel hne (measure_ne_top _ _), one_smul]
    rfl
  · let p := (P.law K).real (P.accept Y)
    have hp₀ : Real.exp (-4) ≤ p := by
      simpa only [ENNReal.toReal_ofReal (Real.exp_pos _).le,p,measureReal_def]
        using ENNReal.toReal_mono (measure_ne_top _ _) hp'
    have hp₁ := (Real.exp_pos _).trans_le hp₀
    have hscale := Normalizer.scale_one hB
    have hd : 0 ≤ D * scale B := mul_nonneg hD.le (scale_pos _).le
    refine (Restart.cost_bound hm P.paid_m hp₁ (ofReal_measureReal (measure_ne_top _ _)).symm hr).trans ?_
    refine (mul_le_mul' (ENNReal.ofReal_mono (div_le_div_of_nonneg_left
      (zero_le_one.trans hr) (Real.exp_pos _) hp₀)) (P.paid_bound hr hc hd)).trans ?_
    rw [← ENNReal.ofReal_mul (div_nonneg (zero_le_one.trans hr) (Real.exp_pos _).le)]
    refine ENNReal.ofReal_mono ?_
    change r / Real.exp (-4) * (D * scale B + 2) ≤ _
    rw [mul_assoc (factor r D), ← show scale B = (1+√B)*Real.exp (B/8) from rfl, factor, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) (div_nonneg (zero_le_one.trans hr)
      (Real.exp_pos _).le)

theorem mesh {c : ℝ} (hc : 0 < c) (hB : 0 ≤ B)
    (ht : ξ ≤ tolerance d B (min c 1 / 2)) :
    ∃ a δ : ℝ, 0 < a ∧ 0 ≤ δ ∧ ξ ≤ δ ∧ δ ≤ 1 ∧ δ ≤ tolerance d B c ∧
      gridBudget d (√B) a ξ ≤ δ := by
  let δ := tolerance d B (min c 1)
  have hδ : 0 < δ := by unfold δ tolerance; positivity
  have hξ : ξ ≤ δ/2 := by
    unfold δ tolerance
    unfold tolerance at ht
    convert ht using 1
    ring
  let w := √B * √(d:ℝ)
  have hw : 0 ≤ w := by unfold w; positivity
  let a := δ / (2 * (1+w))
  refine ⟨a, δ, by unfold a; positivity, hδ.le, by linarith, ?_, ?_, ?_⟩
  · have hden : 1 ≤ (1+(d:ℝ))^3 * (1+B)^6 :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by simp)) (one_le_pow₀ (by linarith))
    exact (div_le_self (le_min hc.le zero_le_one) hden).trans (min_le_right _ _)
  · exact div_le_div_of_nonneg_right (min_le_left _ _) (by positivity)
  · have hm : a * w ≤ δ/2 := by
      rw [show a = δ / (2 * (1+w)) from rfl, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith
    unfold gridBudget
    rw [mul_comm (√B) a, mul_assoc]
    exact (add_le_add hξ hm).trans_eq (by ring)

end Fresh

open Fresh

/-- A countable independent table gives a robust proposal. One fresh
reply at its output removes the entire discretization and noise bias. -/
theorem fresh : FreshClaim := by
  intro r hr
  obtain ⟨c,D,hc,hD,hR⟩ := GaussianTilts.theorem2 r hr
  have hr' := zero_lt_one.trans_le hr
  refine ⟨min c 1 / 2, factor r D, by positivity, by unfold factor; positivity, ?_⟩
  intro d B ξ hB _ ht
  obtain ⟨a,δ,ha,hδ,hξ,hδ',htol,hbudget⟩ := mesh hc hB (d := d) (ξ := ξ) ht
  obtain ⟨P,hP⟩ := hR d B δ hB hδ htol
  refine ⟨proposal P a, ?_⟩
  intro K hK f hf h
  obtain ⟨he,hfit,hcost⟩ := proposal_correct hP hr' ha hbudget hδ' hf h
  have ho := h.observed hf
  have hi := observed_iff.mp ho
  exact ⟨unread _ K, he, ho, integral_exp_pos hi.integrable_exp, hi.probability,
    K.exists_measurable_map_eq_unitInterval, fun _ hY hlaw =>
      hfit.repeats h (hξ.trans hδ') hf hY hlaw hr hD hB hcost,
    h.constant_noise hf⟩

end GaussianTilts.Paper
