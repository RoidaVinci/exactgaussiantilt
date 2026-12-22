module

public import GaussianTilts.MissJointTV
public import GaussianTilts.Proposition3

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Set Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Miss.Joint

open Paper

variable {k m n : ℕ} {L h R ε q M a u : ℝ}

theorem section_lower (hk : 1 ≤ k) (hL : 4 ≤ L)
    (A : Algorithm (E (k*m+1)) (E (k*m+1))) (hn : A.Capped n)
    (hf : ∀ f, Lip L f → A.Solves f 1 ⊤ (TV f ε)) {g : Family k m}
    (hg : ∀ i, ‖unitDir (g i)‖ = 1)
    (ha : ∀ i, 1 / (32*k:ℝ) ≤ signalMass L h R (unitDir (g i))) :
    (1 / (2:ℝ)^14)^k - ε ≤
      seedLaw.real ((fun t => (t,g)) ⁻¹' cover A.policy n L h R) := by
  have he (S) := ((hf _ (hard_lip hL h R S hg)).simulate zero_lt_one).2.1
    (positive (k*m)) (positive_measurable _)
  have h₁ := (alt_target hk hL hg ha).trans (alt_tv he)
  have h₂ := alt_output A.policy (policy_done hn) hk L h R g
  have h₃ : (1 / (2:ℝ)^13)^k = (1 / (2:ℝ)^14)^k * 2^k := by
    rw [← mul_pow]
    norm_num
  apply le_of_mul_le_mul_right _ (show 0 < (2:ℝ)^k by positivity)
  linarith

theorem finite_lower (hk : 1 ≤ k) (hm : 0 < m) (hL : 4 ≤ L) (hf : FitsCap n ε L)
    (ha : ∀ v : Space m, ‖v‖ = 1 → 1 / (32*k:ℝ) ≤ signalMass L h R v)
    (hq : 0 ≤ q)
    (hu : ∀ (i : Fin k) (z : Space (k*m+1)), (gaussian m).real (hitsAt h R i z) ≤ q) :
    (1 / (2:ℝ)^14)^k - ε ≤ (2*n*q)^k := by
  obtain ⟨A,hn,hA⟩ := hf (k*m+1) (Nat.succ_pos _)
  refine le_trans ?_ (cover_upper A.policy L n hq hu)
  rw [measureReal_def,← ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)]
  apply lower_by_sections (measurable_cover _ _ _ _ _)
  filter_upwards [good_directions k hm] with g hg
  rw [ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)]
  exact section_lower hk hL A hn hA hg (fun i => ha _ (hg i))

theorem finite_threshold (hk : 1 ≤ k) (hL : 4 ≤ L) (hf : FitsCap n ε L)
    (ht : tail h ≤ 1/(4*k:ℝ)) (hu : 0 < u) (huh : u < h)
    (ha : 0 < a) (hz : 1 + 1/(5*k:ℝ) ≤ massLower L h M a) :
    (1 / (2:ℝ)^14)^k - ε ≤ (2*n*(tail u + radialError a))^k := by
  obtain ⟨j,hR⟩ := exists_cap_dimension huh a M
  let R := Real.sqrt (↑(j+1 : ℕ)) + a + M
  have hq := add_nonneg (tail_pos u).le (radialError_nonneg a)
  refine finite_lower (h := h) (R := R) hk (Nat.succ_pos j) hL hf ?_ hq ?_
  · intro v hv
    have hb := signal_lower (Nat.succ_pos j) (by linarith : 0 ≤ L) hv ha (le_refl R) h
    have he : 4 * (1/(32*k:ℝ)) + 1/(4*k:ℝ)*(1/4) ≤ 1/(5*k:ℝ) := by
      have hk' : (0:ℝ) < k := by exact_mod_cast hk
      field_simp
      norm_num
    linarith
  · intro i z
    rw [measureReal_def,← ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hq]
    exact cap_query_bound (Nat.succ_pos j) (hu.trans huh) hu ha hR
      (block i (Transport.rest z))

theorem threshold_limit (hk : 1 ≤ k) (hL : 4 ≤ L) (hf : FitsCap n ε L)
    (hh : 0 < h) (ht : tail h ≤ 1/(4*k:ℝ)) (hz : 1 + 1/(5*k:ℝ) < capZ L h) :
    (1 / (2:ℝ)^14)^k - ε ≤ (2*n*tail h)^k := by
  have hl : 0 < L := by linarith
  apply ge_of_tendsto (((query_limit hl h).const_mul (2*n:ℝ)).pow k)
  filter_upwards [(trial_threshold_limit h).eventually (lt_mem_nhds hh),
    (mass_lower_limit hl h).eventually (lt_mem_nhds hz), eventually_gt_atTop 0] with M hM hz' hm
  exact finite_threshold hk hL hf ht hM (sub_lt_self _ (inv_pos.mpr hm))
    (Real.exp_pos _) hz'.le

end GaussianTilts.Miss.Joint
