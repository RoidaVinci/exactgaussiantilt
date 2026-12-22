module

public import GaussianTilts.HardDeriv

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set Metric
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Paper.Hard

variable {d m n : ℕ} {z : E d → ℝ} {p q ε a : ℝ}

theorem UnitWeight.int (hz : UnitWeight z) (p : ℝ) :
    IntegrableOn z (region d p) := by
  refine (integrableOn_const (C := (1:ℝ)) (region_fin d p)).mono' hz.1.aestronglyMeasurable ?_
  exact Eventually.of_forall fun v => (Real.norm_of_nonneg (hz.2 v).1).trans_le (hz.2 v).2

theorem UnitWeight.shell (hz : UnitWeight z) (hpq : p ≤ q)
    (h : ∀ v, p ≤ ‖v‖^2 → ‖v‖^2 < q → |z v - a| ≤ ε) :
    |(ballMass z q - ballMass z p) - a * (ballMass (full d) q - ballMass (full d) p)| ≤
      ε * (ballMass (full d) q - ballMass (full d) p) := by
  have hs : region d p ⊆ region d q := fun _ hv => lt_of_lt_of_le hv hpq
  have hf := (measure_mono (sdiff_subset (s := region d q) (t := region d p))
    (μ := volume)).trans_lt (lt_top_iff_ne_top.mpr (region_fin d q))
  have hb := norm_setIntegral_le_of_norm_le_const (f := fun v => z v - a) (C := ε) hf
    (fun v hv => by rw [Real.norm_eq_abs]; exact h v (le_of_not_gt hv.2) hv.1)
  rw [integral_sub ((hz.int q).mono_set sdiff_subset)
       (integrableOn_const hf.ne),setIntegral_sdiff (region_m d p) (hz.int q) hs,
       setIntegral_const,smul_eq_mul,mul_comm _ a,
       measureReal_sdiff hs (region_m d p) (region_fin d q),Real.norm_eq_abs] at hb
  rw [full_mass,full_mass]
  exact hb

theorem UnitWeight.ratio (hz : UnitWeight z) (hε : 0 < ε) {T : ℝ → ℝ}
    (hc : ContinuousAt T p) (h : ∀ᶠ v in 𝓝 p, ∀ x : E d, ‖x‖^2 = v → |z x - T v| ≤ ε)
    {B V : ℝ} (hB : HasDerivAt (ballMass z) B p) (hV : HasDerivAt (ballMass (full d)) V p) :
    |B - T p * V| ≤ 2*ε*V := by
  have hb := hB.tendsto_slope_zero_right
  have hv := hV.tendsto_slope_zero_right
  refine le_of_tendsto_of_tendsto (hb.sub (hv.const_mul (T p))).abs (hv.const_mul (2*ε)) ?_
  obtain ⟨δ,hδ,hδ'⟩ := Metric.eventually_nhds_iff.mp (h.and (hc.eventually (ball_mem_nhds _ hε)))
  filter_upwards [eventually_mem_nhdsWithin, (gt_mem_nhds hδ : Iio δ ∈ 𝓝 (0:ℝ)).filter_mono
    (nhdsWithin_le_nhds (s := Ioi 0))] with t ht htδ
  change 0 < t at ht
  change t < δ at htδ
  have hh := hz.shell (p := p) (q := p+t) (a := T p) (ε := 2*ε) (by linarith) <| by
    intro v hpv hv
    have hs : dist (‖v‖^2) p < δ := by
      rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hpv)]
      linarith
    obtain ⟨he,htp⟩ := hδ' hs
    rw [Real.dist_eq] at htp
    exact (abs_sub_le _ (T (‖v‖^2)) _).trans (by linarith [he v rfl])
  simp only [smul_eq_mul]
  rw [mul_left_comm (T p), ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr ht),
    mul_left_comm (2*ε)]
  exact mul_le_mul_of_nonneg_left hh (by positivity)

theorem full_deriv (hd : d = 2*(m+1+n)) (hp : 0 < p) :
    HasDerivAt (ballMass (full d))
      (unitVol d * (((m:ℝ)+1+n) * p^(m+n))) p := by
  have h := ((hasDerivAt_id' p).fun_pow (m+1+n)).const_mul (unitVol d)
  rw [show m+1+n-1 = m+n by omega,mul_one,Nat.cast_add,Nat.cast_add,Nat.cast_one] at h
  apply h.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hp] with t ht
  rw [full_mass,vol_pos ht hd]

theorem full_eq (n : ℕ) (hm : 0 < m) (hp : 0 < p) :
    unitVol (2*(m+1)) * (((m:ℝ)+1) * rad (full (2*n)) m p) =
      unitVol (2*(m+1)+2*n) * (((m:ℝ)+1+n) * p^(m+n)) :=
  ((full_w (2*n)).mass_deriv hm (mass_split _ (Nat.succ_pos _)) p).unique
    (full_deriv (m := m) (n := n) (by omega) hp)

end GaussianTilts.Paper.Hard
