module

public import GaussianTilts.MissCost
public import GaussianTilts.Lower

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Set Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Miss

open Paper

/-! The dimension limit is taken at fixed L and threshold first. The orthant
error may then be made arbitrarily small as L tends to infinity. -/

variable {L h t x ε δ : ℝ}

def limitLoss (L h ε δ : ℝ) :=
  1 - Real.exp (L^2/2-L*h) * (1 - 56/L^2) / capZ L h + ε + tail (L/24) + δ

theorem loss_limit (hL : 0 < L) (h ε δ : ℝ) :
    Tendsto (fun M : ℝ => loss L h (Real.exp (L*M)) ε δ)
      atTop (𝓝 (limitLoss L h ε δ)) := by
  have h₀ := radial_error_limit hL
  have h₁ := ((tendsto_const_nhds (x := (1:ℝ))).sub (h₀.add_const (56/L^2))).const_mul
    (Real.exp (L^2/2-L*h))
  have h₂ := (((tendsto_const_nhds (x := (1:ℝ))).sub
    (h₁.div_const (capZ L h))).add_const ε).add_const (tail (L/24))
  simpa only [loss,detected,limitLoss,zero_add,mul_zero,add_zero] using (h₂.add (h₀.const_mul 2)).add_const δ

theorem dimension_limit (hL : 0 < L) (hh : L/4 ≤ h) (hh' : h ≤ 3*L/4)
    (hb : ∀ t, h/2 ≤ t → BoundAt t δ) (hp : 0 < limitLoss L h ε δ) :
    ENNReal.ofReal (-Real.log (limitLoss L h ε δ) / tail h) ≤ roundedSampling ε L := by
  have hn := ((loss_limit hL h ε δ).log hp.ne').neg
  have ht := tail_continuous.continuousAt.tendsto.comp (trial_threshold_limit h)
  refine le_of_tendsto (ENNReal.tendsto_ofReal (hn.div ht (tail_pos h).ne')) ?_
  filter_upwards [eventually_gt_atTop 0,(trial_threshold_limit h).eventually
    (lt_mem_nhds (half_lt_self (show 0 < h by linarith)))] with M hM hm
  exact finite_rounded hL (Real.exp_pos _) hh hh' hm.le (sub_lt_self _ (inv_pos.mpr hM))
    (hb _ hm.le)

theorem critical_window (x : ℝ) : ∀ᶠ L : ℝ in atTop,
    L/4 ≤ critical x L ∧ critical x L ≤ 3*L/4 := by
  have ht : Tendsto (fun L : ℝ => Real.log x / L) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  filter_upwards [eventually_gt_atTop 4,
    ht.eventually (lt_mem_nhds (by norm_num : (-1:ℝ) < 0)),
    ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1))] with L hL hm hp
  unfold critical
  constructor <;> linarith

theorem tail_vanish : Tendsto tail atTop (𝓝 0) := by
  have ht := (tendsto_const_nhds (x := (1:ℝ))).sub Phi_tendsto
  rw [sub_self] at ht
  exact ht.congr fun u => (tail_eq u).symm

theorem limitLoss_critical (hx : 0 < x) (ε δ : ℝ) :
    Tendsto (fun L => limitLoss L (critical x L) ε δ) atTop (𝓝 (ε+1/(1+x)+δ)) := by
  have ht : Tendsto (fun L : ℝ => 56/L^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num : (2:ℕ) ≠ 0))
  have hz := ((tendsto_const_nhds (x := (1:ℝ))).sub ht).const_mul x
  have hv := hz.div (capZ_critical hx) (by positivity)
  have hu := tail_vanish.comp (tendsto_id.atTop_div_const (by norm_num : (0:ℝ) < 24))
  have hk := ((((tendsto_const_nhds (x := (1:ℝ))).sub hv).add_const ε).add hu).add_const δ
  rw [sub_zero,mul_one,add_zero,show 1-x/(1+x)+ε = ε+1/(1+x) by field_simp; ring] at hk
  refine hk.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with L hL
  have he : L^2/2-L*critical x L = Real.log x := by
    unfold critical
    field_simp
    ring
  simp only [limitLoss,he,Real.exp_log hx,Function.comp_apply,id_eq,Pi.div_apply]

theorem fixed_slack (hx : 0 < x) (hε : 0 ≤ ε) (hδ : 0 < δ) :
    ENNReal.ofReal (-Real.log (ε + 1/(1+x) + δ) / √(2*x/π)) ≤
      liminf (fun L => roundedSampling ε L / ENNReal.ofReal (rate L)) atTop := by
  have hu := limitLoss_critical hx ε δ
  have hp : 0 < ε + 1/(1+x) + δ := by positivity
  refine liminf_of_floor
    (f := fun L => -Real.log (limitLoss L (critical x L) ε δ) / tail (critical x L)) ?_ ?_
  · obtain ⟨T,hT⟩ := eventually_atTop.1 (projected_orthant δ hδ)
    filter_upwards [eventually_gt_atTop 0,critical_window x,
      (critical_atTop x).eventually (eventually_ge_atTop (2*T)),
      hu.eventually (lt_mem_nhds hp)] with L hL hw ht hpos
    exact dimension_limit hL hw.1 hw.2 (fun t h => hT t (by linarith)) hpos
  · refine (((hu.log hp.ne').neg).div (critical_tail_limit hx) (by positivity)).congr ?_
    intro L
    rw [div_div,mul_comm (tail _)]
    rfl

theorem exact_leading (hx : 0 < x) (hε : 0 ≤ ε) :
    ENNReal.ofReal (√(π/2) * Real.log (1/(ε+1/(1+x))) / √x) ≤
      liminf (fun L => roundedSampling ε L / ENNReal.ofReal (rate L)) atTop := by
  have hp : 0 < ε + 1/(1+x) := by positivity
  have hm := (tendsto_const_nhds (x := ε+1/(1+x))).add tendsto_inv_atTop_zero
  rw [add_zero] at hm
  have ht := ((hm.log hp.ne').neg).div_const (√(2*x/π))
  have he : √(π/2) * Real.log (1/(ε+1/(1+x))) / √x =
      -Real.log (ε+1/(1+x)) / √(2*x/π) := by
    have hs : √(π/2) * √(2*x/π) = √x := by
      rw [← Real.sqrt_mul (by positivity)]
      congr 1
      field_simp
    rw [one_div,Real.log_inv,div_eq_div_iff (by positivity) (by positivity)]
    rw [mul_right_comm,hs,mul_comm]
  rw [he]
  refine le_of_tendsto (ENNReal.tendsto_ofReal ht) ?_
  filter_upwards [eventually_gt_atTop 0] with a ha
  exact fixed_slack hx hε (inv_pos.mpr ha)

theorem leading_rounded (hε : 0 ≤ ε) :
    leading ε ≤ liminf (fun L => roundedSampling ε L / ENNReal.ofReal (rate L)) atTop :=
  iSup_le fun _ => iSup_le fun hx => exact_leading hx hε

theorem leading_real (hε : 0 ≤ ε) :
    leading ε ≤ liminf (fun L => sampling ε 1 L / ENNReal.ofReal (rate L)) atTop := by
  refine (leading_rounded hε).trans (liminf_le_liminf ?_)
  filter_upwards [eventually_ge_atTop 0] with L hL
  exact ENNReal.div_le_div_right (rounded_le_real ε hL) _

end GaussianTilts.Miss
