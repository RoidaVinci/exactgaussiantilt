module

public import GaussianTilts.ProxEntropy
public import GaussianTilts.ProxOutput
public import GaussianTilts.ProxSchedule
public import GaussianTilts.ProxGap
public import GaussianTilts.ProxChi

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Paper.Prox

open Pilot
open scoped MeasureTheory

open InformationTheory

theorem kl_work : ConvexStep → Simulation → KLWork := by
  intro hkl hs d hd G W ε hG hW he ρ hρ
  let k := ⌊G^2*W/ε⌋₊ + 1
  have hk : 0 < k := Nat.succ_pos _
  obtain ⟨A,hA⟩ := implement hs hd hG hk hρ
  refine ⟨A,fun V h hv hw => ?_⟩
  obtain ⟨K,hm,hK⟩ := exists_kernel hG h.1
  refine hA V h.1 K hm hK _ _ ?_ ?_
  · unfold k
    rw [Nat.cast_add,Nat.cast_one]
    linarith only [Nat.floor_le (show 0 ≤ G^2*W/ε by positivity)]
  · refine (kl hkl d G hG V h hv K hm hK ρ hρ k hk).trans ?_
    refine (mul_le_mul_of_nonneg_left hw (by positivity)).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_mono
    have ht : G^2*W/ε < k := by
      unfold k
      rw [Nat.cast_add,Nat.cast_one]
      exact Nat.lt_floor_add_one _
    rw [div_lt_iff₀ he] at ht
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity : (0:ℝ) < k)]
    linarith

theorem renyi_work : RenyiDecay → Simulation → RenyiWork := by
  intro hr hs d hd G α q D ε hG ha hq hD he he' ρ hρ
  let r := factor q G α
  let n := ⌈r*D⌉₊
  let j := ⌈r*Real.log (1/ε)⌉₊
  have hq' : 0 < q := by linarith
  have hl : 0 < Real.log (1/ε) := Real.log_pos ((one_lt_div he).mpr (by linarith))
  have hj : 0 < j := Nat.ceil_pos.mpr (by unfold r factor; positivity)
  obtain ⟨A,hA⟩ := implement hs hd hG (show 0 < n+j by omega) hρ
  refine ⟨A,fun V h hp hv => ?_⟩
  obtain ⟨K,hm,hK⟩ := exists_kernel hG h.1
  have hu : α ≤ G^2 := (alpha_le hd h ha hp).trans
    (div_le_self (sq_nonneg _) (by exact_mod_cast hd))
  have h₁ := clock_bound (q := q) (D := D) hG ha hu n (Nat.le_ceil _)
  have h₂ := clock_bound (q := q) (D := Real.log (1/ε)) hG ha hu j (Nat.le_ceil _)
  have hc := hr d (G^2)⁻¹ (by positivity) V ((lip_iff hG.le).mp h.1).continuous h.2
    K hm (by rw [parameter hG];exact hK) α ha hp ρ hρ q D hq hD hv n j h₁
  exact hA V h.1 K hm hK _ _ (length_sum ha hu hq hD he he')
    (hc.trans (ENNReal.ofReal_mono (finish_time hq he h₂)))

end GaussianTilts.Paper.Prox
