module

public import GaussianTilts.HardMass

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set Metric
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Paper.Hard

variable {d n k : ℕ} {b : E n → ℝ} {p : ℝ}

theorem ramp (hk : 0 < k) (a p : ℝ) :
    HasDerivAt (fun s => max (s-a) 0 ^ (k+1))
      (((k:ℝ)+1) * max (p-a) 0 ^ k) p := by
  rcases lt_trichotomy p a with h|h|h
  · rw [max_eq_right (sub_nonpos.mpr h.le),zero_pow hk.ne',mul_zero]
    apply (hasDerivAt_const p (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds h] with t ht
    simp [max_eq_right (sub_nonpos.mpr (le_of_lt ht))]
  · subst a
    rw [sub_self,max_self,zero_pow hk.ne',mul_zero,hasDerivAt_iff_tendsto_slope_zero]
    have hc : Continuous (fun t : ℝ => max t 0 ^ k) := by fun_prop
    have ht := tendsto_nhdsWithin_of_tendsto_nhds (s := {0}ᶜ) (hc.tendsto 0)
    simp only [max_self,zero_pow hk.ne'] at ht
    apply ht.congr'
    filter_upwards with t
    simp only [add_sub_cancel_left,sub_self,max_self,pow_succ,mul_zero,sub_zero,smul_eq_mul]
    rcases le_or_gt t 0 with h|h
    · simp [max_eq_right h,zero_pow hk.ne']
    · rw [max_eq_left h.le]
      field_simp
  · rw [max_eq_left (sub_nonneg.mpr h.le)]
    have h₁ := ((hasDerivAt_id' p).sub_const a).fun_pow (k+1)
    simp only [Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel,mul_one] at h₁
    apply h₁.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds h] with t ht
    simp only [max_eq_left (sub_nonneg.mpr (le_of_lt ht))]

def areaWeight (n k : ℕ) (p : ℝ) :=
  (region n p).indicator (fun _ => max p 0 ^ k)

theorem areaWeight_int (n k : ℕ) (p : ℝ) : Integrable (areaWeight n k p) :=
  (integrableOn_const (region_fin _ _)).integrable_indicator (region_m _ _)

theorem UnitWeight.bound (hb : UnitWeight b) (hk : 0 < k) {p q : ℝ} (hpq : p ≤ q) (u : E n) :
    ‖b u * max (p-‖u‖^2) 0 ^ k‖ ≤ areaWeight n k q u := by
  have hpos : 0 ≤ max (p-‖u‖^2) 0 := le_max_right _ _
  rw [Real.norm_of_nonneg (mul_nonneg (hb.2 u).1 (pow_nonneg hpos _)),areaWeight]
  by_cases hu : u ∈ region n q
  · rw [indicator_of_mem hu]
    refine (mul_le_of_le_one_left (pow_nonneg hpos _) (hb.2 u).2).trans ?_
    exact pow_le_pow_left₀ hpos (max_le_max (by linarith [sq_nonneg ‖u‖]) le_rfl) _
  · have ha : p-‖u‖^2 ≤ 0 := sub_nonpos.mpr (hpq.trans (le_of_not_gt hu))
    simp [indicator_of_notMem hu,max_eq_right ha,zero_pow hk.ne']

theorem UnitWeight.rad_int (hb : UnitWeight b) (hk : 0 < k) (p : ℝ) :
    Integrable (fun u => b u * max (p-‖u‖^2) 0 ^ k) := by
  have h := hb.1
  exact (areaWeight_int n k p).mono' (by fun_prop)
    (Eventually.of_forall (hb.bound hk le_rfl))

theorem UnitWeight.rad_deriv (hb : UnitWeight b) (hk : 0 < k) (p : ℝ) :
    HasDerivAt (rad b (k+1)) (((k:ℝ)+1) * rad b k p) p := by
  let F := fun (s : ℝ) (u : E n) => b u * max (s-‖u‖^2) 0 ^ (k+1)
  let G := fun (s : ℝ) (u : E n) => ((k:ℝ)+1) * (b u * max (s-‖u‖^2) 0 ^ k)
  have hd : ∀ u, ∀ s ∈ Iio (p+1), HasDerivAt (fun x => F x u) (G s u) s := by
    intro u s _
    simpa only [F,G,mul_left_comm (b u)] using (ramp hk (‖u‖^2) s).const_mul (b u)
  have hbd : ∀ u, ∀ s ∈ Iio (p+1), ‖G s u‖ ≤ ((k:ℝ)+1) * areaWeight n k (p+1) u := by
    intro u s hs
    unfold G
    rw [norm_mul,Real.norm_of_nonneg (by positivity : (0:ℝ) ≤ k+1)]
    exact mul_le_mul_of_nonneg_left (hb.bound hk (le_of_lt hs) u) (by positivity)
  have hm := hb.1
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := G)
    (μ := volume) (x₀ := p) (s := Iio (p+1))
    (bound := fun u => ((k:ℝ)+1) * areaWeight n k (p+1) u)
    (gt_mem_nhds (by linarith))
    (Eventually.of_forall (fun _ => by unfold F; fun_prop))
    (hb.rad_int (Nat.succ_pos _) p) (by unfold G; fun_prop) (Eventually.of_forall hbd)
    ((areaWeight_int _ _ _).const_mul _) (Eventually.of_forall hd)
  unfold rad
  rw [← integral_const_mul]
  exact h.2

theorem UnitWeight.mass_deriv (hb : UnitWeight b) (hk : 0 < k)
    {z : E d → ℝ} (he : ∀ s, ballMass z s = unitVol (2*(k+1)) * rad b (k+1) s) (p : ℝ) :
    HasDerivAt (ballMass z) (unitVol (2*(k+1)) * (((k:ℝ)+1) * rad b k p)) p := by
  rw [funext he]
  exact (hb.rad_deriv hk p).const_mul _

end GaussianTilts.Paper.Hard
