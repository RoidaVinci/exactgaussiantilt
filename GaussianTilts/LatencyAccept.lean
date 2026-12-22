module

public import GaussianTilts.LatencyFlags
public import GaussianTilts.LatencyForward

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Latency

open Local (Signs fair biased)
open Program (decode decode_law decode_measurable)

theorem toss_mass {p : ℝ} (hp : p ∈ Icc (0:ℝ) 1) :
    (∫⁻ u : unitInterval, flag ((u:ℝ) ≤ p)) = ENNReal.ofReal p := by
  rw [flag_integral (measurableSet_le measurable_subtypeVal measurable_const)]
  exact unitInterval.volume_Iic ⟨p,hp⟩

def pay (l : Lot) (h : ℝ) (s : Signs l.m) (a : Replies l) :=
  exp h / (l.offer * ratio l s a)

def take (l : Lot) (h : ℝ) (s : Signs l.m) (a : Replies l) (u : unitInterval) :=
  accepts l s a ∧ (u:ℝ) ≤ pay l h s a

theorem pay_range (l : Lot) {h : ℝ} (hh : h ≤ l.k) (s : Signs l.m) (a : Replies l)
    (ha : accepts l s a) : pay l h s a ∈ Icc (0:ℝ) 1 := by
  have w := mul_pos l.offer_pos (show 0 < ratio l s a from Local.density_pos _ _)
  refine ⟨(div_pos (exp_pos _) w).le,(div_le_one w).mpr ?_⟩
  rw [mul_comm]
  exact (l.enough hh).trans (mul_le_mul_of_nonneg_right ha l.offer_pos.le)

theorem exact_pay (l : Lot) {h : ℝ} (hh : h ≤ l.k) (s : Signs l.m) (a : Replies l) :
    ENNReal.ofReal l.offer * (ENNReal.ofReal (ratio l s a) *
      ∫⁻ u, flag (take l h s a u)) =
    ENNReal.ofReal (exp h) * flag (accepts l s a) := by
  by_cases ha : accepts l s a
  · simp only [take,ha,true_and,flag_yes trivial, mul_one]
    rw [toss_mass (pay_range l hh s a ha)]
    have hr : 0 < ratio l s a := Local.density_pos _ _
    rw [← mul_assoc, ← ENNReal.ofReal_mul l.offer_pos.le,
      ← ENNReal.ofReal_mul (mul_pos l.offer_pos hr).le, pay, mul_div_cancel₀ _
        (mul_pos l.offer_pos hr).ne']
  · simp [take,ha,flag]

def tilted (l : Lot) (a : Replies l) (u : ℝ) : Signs l.m :=
  decode (biased (parameter l (prefer l a))) u

set_option maxHeartbeats 600000 in
theorem tilted_m (l : Lot) : Measurable (Function.uncurry (tilted l)) := by
  have hm : Measurable (fun p : Signs l.m × ℝ => decode (biased (parameter l p.1)) p.2) :=
    measurable_from_prod_countable_right fun w => decode_measurable (biased (parameter l w))
  have hd : Measurable (fun p : Replies l × ℝ => (prefer l p.1,p.2)) :=
    ((prefer_m l).comp measurable_fst).prodMk measurable_snd
  unfold Function.uncurry tilted
  simpa only [Function.comp_def] using hm.comp hd

theorem tilted_law (l : Lot) (a : Replies l) (f : Signs l.m → ℝ≥0∞) :
    (∫⁻ u, f (tilted l a u) ∂seedLaw) =
      ∫⁻ s, ENNReal.ofReal (ratio l s a) * f s ∂fair l.m := by
  unfold tilted ratio
  rw [← lintegral_map (measurable_of_countable _) (decode_measurable _),
    (decode_law _).map_eq, Local.biased_density]

/-- Fixed replies. A matching label and the acceptance correction cancel
both the biased sign density and the label probability pointwise. -/
theorem exact_tilt (l : Lot) (a : Replies l) (h : Signs l.m → ℝ) (D : Signs l.m → Prop)
    (hd : ∀ s, D s → h s ≤ l.k) :
    ENNReal.ofReal l.offer *
      (∫⁻ u, ∫⁻ b, flag (D (tilted l a u) ∧
        take l (h (tilted l a u)) (tilted l a u) a b) ∂volume ∂seedLaw) =
    ∫⁻ s, flag (D s) * ENNReal.ofReal (exp (h s)) * flag (accepts l s a) ∂fair l.m := by
  rw [tilted_law l a (fun s => ∫⁻ b, flag (D s ∧ take l (h s) s a b)),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun s => ?_
  by_cases hs : D s
  · simp only [hs,true_and,flag_yes trivial,one_mul]
    exact exact_pay l (hd s hs) s a
  · simp [hs,flag]

end GaussianTilts.Latency
