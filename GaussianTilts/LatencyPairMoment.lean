module

public import GaussianTilts.LatencyHeight

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Latency.Bounded

open Paper (E Search Lip)
open Paper.Search (H base budget seed)
variable {d K : ℕ} {f : E d → ℝ} {a c L B : ℝ} {S : Search d}

theorem H_m (hL : 0 ≤ L) (hf : Lip L f) : Measurable (H f) := by
  have h : H f = fun z => 2*max 1 L * normalized L f (WithLp.toLp 2 z) :=
    funext fun z => (height_eq L f (WithLp.toLp 2 z)).symm
  rw [h]
  exact measurable_const.mul ((normalize_lip hL hf).continuous.measurable.comp
    (pair_transfer _).measurable)

theorem high_m (hL : 0 ≤ L) (hf : Lip L f) (B : ℝ) :
    MeasurableSet (Search.high L B f) := measurableSet_lt measurable_const (H_m hL hf)

theorem H_exp (hL : 0 ≤ L) (hf : Lip L f) (t : ℝ) :
    (∫⁻ z, xp (t * H f z) ∂base d) ≤ xp (2 * (max 1 L)^2 * t^2) := by
  have h := Local.gaussian_subgaussian_hilbert (normalize_lip hL hf)
  simp only [Latency.center hL hf, sub_zero] at h
  let u := t * (2*max 1 L)
  have hm : Measurable (fun z => xp (u * normalized L f z)) :=
    ((measurable_const.mul (normalize_lip hL hf).continuous.measurable).exp).ennreal_ofReal
  have he (z : E d × E d) : t * H f z = u * normalized L f (WithLp.toLp 2 z) := by
    unfold u
    rw [mul_assoc,height_eq]
  simp_rw [he]
  rw [(pair_transfer d).lintegral_comp hm]
  unfold xp
  rw [← ofReal_integral_eq_lintegral_ofReal (h.integrable_exp_mul u)
    (Eventually.of_forall fun x => (exp_pos _).le)]
  refine ENNReal.ofReal_le_ofReal ((h.mgf_le u).trans_eq ?_)
  rw [NNReal.coe_one]
  unfold u
  congr 1
  ring

theorem bounded_cost (hL : 0 ≤ L) (hf : Lip L f) :
    (∫⁻ z, xp (4 * H f z + 2) ∂base d) + 4 ≤ xp (40 * (max 1 L)^2) := by
  have h := H_exp hL hf 4
  have hb : (4:ℝ≥0∞) ≤ xp 2 := by
    have w : (4:ℝ≥0∞) = 2 * 2 := by norm_num
    rw [w]
    exact (mul_le_mul' xp_two xp_two).trans_eq (by rw [xp_mul,one_add_one_eq_two])
  simp_rw [← xp_mul]
  rw [lintegral_mul_const' _ _ (xp_ne_top _)]
  have e : 2*(max 1 L)^2*4^2+2 ≤ 40*(max 1 L)^2-1 := by
    linarith [square_ge L]
  have h' : 2 ≤ 40*(max 1 L)^2-1 := by linarith [square_ge L]
  refine (add_le_add ((mul_le_mul' h le_rfl).trans (show _ ≤ xp (40*(max 1 L)^2 - 1) from ?_))
    (hb.trans (xp_mono h'))).trans ?_
  · rw [xp_mul]
    exact xp_mono e
  rw [← two_mul]
  exact (mul_le_mul' xp_two le_rfl).trans_eq (by rw [xp_mul]; congr 1; ring)

theorem cost_at (hk : 0 < K) (ha : 0 < a) (hB : threshold a ≤ B)
    (D : S.Law f L B a c K) {z : Site d} (hz : z ∈ Search.high L B f) :
    xp (H f z) * ((∫⁻ t, xp (stamina K a L * budget K f z (D.Y z t).1) ∂seed)+1) ≤
      xp (4*H f z+2) + (∫⁻ t, xp ((D.Y z t).1:ℝ) ∂seed) := by
  have h : Measurable (fun t => xp (stamina K a L * budget K f z (D.Y z t).1)) := by
    have m : Measurable (D.Y z) := D.hmY.comp (measurable_const.prodMk measurable_id)
    simpa only [Function.comp_def] using
      (measurable_of_countable (fun j : ℕ => xp (stamina K a L * budget K f z j))).comp m.fst
  have e (v : ℝ≥0∞) : (∫⁻ _t : ℝ, v ∂seed) = v := by simp
  rw [← e 1,← e (xp (4*H f z+2)),← lintegral_add_left h,
    ← lintegral_const_mul' _ _ (xp_ne_top _),← lintegral_add_left measurable_const]
  refine lintegral_mono fun t => ?_
  exact geometric_bridge (zero_le_one.trans (H_large ha hB hz)) (Nat.cast_nonneg _)
    (burst_mean hk ha hB hz _)

theorem weighted_moment (hk : 0 < K) (ha : 0 < a) (hB : threshold a ≤ B)
    (hL : 0 ≤ L) (hf : Lip L f) (D : S.Law f L B a c K)
    (W : Site d × ℝ → ℕ) (hW : ∀ z ∈ Search.high L B f,
      (∫⁻ u, xp (stamina K a L * W (z,u)) ∂seed) ≤
        (∫⁻ u, xp (stamina K a L * budget K f z (D.Y z u).1) ∂seed)+1) :
    (∫⁻ z in Search.high L B f, xp (H f z) *
      (∫⁻ u, xp (stamina K a L * W (z,u)) ∂seed) ∂base d) ≤ xp (40*(max 1 L)^2) := by
  have hd := high_m hL hf B
  have he := D.levels
  rw [lintegral_indicator hd] at he
  have hm : Measurable (fun z => xp (4*H f z+2)) :=
    (((measurable_const.mul (H_m hL hf)).add measurable_const).exp).ennreal_ofReal
  refine le_trans (b:=∫⁻ z in Search.high L B f, xp (4*H f z+2) +
      (∫⁻ u, xp ((D.Y z u).1:ℝ) ∂seed) ∂base d) ?_ ?_
  · refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem hd] with z hz
    exact (mul_le_mul' le_rfl (hW z hz)).trans (cost_at hk ha hB D hz)
  rw [lintegral_add_left hm]
  exact (add_le_add (setLIntegral_le_lintegral _ _) he).trans (bounded_cost hL hf)

end GaussianTilts.Latency.Bounded
