module

public import GaussianTilts.PoolBlockLaw

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Paper.Balanced.Wrapper

namespace Plan
variable {p : Plan} {j : ℕ} {T : ℝ}
    {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ}

structure Good (μ : Measure Ω) (X : Ω → ℝ) (T : ℝ) : Prop where
  t : 0 < T
  pos : ∀ x, 0 < X x
  ms : Measurable X
  int : Integrable X μ
  logInt : Integrable (fun x => log (X x)) μ
  lower : log T ≤ ∫ x, log (X x) ∂μ

omit [IsProbabilityMeasure μ] in
theorem Good.lp (g : Good μ X T) (a : ℝ) :
    MemLp (fun x => reward a T (X x)) 2 μ := by
  have hm := reward_m a (measurable_const (a:=T)) g.ms
  have hp := filterConstant_pos a (by norm_num : (0:ℕ) < 2)
  rw [memLp_two_iff_integrable_sq hm.aestronglyMeasurable]
  refine ((g.int.div_const T).div_const (filterConstant a 2)).mono'
    (hm.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact (le_div_iff₀' hp).mpr (reward_power a (by norm_num) g.t (g.pos x))

theorem Good.mean (g : Good μ X T) (a : ℝ) :
    a ≤ ∫ x, reward a T (X x) ∂μ := by
  have hi := (integrable_const (μ:=μ) a).add (g.logInt.sub (integrable_const (log T)))
  have he := integral_mono hi ((g.lp a).integrable (by norm_num))
    (fun x => show a + (log (X x) - log T) ≤ reward a T (X x) by
      rw [← log_div (g.pos x).ne' g.t.ne']
      exact le_max_left _ _)
  rw [integral_add' (integrable_const _) (g.logInt.sub (integrable_const _)),
    integral_sub' g.logInt (integrable_const _)] at he
  simp only [integral_const,probReal_univ,one_smul] at he
  exact (le_add_of_nonneg_right (sub_nonneg.mpr g.lower)).trans he

theorem Valid.shift (hp : p.Valid) : 0 < p.a :=
  hp.init.trans (hp.thresholds 0).2.2

theorem G_lower (hp : p.Valid) (T : ℝ) (x : p.Scores j) {m : ℝ} (hm : p.a ≤ m) :
    1 - |initialReward p.a T x - m|/p.a ≤ p.G T j x := by
  refine le_trans ?_ (cut_le hp T x)
  have hx : 0 ≤ initialReward p.a T x := Finset.expect_nonneg fun _ _ => reward_nn _ _ _
  refine le_min (sub_le_self _ (div_nonneg (abs_nonneg _) hp.shift.le)) ?_
  refine le_trans ?_ (div_le_div_of_nonneg_left hx (hp.b_pos j)
    (hp.thresholds j).2.2.le)
  rw [← div_self hp.shift.ne',← sub_div]
  exact (div_le_div_iff_of_pos_right hp.shift).mpr (by linarith [neg_le_abs (initialReward p.a T x - m)])

def accumulated (p : Plan) (μ : Measure Ω) (X : Ω → ℝ) (T : ℝ) (j : ℕ) :=
  ∫ t, p.G T j (p.sample j X t) ∂p.law j μ

theorem accumulated_int (hp : p.Valid) (T : ℝ) (j : ℕ) (hX : Measurable X) :
    Integrable (fun t => p.G T j (p.sample j X t)) (p.law j μ) :=
  Allocation.integrable_unit (G_m measurable_const (p.sample_m j hX)) fun _ => G_mem hp T _

theorem accumulated_le (hp : p.Valid) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (T : ℝ) (hX : Measurable X) (j : ℕ) : p.accumulated μ X T j ≤ 1 := by
  have he := integral_mono (accumulated_int (μ:=μ) hp T j hX) (integrable_const (1:ℝ))
    (fun _ => (G_mem hp T _).2)
  simpa [accumulated] using he

theorem accumulated_lower (hp : p.Valid) (g : Good μ X T) (j : ℕ) :
    1 - √(Var[fun x => reward p.a T (X x);μ] / (p.size j:ℝ))/p.a ≤
      p.accumulated μ X T j := by
  let Y := fun x => reward p.a T (X x)
  let U := p.average j Y
  let m := ∫ x, Y x ∂μ
  have hu : MemLp U 2 (p.law j μ) := p.average_lp j (g.lp p.a)
  have hm : (∫ t, U t ∂p.law j μ) = m := average_mean hp j ((g.lp p.a).integrable (by norm_num))
  have hv := Allocation.integral_abs_centered_le hu
  rw [hm,show Var[U;p.law j μ] = Var[Y;μ] / (p.size j:ℝ) from
    average_var hp j (g.lp p.a)] at hv
  have hi : Integrable (fun t => |U t - m|) (p.law j μ) :=
    ((hu.integrable (by norm_num)).sub (integrable_const m)).abs
  have h := integral_mono ((integrable_const (1:ℝ)).sub (hi.div_const p.a))
    (accumulated_int hp T j g.ms) (fun t => G_lower hp T (p.sample j X t) (g.mean p.a))
  rw [integral_sub' (integrable_const _) (hi.div_const _)] at h
  simp only [integral_const,probReal_univ,one_smul,integral_div] at h
  exact (sub_le_sub_left (div_le_div_of_nonneg_right hv hp.shift.le) _).trans h

theorem accumulated_limit (hp : p.Valid) (g : Good μ X T) :
    Tendsto (p.accumulated μ X T) atTop (𝓝 1) := by
  have hsize : Tendsto (fun j => (p.size j:ℝ)) atTop atTop := by
    simp only [size,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    exact (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).const_mul_atTop
      (by exact_mod_cast hp.n : 0 < (p.n:ℝ))
  have hv := (tendsto_const_nhds (x:=Var[fun x => reward p.a T (X x);μ])).div_atTop hsize
  have hl := (tendsto_const_nhds (x:=(1:ℝ))).sub (hv.sqrt.div_const p.a)
  rw [Real.sqrt_zero,zero_div,sub_zero] at hl
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds
    (accumulated_lower hp g) (accumulated_le hp μ T g.ms)

end Plan

end GaussianTilts.Paper.Balanced.Wrapper
