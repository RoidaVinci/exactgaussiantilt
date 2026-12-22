module

public import GaussianTilts.Additional
public import GaussianTilts.Normal
public import Mathlib.MeasureTheory.Function.Floor

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Set Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Miss

open Paper

theorem nearest_exists (b : ℕ) : ∃ R, Nearest b R := by
  let a := (2:ℝ)^b
  have ha : 0 < a := by unfold a; positivity
  let R : ℝ → ℝ := fun z => (⌊z*a + 1/2⌋ : ℤ) / a
  refine ⟨R, ?_, fun z => ⟨_, rfl⟩, ?_⟩
  · have h : Measurable (fun z : ℝ => ⌊z*a + 1/2⌋) :=
      Int.measurable_floor.comp (show Measurable (fun z : ℝ => z*a + 1/2) by fun_prop)
    exact (measurable_of_countable (fun k : ℤ => (k:ℝ) / a)).comp h
  · intro z
    change |(⌊z*a + 1/2⌋ : ℤ) / a - z| ≤ 1 / (2*a)
    rw [div_sub' ha.ne', abs_div, abs_of_pos ha, ← div_div, div_le_div_iff_of_pos_right ha]
    have h := Int.floor_le (z*a+1/2)
    have k := Int.lt_floor_add_one (z*a+1/2)
    exact abs_le.mpr ⟨by linarith, by linarith⟩

variable {d b : ℕ} {R : Fin d → ℝ → ℝ}

theorem round_measurable (hR : ∀ i, Nearest b (R i)) :
    Measurable (roundCoordinates R) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).measurable.comp
    (Measurable.of_eval (fun i => (hR i).1.comp (by fun_prop)))

theorem round_error (hR : ∀ i, Nearest b (R i)) (i : Fin d) (z : ℝ) :
    |R i z - z| ≤ 1/2 := by
  refine ((hR i).2.2 z).trans ?_
  exact one_div_le_one_div_of_le (by norm_num)
    (le_mul_of_one_le_right (by norm_num) (one_le_pow₀ (by norm_num)))

theorem round_sign (hR : ∀ i, Nearest b (R i)) (i : Fin d) (z : ℝ) :
    (1/2 < z → 0 < R i z) ∧ (0 < R i z → 0 < z) := by
  constructor
  · intro hz
    have := (abs_le.mp (round_error hR i z)).1
    linarith
  · intro hz
    obtain ⟨k,hk⟩ := (hR i).2.1 z
    have ha : 0 < (2:ℝ)^b := by positivity
    have hp : 0 < (k:ℝ) := (lt_div_iff₀ ha).mp (hk ▸ hz) |>.trans_eq' (zero_mul _)
    have hk' : 1 ≤ (k:ℝ) := by
      have hp' : 0 < k := by exact_mod_cast hp
      exact_mod_cast (show 1 ≤ k by omega)
    have hlo : 1/(2 * (2:ℝ)^b) < R i z := by
      rw [hk, div_lt_div_iff₀ (by positivity) ha]
      nlinarith [mul_le_mul_of_nonneg_right hk' ha.le]
    linarith [(abs_le.mp ((hR i).2.2 z)).2]

theorem seed_positive : seedLaw.real (Ioi 0) = 1/2 := by
  have h := shifted_tail 0 0
  rw [sub_zero] at h
  change tail 0 = _
  change tail 0 = Phi 0 at h
  linarith [tail_eq 0]

end GaussianTilts.Miss
