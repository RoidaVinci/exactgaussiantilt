module

public import GaussianTilts.GridFractional

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section

namespace GaussianTilts.Grid

/-! An explicit dyadic reply encoding. The integer part is unrestricted.
The input coordinate and the returned value both use n fractional bits. -/

open Allocation Pilot
variable {d : ℕ} {Y : Type*} [MeasurableSpace Y]
  {f : Space d → ℝ} {a η ε B L c D r : ℝ}
  {P : Sampler d} {ρ : Space d → Y} {reply : (Fin d → ℤ) → ℝ}

def truncated (f : Space d → ℝ) (n : ℕ) (k : Fin d → ℤ) :=
  ⌊f (gridPoint (mesh n) k) / mesh n⌋

def read (n : ℕ) (reply : (Fin d → ℤ) → ℤ) (k : Fin d → ℤ) :=
  mesh n * (reply k : ℝ)

theorem truncated_error (f : Space d → ℝ) (n : ℕ) (k : Fin d → ℤ) :
    |read n (truncated f n) k - f (gridPoint (mesh n) k)| ≤ mesh n := by
  simpa only [add_zero,read,truncated] using
    grid_coordinate (mesh_pos n) (u := 0) (by simp) (f (gridPoint (mesh n) k))

theorem dyadic (h : RobustTheorem) (hr : 1 ≤ r) :
    ∃ K D : ℝ, 0 < K ∧ 0 < D ∧ ∀ {d : ℕ} {L ε : ℝ}, 0 < d → 0 ≤ L → 0 < ε → ε ≤ 1 →
      ∃ n : ℕ, (n:ℝ) ≤ K * size d L ε ∧
        ∀ {Y : Type*} [MeasurableSpace Y] {ρ : Space d → Y}, Measurable ρ →
          ∃ p : Program (Fin d → ℤ) ℝ Y, ∀ f : Space d → ℝ, IsInput L f →
            Correct p (read n (truncated f n)) ((target f).map ρ) ε r
              (D * scale (publicBudget L)) := by
  obtain ⟨K,D,hK,hD,hb⟩ := fractional_bits h hr
  refine ⟨K,D,hK,hD,?_⟩
  intro d L ε hd hL hε hε'
  obtain ⟨n,hn,hp⟩ := hb hd hL hε hε'
  refine ⟨n,hn,?_⟩
  intro Y _ ρ hρ
  obtain ⟨p,hp'⟩ := hp hρ
  exact ⟨p,fun f hf => hp' f hf _ (truncated_error f n)⟩

theorem publicBudget_scale (hL : 0 ≤ L) :
    scale (publicBudget L) ≤ (2 * Real.exp (1/8)) * scale (L^2) := by
  have hb : publicBudget L < L^2+1 := Nat.ceil_lt_add_one (sq_nonneg _)
  have hs : √(publicBudget L) ≤ 1+L := Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩
  rw [scale_sq hL,scale]
  calc
    _ ≤ (2 * (1+L)) * Real.exp (1/8 + L^2/8) := by
      apply mul_le_mul (by linarith) (Real.exp_le_exp.mpr (by linarith))
        (Real.exp_pos _).le (by positivity)
    _ = _ := by rw [Real.exp_add]; ring

theorem dyadic_rate (h : RobustTheorem) (hr : 1 ≤ r) :
    ∃ K D : ℝ, 0 < K ∧ 0 < D ∧ ∀ {d : ℕ} {L ε : ℝ}, 0 < d → 1 ≤ L → 0 < ε → ε ≤ 1 →
      ∃ n : ℕ, (n:ℝ) ≤ K * size d L ε ∧
        ∀ {Y : Type*} [MeasurableSpace Y] {ρ : Space d → Y}, Measurable ρ →
          Rounded d (mesh n) (mesh n) L ε r (D * rate L) ρ := by
  obtain ⟨K,D,hK,hD,hb⟩ := fractional_bits h hr
  refine ⟨K,D * (2 * Real.exp (1/8)) * 2,hK,by positivity,?_⟩
  intro d L ε hd hL hε hε'
  obtain ⟨n,hn,hp⟩ := hb hd (zero_le_one.trans hL) hε hε'
  refine ⟨n,hn,?_⟩
  intro Y _ ρ hρ
  obtain ⟨p,hp'⟩ := hp hρ
  refine ⟨p,fun f hf reply he => ?_⟩
  obtain ⟨g,w,hg,hw,ht,hv,hc⟩ := hp' f hf reply he
  refine ⟨g,w,hg,hw,ht,hv,hc.trans (ENNReal.ofReal_mono ?_)⟩
  rw [mul_assoc _ 2, mul_assoc]
  exact mul_le_mul_of_nonneg_left ((publicBudget_scale (zero_le_one.trans hL)).trans
    (mul_le_mul_of_nonneg_left (scale_sq_le hL) (by positivity))) hD.le

end GaussianTilts.Grid
