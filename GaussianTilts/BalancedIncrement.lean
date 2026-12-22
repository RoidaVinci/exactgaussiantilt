module

public import GaussianTilts.Additional
public import GaussianTilts.AllocPointwise

@[expose] public section

/-! Maximum increment at a fixed difference of the two half means. -/

open Real Finset
open scoped BigOperators
noncomputable section
namespace GaussianTilts.Paper.Balanced

variable {b Δ u v A c x : ℝ} {m p : ℕ}

theorem cap_support (hb : 0 < b) (hΔ : 0 < Δ) (hle : Δ ≤ b) (t : ℝ) :
    cap (b+Δ) t ≤ (b+t-Δ)/(2*b) := by
  rcases le_total t (b+Δ) with ht|ht
  · apply (min_le_right _ _).trans
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hle) (sub_nonneg.mpr ht)]
  · apply (min_le_left _ _).trans
    rw [le_div_iff₀ (by positivity)]
    linarith

theorem increment_ordered (hb : 0 < b) (hΔ : 0 < Δ) (hle : Δ ≤ b)
    (hu : 0 ≤ u) (huv : u ≤ v) (hA : (cap b u + cap b v)/2 ≤ A) :
    cap (b+Δ) ((u+v)/2) - A ≤ max (v-u-2*Δ) 0 / (4*b) := by
  have hv := hu.trans huv
  have hn : 0 ≤ max (v-u-2*Δ) 0 / (4*b) :=
    div_nonneg (le_max_right _ _) (by positivity)
  rcases le_total b u with hlu|hlu
  · rw [show cap b u = 1 from Allocation.capped_above hb hlu,
      show cap b v = 1 from Allocation.capped_above hb (hlu.trans huv)] at hA
    have hh : cap (b+Δ) ((u+v)/2) ≤ 1 := min_le_left _ _
    linarith
  rw [show cap b u = u/b from Allocation.capped_below hb hlu] at hA
  rcases le_total v b with hlv|hlv
  · rw [show cap b v = v/b from Allocation.capped_below hb hlv] at hA
    have hh : cap (b+Δ) ((u+v)/2) ≤ (u/b+v/b)/2 := by
      apply (min_le_right _ _).trans
      rw [← add_div, div_right_comm _ b 2]
      exact div_le_div_of_nonneg_left (by positivity) hb (le_add_of_nonneg_right hΔ.le)
    linarith
  rw [show cap b v = 1 from Allocation.capped_above hb hlv] at hA
  calc
    _ ≤ (b+(u+v)/2-Δ)/(2*b) - (u/b+1)/2 :=
      sub_le_sub (cap_support hb hΔ hle _) hA
    _ = (v-u-2*Δ)/(4*b) := by field_simp; ring
    _ ≤ _ := div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)

theorem increment_le (hb : 0 < b) (hΔ : 0 < Δ) (hle : Δ ≤ b)
    {Y : Block m} (hY : ∀ i t, 0 ≤ Y i t) (hA : previous b Y ≤ A) :
    increment b Δ A Y ≤ max (spread Y-2*Δ) 0 / (4*b) := by
  refine max_le ?_ (div_nonneg (le_max_right _ _) (by positivity))
  have hh (t : Bool) : 0 ≤ half Y t := expect_nonneg fun i _ => hY i t
  unfold spread mean
  rcases le_total (half Y false) (half Y true) with h|h
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
    exact increment_ordered hb hΔ hle (hh _) h hA
  · rw [abs_of_nonneg (sub_nonneg.mpr h), add_comm (half Y false)]
    unfold previous at hA
    rw [add_comm] at hA
    exact increment_ordered hb hΔ hle (hh _) h hA

/-- Bernoulli's inequality at the tangent point p c/(p-1). -/
theorem excess_power (hp : 1 < p) (hc : 0 < c) (hx : 0 ≤ x) :
    max (x-c) 0 ≤ ((p:ℝ)-1)^(p-1) / ((p:ℝ)^p*c^(p-1)) * x^p := by
  have hr : (1:ℝ) < p := by exact_mod_cast hp
  have hq := sub_pos.mpr hr
  have hp' : 0 < (p:ℝ) := by linarith
  refine max_le ?_ (by positivity)
  let z := ((p:ℝ)-1)*x / ((p:ℝ)*c)
  have hz : 0 ≤ z := by unfold z; positivity
  calc
    x-c = c/((p:ℝ)-1) * (1 + (p:ℝ)*(z-1)) := by
      unfold z
      field_simp
      ring
    _ ≤ c/((p:ℝ)-1) * z^p :=
      mul_le_mul_of_nonneg_left (one_add_mul_sub_le_pow (by linarith : -1 ≤ z) p) (by positivity)
    _ = _ := by
      have hpow (a : ℝ) : a^p = a^(p-1)*a := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ p)]
      unfold z
      rw [div_pow, mul_pow, mul_pow, hpow ((p:ℝ)-1), hpow c]
      field_simp

end GaussianTilts.Paper.Balanced
