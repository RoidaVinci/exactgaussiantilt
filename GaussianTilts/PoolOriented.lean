module

public import GaussianTilts.PoolKeep

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Paper.Balanced.Wrapper

open Finset

namespace Plan
variable {p : Plan} {j : ℕ} {T : ℝ}

/-- A sign vector acts on both halves by independent paired swaps. -/
def flip (σ : p.Slot j → Bool) : p.Slot j ⊕ p.Slot j → p.Slot j ⊕ p.Slot j
  | .inl i => if σ i then .inr i else .inl i
  | .inr i => if σ i then .inl i else .inr i

theorem flip_involution (σ : p.Slot j → Bool) : Function.Involutive (flip σ) := by
  intro i
  cases i with
  | inl i => cases h : σ i <;> simp [flip,h]
  | inr i => cases h : σ i <;> simp [flip,h]

def swaps (p : Plan) (j : ℕ) (σ : p.Slot j → Bool) : Equiv.Perm (p.Slot (j+1)) :=
  ((p.pairing j).symm.trans (Equiv.ofBijective (flip σ)
    (flip_involution σ).bijective)).trans (p.pairing j)

theorem swaps_apply (σ : p.Slot j → Bool) (i : p.Slot (j+1)) :
    p.swaps j σ i = p.pairing j (flip σ ((p.pairing j).symm i)) := rfl

theorem rows_swaps (σ : p.Slot j → Bool) (x : p.Scores (j+1)) :
    p.rows j (x ∘ p.swaps j σ) = turn σ (p.rows j x) := by
  ext i b
  cases b <;> cases h : σ i <;>
    simp [rows,turn,left,right,swaps_apply,flip,h]

def ceiling (p : Plan) (T : ℝ) (j : ℕ) (x : p.Scores (j+1)) :=
  if p.pair (j+1) then T * retainedDensity p.a 1 (rewards p.a T (p.rows j x))
  else mean (p.rows j x)

theorem rows_pos {x : p.Scores (j+1)} (hx : ∀ i, 0 < x i) (i t) :
    0 < p.rows j x i t := by cases t <;> exact hx _

theorem ceiling_nonneg (hT : 0 < T) {x : p.Scores (j+1)} (hx : ∀ i, 0 < x i) :
    0 ≤ p.ceiling T j x := by
  unfold ceiling
  split
  · exact mul_nonneg hT.le (retainedDensity_nonneg _ one_pos _)
  · exact mean_nonneg (rows_pos hx)

theorem ceiling_swaps (T : ℝ) (σ : p.Slot j → Bool) (x : p.Scores (j+1)) :
    p.ceiling T j (x ∘ p.swaps j σ) = p.ceiling T j x := by
  rw [ceiling,ceiling,rows_swaps,rewards_turn,retainedDensity_turn,mean_turn]

theorem oriented_bound (hp : p.Valid) (hT : 0 < T) {x : p.Scores (j+1)}
    (hx : ∀ i, 0 < x i) :
    T*p.gain T (j+1) x ≤ p.W (j+1)*p.ceiling T j x*
      orientation (2*p.order (j+1)) (rewards p.a T (p.rows j x)) := by
  obtain ⟨hd,hb,_⟩ := hp.thresholds j
  have hb' := hp.b_pos j
  have h := positive_envelope _ _ (hp.size_pos j) (hp.order_pos (j+1))
    p.a T _ _ _ _ hT hb' hd hb (rows_pos hx) (prior_lower hp T x)
  have hw := hp.nextPrice j
  rw [gain_succ hp]
  let ρ := orientation (2*p.order (j+1)) (rewards p.a T (p.rows j x))
  have ho : 0 ≤ ρ := orientation_nonneg _ _
  by_cases hq : p.pair (j+1)
  · have he : p.order (j+1) = 1 := by simp [order,hq]
    rw [ceiling,ite_eq_left hq]
    conv_rhs => arg 1; arg 2; arg 2; arg 2; rw [← he]
    refine (mul_le_mul_of_nonneg_left h.1 hT.le).trans ?_
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hw ho) (retainedDensity_nonneg _ (hp.order_pos _) _))
      hT.le).trans_eq (by ring)
  · rw [ceiling,ite_eq_right hq]
    have ht := (le_div_iff₀' hT).mp h.2.2.1
    exact ht.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hw ho)
      (mean_nonneg (rows_pos hx))).trans_eq (by ring))

theorem orientation_avg (n : ℕ) {m : ℕ} (Y : Block m) :
    (𝔼 σ, orientation n (turn σ Y)) ≤ 1 := by
  by_cases h : moment n Y = 0
  · simp [orientation,moment_turn,h]
  · exact (orientation_mean h).le

theorem swaps_bound (hp : p.Valid) (hT : 0 < T) {x : p.Scores (j+1)}
    (hx : ∀ i, 0 < x i) :
    (𝔼 σ, T * p.gain T (j+1) (x ∘ p.swaps j σ)) ≤ p.W (j+1)*p.ceiling T j x := by
  have h := expect_le_expect (s:=univ) fun σ _ =>
    oriented_bound hp hT (x:=x ∘ p.swaps j σ) (fun _ => hx _)
  simp_rw [ceiling_swaps,rows_swaps,rewards_turn,← mul_expect] at h
  rw [← mul_expect]
  exact h.trans (mul_le_of_le_one_right
    (mul_nonneg (hp.pos _).le (ceiling_nonneg hT hx)) (orientation_avg _ _))

theorem proposed_bound (hp : p.Valid) (hT : 0 < T) {x : p.Scores (j+1)}
    (hx : ∀ i, 0 < x i) :
    hp.proposed T (j+1) x ≤ p.W (j+1) * Sym.orbit (p.ceiling T j) x := by
  rw [Valid.proposed,← Sym.orbit_avg _ _ (p.swaps j),mul_expect]
  unfold Sym.orbit
  rw [mul_expect]
  exact expect_le_expect fun τ _ => (mul_expect _ _ _).trans_le
    (swaps_bound hp hT (x:=x ∘ τ) fun _ => hx _)

end Plan

end GaussianTilts.Paper.Balanced.Wrapper
