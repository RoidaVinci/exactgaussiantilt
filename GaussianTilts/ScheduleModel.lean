module

public import GaussianTilts.PathSegment
public import GaussianTilts.LocalScale
public import GaussianTilts.Minimax

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Schedule

/-! Deterministic grid interface. P s t l b denotes availability of a segment
with a common logarithmic bound l and work bound b. The statement does not
assume availability of a full path. -/

def loss (A : ℝ) := 3*A

def rank (N : ℕ) (B : ℝ) := ⌈(N:ℝ) * max (B-1) 0⌉₊

variable {d N nMin : ℕ} {B B' ξ c A r c_unit ε C : ℝ}

theorem rank_zero (N : ℕ) (hB : B ≤ 1) : rank N B = 0 := by
  simp [rank,max_eq_right (sub_nonpos.mpr hB)]

theorem rank_pos (hN : 1 ≤ N) (hB : 1 < B) : 0 < rank N B :=
  Nat.ceil_pos.mpr (mul_pos (by positivity) (lt_max_of_lt_left (sub_pos.mpr hB)))

theorem rank_lt (hN : 1 ≤ N) (hB : 1 < B) (h : B' ≤ B - 1/(N:ℝ)) :
    rank N B' < rank N B := by
  have hp := rank_pos hN hB
  by_cases hb : B' ≤ 1
  · rwa [rank_zero N hb]
  have hN' : (0:ℝ) < N := by positivity
  have hmul := mul_le_mul_of_nonneg_left h hN'.le
  rw [mul_sub, mul_one_div_cancel hN'.ne'] at hmul
  have hle : (N:ℝ) * (B-1) ≤ rank N B := by
    unfold rank
    rw [max_eq_left (sub_nonneg.mpr hB.le)]
    exact Nat.le_ceil _
  have hu : rank N B' ≤ rank N B - 1 := by
    change ⌈(N:ℝ) * max (B'-1) 0⌉₊ ≤ rank N B - 1
    rw [Nat.ceil_le,Nat.cast_sub (show 1 ≤ rank N B from hp),Nat.cast_one,max_eq_left
      (sub_nonneg.mpr (not_le.mp hb).le)]
    exact le_trans (show (N:ℝ)*(B'-1) ≤ N*(B-1)-1 by linarith)
      (sub_le_sub_right hle 1)
  omega

theorem tolerance_mono (d : ℕ) (hc : 0 ≤ c) (hb : 0 ≤ B') (h : B' ≤ B) :
    tolerance d B c ≤ tolerance d B' c := by
  unfold tolerance
  gcongr

structure Small (d : ℕ) (B ξ c_unit : ℝ) : Prop where
  local_one : ξ ≤ Local.tol d 1
  scaled : (1+B)*ξ ≤ 1
  unit : ξ ≤ tolerance d 1 c_unit
  le_one : ξ ≤ 1

/-- Local inference rules, with all numeric side conditions displayed. -/
structure Rules (P : ℝ → ℝ → ℝ → ℝ → Prop) (d N nMin : ℕ)
    (B ξ r A D c : ℝ) : Prop where
  mono : ∀ {s t l b l' b' : ℝ},
    0 ≤ s → s < t → t ≤ B → 0 ≤ l → 0 ≤ b → l ≤ l' → b ≤ b' →
    P s t l b → P s t l' b'
  add : ∀ {s u t l₁ b₁ l₂ b₂ : ℝ},
    0 ≤ s → s < u → u < t → t ≤ B → 0 ≤ l₁ → 0 ≤ b₁ → 0 ≤ l₂ → 0 ≤ b₂ →
    P s u l₁ b₁ → P u t l₂ b₂ → P s t (l₁+l₂) (b₁+b₂)
  terminal : ∀ {s : ℝ}, 0 ≤ s → s < B → B-s ≤ 1 → P s B A A
  short : ∀ {s h : ℝ} {n : ℕ}, Path.Segment B s h n →
    nMin ≤ n → 24 ≤ n → h = 1/(n:ℝ) → 1/(N:ℝ) ≤ s+h → 0 < s+h → s+h < B →
    ξ ≤ Local.tol d (1/√(n:ℝ)) → ξ ≤ 1/(n:ℝ)^2 → ξ ≤ tolerance d (B-s-h) c →
    P s (s+h) (A/(n:ℝ)^2)
      (A*(n:ℝ)^10*scale (B-s) +
        A*Real.exp (-(√(n:ℝ))/(256*r)) * (1+D*scale B))

/-- The same grid parameters work for every dimension, budget, inductive
work coefficient D, and family of segments admitting the local rules. -/
structure Good (A r c_unit : ℝ) (nMin : ℕ) (ε : ℝ) (N : ℕ) (c C : ℝ) : Prop where
  N_one : 1 ≤ N
  N_large : nMin ≤ N
  c_pos : 0 < c
  cost_pos : 0 < C
  c_unit_le : c ≤ c_unit/64
  loss_one : 1 ≤ loss A
  small : ∀ {d : ℕ} {B ξ : ℝ}, 0 ≤ B → 0 ≤ ξ → ξ ≤ tolerance d B c → Small d B ξ c_unit
  build : ∀ {d : ℕ} {B ξ D : ℝ} {P : ℝ → ℝ → ℝ → ℝ → Prop},
    1 < B → 0 ≤ D → 0 ≤ ξ → ξ ≤ tolerance d B c →
    Rules P d N nMin B ξ r A D c →
    P 0 B (loss A) ((C + ε*D) * scale B)

end GaussianTilts.Schedule
