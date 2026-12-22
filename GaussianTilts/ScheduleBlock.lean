module

public import GaussianTilts.SchedulePrecision
public import GaussianTilts.ScheduleSeries

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Schedule

/-! Concatenation of a nonempty chain, and realization of one block of
the deterministic path by short segments. -/

variable {P : ℝ → ℝ → ℝ → ℝ → Prop} {d N nMin n k i : ℕ}
  {B ξ r A D c cu : ℝ}

theorem Rules.chain (R : Rules P d N nMin B ξ r A D c) (hn : 0 < n)
    (u l b : ℕ → ℝ) (hu : 0 ≤ u 0) (hub : u n ≤ B) (hinc : StrictMono u)
    (hl : ∀ i, 0 ≤ l i) (hb : ∀ i, 0 ≤ b i)
    (h : ∀ i, i < n → P (u i) (u (i+1)) (l i) (b i)) :
    P (u 0) (u n) (∑ i ∈ Finset.range n, l i) (∑ i ∈ Finset.range n, b i) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases n.eq_zero_or_pos with he|hp
    · subst n
      simpa using h 0 (by decide)
    rw [Finset.sum_range_succ,Finset.sum_range_succ]
    have hlast := hinc (Nat.lt_succ_self n)
    exact R.add hu (hinc hp) hlast hub
      (Finset.sum_nonneg (fun i _ => hl i)) (Finset.sum_nonneg (fun i _ => hb i))
      (hl n) (hb n) (ih hp (hlast.le.trans hub) (fun i hi => h i (Nat.lt_succ_of_lt hi)))
      (h n (Nat.lt_succ_self n))

def point (k n i : ℕ) : ℝ := k + i * (1/(n:ℝ))

theorem point_zero (k n : ℕ) : point k n 0 = k := by simp [point]

theorem point_end (k : ℕ) (hn : 0 < n) : point k n n = (k:ℝ) + 1 := by
  rw [point, mul_one_div_cancel (show (n:ℝ) ≠ 0 by positivity)]

theorem point_next (k n i : ℕ) : point k n (i+1) = point k n i + 1/(n:ℝ) := by
  unfold point
  push_cast
  ring

theorem point_strict (k : ℕ) (hn : 0 < n) : StrictMono (point k n) := by
  apply strictMono_nat_of_lt_succ
  intro i
  rw [point_next]
  exact lt_add_of_pos_right _ (by positivity)

theorem point_lower (k n i : ℕ) : (k:ℝ) ≤ point k n i :=
  le_add_of_nonneg_right (by positivity)

theorem point_rank (hN : 1 ≤ N) (k i : ℕ) :
    1/(N:ℝ) ≤ point k (steps N k) i + 1/(steps N k:ℝ) := by
  rcases k.eq_zero_or_pos with h|h
  · subst k
    simp only [steps,Nat.zero_add,one_pow,mul_one]
    exact le_add_of_nonneg_left (by unfold point; positivity)
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hk : (1:ℝ) ≤ k := by exact_mod_cast h
  exact ((div_le_one (by positivity)).mpr hN').trans
    (hk.trans ((point_lower _ _ _).trans (le_add_of_nonneg_right (by positivity))))

def slotCost (A r D B : ℝ) (k n : ℕ) :=
  A*(n:ℝ)^10*(Real.exp (-(k:ℝ)/8)*scale B) + A*damp r n*(1+D*scale B)

theorem slotCost_nonneg (hA : 0 ≤ A) (hD : 0 ≤ D) (B r : ℝ) (k n : ℕ) :
    0 ≤ slotCost A r D B k n := by
  unfold slotCost damp scale
  positivity

theorem slotCost_sum (A r D B : ℝ) (N k : ℕ) :
    (steps N k:ℝ)*slotCost A r D B k (steps N k) = blockCost A r D B N k := by
  unfold slotCost blockCost ordinary recursive
  ring

theorem Rules.slot (R : Rules P d N nMin B ξ r A D (precision N cu))
    (hA : 0 ≤ A) (hD : 0 ≤ D) (hB : 1 < B) (hu : 0 < cu)
    (hN : nMin ≤ N) (hm : 24 ≤ nMin) (ht : ξ ≤ tolerance d B (precision N cu))
    (hk : (k:ℝ)+1 < B) (hi : i < steps N k) :
    P (point k (steps N k) i) (point k (steps N k) (i+1))
      (A/(steps N k:ℝ)^2) (slotCost A r D B k (steps N k)) := by
  let n := steps N k
  let s := point k n i
  let h := 1/(n:ℝ)
  have hN' : 1 ≤ N := by omega
  have hn : nMin ≤ n := hN.trans (steps_ge N k)
  have hn' : 0 < n := by omega
  have hnr : (1:ℝ) ≤ n := by exact_mod_cast hn'
  have hp : 0 < h := by unfold h; positivity
  have hks : (k:ℝ) ≤ s := point_lower _ _ _
  have hs : 0 ≤ s := (Nat.cast_nonneg _).trans hks
  have hstop : s+h < B := by
    have h₁ : point k n (i+1) ≤ point k n n := (point_strict k hn').monotone hi
    rw [point_next,point_end _ hn'] at h₁
    exact h₁.trans_lt hk
  have hsg : Path.Segment B s h n := ⟨hB.le,hs,hp,hstop.le,hnr,le_rfl⟩
  have hB' : 0 ≤ B := by linarith
  have hstep : (n:ℝ) ≤ N*(1+B)^2 := by
    dsimp [n]
    rw [steps_cast]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by linarith : (k:ℝ)+1 ≤ 1+B) 2) (by positivity)
  obtain ⟨hlocal,hnum⟩ := precision_step hN' hB' ht hn' hstep
  have hrec := ht.trans (tolerance_mono d (precision_pos hN' hu).le
    (show 0 ≤ B-s-h by linarith) (by linarith))
  have hall := R.short hsg hn (hm.trans hn) rfl (point_rank hN' k i) (by linarith)
    hstop hlocal hnum hrec
  rw [point_next]
  refine R.mono hs (lt_add_of_pos_right _ hp) hstop.le (by positivity)
    (by unfold scale; positivity) le_rfl ?_ hall
  have hc := Normalizer.scale_decay (Nat.cast_nonneg k) (show B-s ≤ B-k by linarith)
  exact add_le_add (mul_le_mul_of_nonneg_left hc (by positivity)) le_rfl

theorem Rules.block (R : Rules P d N nMin B ξ r A D (precision N cu))
    (hA : 0 ≤ A) (hD : 0 ≤ D) (hB : 1 < B) (hu : 0 < cu)
    (hN : nMin ≤ N) (hm : 24 ≤ nMin) (ht : ξ ≤ tolerance d B (precision N cu))
    (hk : (k:ℝ)+1 < B) :
    P (k:ℝ) ((k:ℝ)+1) (blockLoss A N k) (blockCost A r D B N k) := by
  have hn : 0 < steps N k := lt_of_lt_of_le (by omega) (steps_ge N k)
  have hpath := R.chain hn (point k (steps N k)) (fun _ => A/(steps N k:ℝ)^2)
    (fun _ => slotCost A r D B k (steps N k)) (by rw [point_zero]; positivity)
    (by rw [point_end _ hn]; exact hk.le) (point_strict _ hn)
    (fun _ => by positivity) (fun _ => slotCost_nonneg hA hD _ _ _ _)
    (fun _ hi => R.slot hA hD hB hu hN hm ht hk hi)
  have hs : (steps N k:ℝ) * (A/(steps N k:ℝ)^2) = blockLoss A N k := by
    unfold blockLoss
    field_simp
  simpa only [point_zero,point_end _ hn,Finset.sum_const,Finset.card_range,
    nsmul_eq_mul,hs,slotCost_sum] using hpath

end GaussianTilts.Schedule
