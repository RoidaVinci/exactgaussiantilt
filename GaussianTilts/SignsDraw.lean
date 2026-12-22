module

public import GaussianTilts.SignsCoin

@[expose] public section

open Set
noncomputable section
namespace GaussianTilts.Paper.Signs

open scoped BigOperators

variable {m w k : ℕ} {B : ℤ}

def trial (w k : ℕ) (B x : ℤ) (d : Vector ℤ m) (v : Vector Bool m → ℝ) :=
  𝔼 u, v (draw w B d (rows (2*k) d) x u)

theorem draw_cons (w k : ℕ) (B x : ℤ) (d : Vector ℤ (m+1))
    (a : Fin (2^w)) (u : Vector (Fin (2^w)) m) :
    draw w B d (rows (2*k) d) x (Fin.cons a u) =
      let b := decide (a.val < threshold w k B x d)
      Fin.cons b (draw w B (Fin.tail d) (rows (2*k) (Fin.tail d))
        (addSign b x (d 0)) u) := by
  rw [draw,Fin.cons_zero,Fin.tail_cons,tail_rows,row_one]
  rfl

theorem trial_cons (hb : 0 < B) (w k : ℕ) (x : ℤ) (d : Vector ℤ (m+1))
    (v : Vector Bool (m+1) → ℝ) :
    trial w k B x d v =
    mix (trial w k B (x-d 0) (Fin.tail d) (fun σ => v (Fin.cons true σ)))
      (trial w k B (x+d 0) (Fin.tail d) (fun σ => v (Fin.cons false σ)))
      ((threshold w k B x d:ℝ)/2^w) := by
  rw [trial,split,← average_cut (threshold_bound hb w k x d).1]
  refine Finset.expect_congr rfl fun a _ => ?_
  by_cases h : a.val < threshold w k B x d
  · simp only [draw_cons,h,decide_true,ite_true,addSign,trial]
  · simp only [draw_cons,h,decide_false,ite_false,addSign,Bool.false_eq_true,trial]

/-- Total probability error is at most one word quantum per visited pair. -/
theorem trial_mean (hb : 0 < B) (w k : ℕ) (x : ℤ) (d : Vector ℤ m)
    {v : Vector Bool m → ℝ} (hv : ∀ σ, v σ ∈ Icc (0:ℝ) 1) :
    |trial w k B x d v - mean k B x d v| ≤ m / (2:ℝ)^w := by
  induction m generalizing x with
  | zero =>
    rw [mean_empty hb]
    simp [trial,draw]
  | succ m ih =>
    obtain ⟨ht,he⟩ := threshold_bound hb w k x d
    have hl (u : Vector Bool m) := hv (Fin.cons true u)
    have hr (u : Vector Bool m) := hv (Fin.cons false u)
    rw [trial_cons hb,mean_cons hb,Nat.cast_succ,add_div]
    refine mix_change (mean_range hb k _ _ hl) (mean_range hb k _ _ hr) (by positivity)
      ?_ (ih _ _ hl) (ih _ _ hr) he
    rw [div_le_one (by positivity)]
    exact_mod_cast ht.le

end GaussianTilts.Paper.Signs
