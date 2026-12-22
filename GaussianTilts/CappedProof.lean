module

public import GaussianTilts.Additional

@[expose] public section

open MeasureTheory
open scoped ENNReal
noncomputable section
namespace GaussianTilts.Paper
namespace Algorithm

variable {Q Y : Type} [MeasurableSpace Q] [MeasurableSpace Y]
  {A : Algorithm Q Y} {f : Q → ℝ} {n m : ℕ}

/-- Preserve a report at time n. Only an attempted (n+1)-st query
triggers the fallback. -/
def cut (A : Algorithm Q Y) (n : ℕ) (fallback : Y) : Algorithm Q Y where
  Ω := A.Ω
  μ := A.μ
  action k x := if k < n then A.action k x else
    .inr (Sum.elim (fun _ => fallback) id (A.action k x))
  valid k := by
    by_cases h : k < n
    · simpa only [h, ite_true] using A.valid k
    · simp only [h, ite_false]
      exact measurable_inr.comp ((measurable_const.sumElim measurable_id).comp (A.valid k))

theorem cut_capped (A : Algorithm Q Y) (n : ℕ) (fallback : Y) :
    (A.cut n fallback).Capped n := by
  intro t h
  simp [cut]

theorem Capped.ends_le (hc : A.Capped n) {t : A.Ω} {y : Y}
    (h : A.EndsAt f t y m) : m ≤ n := by
  by_contra! hlt
  obtain ⟨q,hq,_⟩ := h
  obtain ⟨z,hz⟩ := hc t _
  have hh := hq ⟨n,hlt⟩
  exact Sum.inl_ne_inr (hh.symm.trans hz)

theorem EndsAt.cut {t : A.Ω} {y : Y} (h : A.EndsAt f t y m)
    (n : ℕ) (fallback : Y) :
    (A.cut n fallback).EndsAt f t (if m ≤ n then y else fallback) (min m n) := by
  obtain ⟨q,hq,hy⟩ := h
  by_cases hm : m ≤ n
  · rw [ite_eq_left hm, min_eq_left hm]
    refine ⟨q, fun i => ?_, ?_⟩
    · simpa only [Algorithm.cut, lt_of_lt_of_le i.isLt hm, ite_true] using hq i
    · simp only [Algorithm.cut, hy]
      split <;> rfl
  · have hn := lt_of_not_ge hm
    rw [ite_eq_right hm, min_eq_right hn.le]
    refine ⟨fun i => q ⟨i.val,i.isLt.trans hn⟩, fun i => ?_, ?_⟩
    · simpa only [Algorithm.cut, i.isLt, ite_true] using hq ⟨i.val,i.isLt.trans hn⟩
    · simp only [Algorithm.cut, lt_self_iff_false, ite_false]
      change Sum.inr (α := Q) (Sum.elim _ _
        (A.action (⟨n,hn⟩ : Fin m).val
          (t,fun j => f (q ⟨j.val,j.isLt.trans hn⟩)))) = _
      rw [hq ⟨n,hn⟩]
      rfl

theorem cut_law (A : Algorithm Q Y) (n : ℕ) (fallback : Y)
    (y : A.Ω → Y) (N : A.Ω → ℕ) (hy : Measurable y) (hN : Measurable N)
    (s : Set Y) (hs : MeasurableSet s) :
    |(A.μ.map (fun t => if N t ≤ n then y t else fallback)).real s -
      (A.μ.map y).real s| ≤ A.μ.real {t | n < N t} := by
  have hm : Measurable (fun t => if N t ≤ n then y t else fallback) :=
    Measurable.ite (measurableSet_le hN measurable_const) hy measurable_const
  rw [measureReal_def, measureReal_def, Measure.map_apply hm hs, Measure.map_apply hy hs]
  apply abs_sub_le_iff.mpr
  constructor
  · rw [sub_le_iff_le_add', ← measureReal_def, ← measureReal_def]
    refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
    intro t ht
    by_cases h : N t ≤ n
    · exact Or.inl (by simpa only [Set.mem_preimage, h, ite_true] using ht)
    · exact Or.inr (lt_of_not_ge h)
  · rw [sub_le_iff_le_add', ← measureReal_def, ← measureReal_def]
    refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
    intro t ht
    by_cases h : N t ≤ n
    · exact Or.inl (by simpa only [Set.mem_preimage, h, ite_true] using ht)
    · exact Or.inr (lt_of_not_ge h)

variable {d : ℕ}

/-- Convert an exact run with a tail estimate to a capped approximation.
Only the probability of the strict tail is lost in total variation. -/
theorem cut_exact {A : Algorithm (E d) (E d)} {f : E d → ℝ}
    {y : A.Ω → E d} {N : A.Ω → ℕ} {ε r : ℝ}
    (hy : Measurable y) (hN : Measurable N)
    (he : ∀ᵐ t ∂A.μ, A.EndsAt f t (y t) (N t))
    (hex : Exact f (A.μ.map y)) (ht : A.μ.real {t | n < N t} ≤ ε) (hr : 0 ≤ r) :
    (A.cut n 0).Solves f r (work A.μ N r) (TV f ε) := by
  refine ⟨fun t => if N t ≤ n then y t else 0, fun t => min (N t) n,
    Measurable.ite (measurableSet_le hN measurable_const) hy measurable_const,
    hN.min measurable_const, he.mono fun _ h => h.cut n 0, ?_, ?_⟩
  · intro s hs
    rw [← hex s hs]
    exact (A.cut_law n 0 y N hy hN s hs).trans ht
  · apply ENNReal.rpow_le_rpow _ (by positivity)
    exact lintegral_mono fun t => ENNReal.rpow_le_rpow
      (Nat.cast_le.mpr (min_le_left (N t) n)) hr

end Algorithm
end GaussianTilts.Paper
