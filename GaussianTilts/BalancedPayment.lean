module

public import GaussianTilts.BalancedGate

@[expose] public section

/-! With one-dimensional increasing tests, the positive-part upper bound
is attained by a scalar threshold. No atomless-density assumption is needed. -/

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal
noncomputable section
namespace GaussianTilts.Paper.Balanced

variable {e d n : ℕ} {ε : Word n} {l : ℝ}

theorem Profile.attained (p : Profile ε l) (hn : 0 < n) {q : ℝ → ℝ} (hm : Monotone q)
    (v : ℝ) :
    ∃ c : ℝ, 0 ≤ c ∧
      c * (∫ z, above v (q z) ∂seedLaw) + (∫ z, max (p.w z - c) 0 ∂seedLaw) =
        ∫ z, above v (q (p.T z)) ∂seedLaw := by
  let S := insert (0:ℝ) (p.w '' {z | q z ≤ v})
  have hb : BddAbove S := by
    refine ⟨count n, fun x hx => ?_⟩
    rcases hx with rfl|⟨z,_,rfl⟩
    · exact (count_pos n).le
    · exact p.bounded hn _
  let c := sSup S
  have he (z : ℝ) : c * above v (q z) + max (p.w z - c) 0 = p.w z * above v (q z) := by
    unfold above
    split
    next h =>
      have hc : c ≤ p.w z := by
        refine csSup_le (insert_nonempty _ _) (fun x hx => ?_)
        rcases hx with rfl|⟨y,hy,rfl⟩
        · exact (p.pos _).le
        · exact p.increasing (le_of_not_gt fun hyz =>
            (h.trans_le (hm hyz.le)).not_ge hy)
      rw [max_eq_left (sub_nonneg.mpr hc)]
      ring
    next h =>
      have hc : p.w z ≤ c := le_csSup hb
        (mem_insert_of_mem _ (mem_image_of_mem _ (le_of_not_gt h)))
      rw [max_eq_right (sub_nonpos.mpr hc)]
      ring
  refine ⟨c, le_csSup hb (mem_insert _ _), ?_⟩
  have hi := above_integrable (μ := seedLaw) hm.measurable v
  have hj := ((p.integrable hn).sub' (integrable_const c)).pos_part
  have ha : Measurable (fun z => above v (q z)) := (above_measurable _).comp hm.measurable
  rw [← integral_const_mul,← integral_add (hi.const_mul c) hj,p.transfer ha]
  exact integral_congr_ae (Filter.Eventually.of_forall he)

theorem gate_comparison (rearrange : Ehrhard) (ls : Gross) (hn : 0 < n)
    {A : E e × E d → ℝ} (hA : Measurable A) (hL : ∀ u, LipschitzWith 1 (fun w => A (u,w)))
    (hl : 0 ≤ l) (p : Profile ε l) {F : Event d e n} (hF : ∀ δ, Measurable (F δ))
    (hb : ∀ δ z, 0 ≤ F δ z ∧ F δ z ≤ 1) {g : ℝ} (hg : reference F ≤ survival g) :
    biased A l F ≤ psi (g - drift n l) := by
  obtain ⟨c,hc,he⟩ := p.attained hn monotone_id g
  change c * (∫ z, above g z ∂seedLaw) + (∫ z, max (p.w z - c) 0 ∂seedLaw) =
    ∫ z, above g (p.T z) ∂seedLaw at he
  rw [integral_above] at he
  let r := ∫ z, max (p.w z - c) 0 ∂seedLaw
  have hi := (ordinary_integrable hF hb).const_mul c
  have h : biased A l F ≤ ∫ u, c * ordinaryAt F u + r ∂stdGaussian (E e) :=
    integral_mono_of_nonneg (Filter.Eventually.of_forall (weighted_nonneg _ _ hb))
      (hi.add (integrable_const _)) (Filter.Eventually.of_forall fun u =>
        test_price_at rearrange hn hA hL hl hF hb p u hc)
  rw [integral_add hi (integrable_const _),integral_const_mul,integral_const,
    probReal_univ,one_smul] at h
  exact h.trans ((add_le_add (mul_le_mul_of_nonneg_left hg hc) le_rfl).trans
    (he.le.trans (shift_tail ls p hn hl g)))

end GaussianTilts.Paper.Balanced
