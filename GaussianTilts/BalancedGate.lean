module

public import GaussianTilts.BalancedDomination
public import GaussianTilts.BalancedWarp

@[expose] public section

/-! Testing a nonnegative likelihood against arbitrary gates in [0,1].
The convex comparison is used before conditioning on a gate. -/

open MeasureTheory ProbabilityTheory Real Finset
open scoped NNReal BigOperators
noncomputable section
namespace GaussianTilts.Paper.Balanced

variable {e d n : ℕ} {A : E e × E d → ℝ} {F : Event d e n} {l c : ℝ}

def ordinaryAt (F : Event d e n) (u : E e) :=
  𝔼 ε, ∫ V, F ε (u,V) ∂stdGaussian (Columns d n)

def weightedAt (A : E e × E d → ℝ) (l : ℝ) (F : Event d e n) (u : E e) :=
  𝔼 ε, ∫ V, likelihood ε l (responses A u V) * F ε (u,V) ∂stdGaussian (Columns d n)

theorem weighted_nonneg (A : E e × E d → ℝ) (l : ℝ)
    (hb : ∀ ε z, 0 ≤ F ε z ∧ F ε z ≤ 1) (u : E e) :
    0 ≤ weightedAt A l F u := by
  exact expect_nonneg fun ε _ => integral_nonneg (fun V =>
    mul_nonneg (likelihood_pos _ _ _).le (hb ε _).1)

theorem ordinary_integrable (hF : ∀ ε, Measurable (F ε))
    (hb : ∀ ε z, 0 ≤ F ε z ∧ F ε z ≤ 1) :
    Integrable (ordinaryAt F) (stdGaussian (E e)) := by
  have hi (ε : Word n) : Integrable (F ε)
      ((stdGaussian (E e)).prod (stdGaussian (Columns d n))) :=
    integrable_unit (hF ε) (hb ε)
  exact integrable_expect (fun ε => (hi ε).integral_prod_left)

theorem test_price {x b : ℝ} (h : 0 ≤ b ∧ b ≤ 1) :
    x * b ≤ c * b + max (x-c) 0 := by
  rw [← sub_le_iff_le_add', ← sub_mul]
  rcases le_total c x with he|he
  · exact (mul_le_of_le_one_right (sub_nonneg.mpr he) h.2).trans (le_max_left _ _)
  · exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr he) h.1).trans (le_max_right _ _)

theorem test_column_price (hn : 0 < n) (hA : Measurable A)
    (hF : ∀ ε, Measurable (F ε)) (hb : ∀ ε z, 0 ≤ F ε z ∧ F ε z ≤ 1)
    (u : E e) (δ : Word n) (l : ℝ) (hc : 0 ≤ c) :
    (∫ V, likelihood δ l (responses A u V) * F δ (u,V) ∂stdGaussian (Columns d n)) ≤
      c * (∫ V, F δ (u,V) ∂stdGaussian (Columns d n)) +
      ∫ V, max (likelihood δ l (responses A u V) - c) 0 ∂stdGaussian (Columns d n) := by
  have hi : Integrable (fun V => F δ (u,V)) (stdGaussian (Columns d n)) :=
    integrable_unit ((hF δ).comp (measurable_const.prodMk measurable_id)) (fun _ => hb δ _)
  have hj := tail_integrable (μ := stdGaussian (Columns d n)) hn δ l hc (fixed_responses hA u)
  rw [← integral_const_mul,← integral_add (hi.const_mul _) hj]
  exact integral_mono_of_nonneg
    (Filter.Eventually.of_forall fun V => mul_nonneg (likelihood_pos _ _ _).le (hb _ _).1)
    ((hi.const_mul _).add hj) (Filter.Eventually.of_forall fun _ => test_price (hb _ _))

theorem test_price_at (rearrange : Ehrhard) (hn : 0 < n) (hA : Measurable A)
    (hL : ∀ u, LipschitzWith 1 (fun w => A (u,w))) (hl : 0 ≤ l)
    (hF : ∀ ε, Measurable (F ε)) (hb : ∀ ε z, 0 ≤ F ε z ∧ F ε z ≤ 1)
    {ε : Word n} (p : Profile ε l) (u : E e) (hc : 0 ≤ c) :
    weightedAt A l F u ≤ c * ordinaryAt F u + ∫ z, max (p.w z - c) 0 ∂seedLaw := by
  refine (expect_le_expect (s := univ)
    (fun δ _ => test_column_price hn hA hF hb u δ l hc)).trans ?_
  rw [expect_add_distrib,← mul_expect,
    ← integral_expect (fun δ => tail_integrable hn δ l hc (fixed_responses hA u))]
  have he := p.integral_law hn (f := fun x => max (x-c) 0) (by fun_prop)
  rw [he]
  exact add_le_add le_rfl (convex_comparison rearrange hn ε hA hL u hl hc)

end GaussianTilts.Paper.Balanced
