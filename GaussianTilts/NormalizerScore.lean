module

public import GaussianTilts.NormalizerBase

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Normalizer

/-! The explicit exponential orientation of a single pair and its product.
The quantity v changes sign under the swap, including v=0 at ties. -/

abbrev Pair := unitInterval × unitInterval
abbrev Pairs (B : ℝ) := Cell B → Pair

variable {B : ℝ}

def delta (i : Cell B) (p : Pair) := weight i * ((p.2:ℝ) - (p.1:ℝ))
def bias (i : Cell B) (p : Pair) := Real.exp (delta i p) / Real.cosh (delta i p)
def score (a b : Table B) := ∏ i, bias i (a i,b i)
def product (u : Pairs B) := ∏ i, bias i (u i)

theorem delta_measurable (i : Cell B) : Measurable (delta i) :=
  measurable_const.mul (measurable_snd.subtypeVal.sub measurable_fst.subtypeVal)

theorem bias_measurable (i : Cell B) : Measurable (bias i) :=
  (delta_measurable i).exp.div (delta_measurable i).cosh

theorem score_measurable (B : ℝ) : Measurable (Function.uncurry (score (B := B))) :=
  Finset.measurable_prod _ (f := fun i (p : Table B × Table B) => bias i (p.1 i,p.2 i))
    (fun i _ => (bias_measurable i).comp
      (((measurable_pi_apply i).comp measurable_fst).prodMk
        ((measurable_pi_apply i).comp measurable_snd)))

theorem product_measurable (B : ℝ) : Measurable (product (B := B)) :=
  Finset.measurable_prod _ (f := fun i (u : Pairs B) => bias i (u i))
    (fun i _ => (bias_measurable i).comp (measurable_pi_apply i))

theorem delta_swap (i : Cell B) (p : Pair) : delta i p.swap = -delta i p := by
  simp only [delta,Prod.fst_swap,Prod.snd_swap,← mul_neg,neg_sub]

theorem delta_sq (i : Cell B) (p : Pair) : delta i p ^ 2 ≤ weight i ^ 2 := by
  have he : |(p.2:ℝ) - (p.1:ℝ)| ≤ 1 := abs_le.mpr
    ⟨by linarith [p.2.property.1,p.1.property.2],by linarith [p.1.property.1,p.2.property.2]⟩
  have h : ((p.2:ℝ) - (p.1:ℝ))^2 ≤ 1 := by
    simpa using pow_le_pow_left₀ (abs_nonneg _) he 2
  rw [delta,mul_pow]
  exact mul_le_of_le_one_right (sq_nonneg _) h

theorem bias_pos (i : Cell B) (p : Pair) : 0 < bias i p :=
  div_pos (Real.exp_pos _) (Real.cosh_pos _)

theorem bias_swap (i : Cell B) (p : Pair) : bias i p + bias i p.swap = 2 := by
  unfold bias
  rw [delta_swap,Real.cosh_neg,← add_div,div_eq_iff (Real.cosh_pos _).ne',Real.cosh_eq]
  ring

theorem bias_le (i : Cell B) (p : Pair) : bias i p ≤ 2 := by
  linarith [bias_swap i p,bias_pos i p.swap]

theorem bias_half (i : Cell B) (p : Pair) : bias i p / 2 ∈ Set.Icc (0:ℝ) 1 :=
  ⟨half_pos (bias_pos i p) |>.le, by linarith [bias_le i p]⟩

theorem bias_log (i : Cell B) (p : Pair) :
    Real.log (bias i p) = delta i p - Real.log (Real.cosh (delta i p)) := by
  rw [bias,Real.log_div (Real.exp_pos _).ne' (Real.cosh_pos _).ne',Real.log_exp]

/-- Symmetrizing the second moment gives the sharp exp(v²) estimate. -/
theorem bias_pair_sq (i : Cell B) (p : Pair) :
    (bias i p ^ 2 + bias i p.swap ^ 2) / 2 ≤ Real.exp (weight i ^ 2) := by
  have he : (bias i p ^ 2 + bias i p.swap ^ 2) / 2 =
      Real.cosh (2 * delta i p) / Real.cosh (delta i p)^2 := by
    rw [bias,bias,delta_swap,Real.cosh_neg,div_pow,div_pow,← add_div,
      Real.cosh_eq (2*delta i p),← Real.exp_natCast_mul,← Real.exp_natCast_mul]
    push_cast
    rw [neg_mul_eq_mul_neg]
    ring
  rw [he,← Real.log_le_iff_le_exp (div_pos (Real.cosh_pos _) (pow_pos (Real.cosh_pos _) _)),
    Real.log_div (Real.cosh_pos _).ne' (pow_pos (Real.cosh_pos _) _).ne',Real.log_pow]
  push_cast
  linarith [Local.log_cosh_power (delta i p) (p := 2) (by norm_num),delta_sq i p]

theorem score_pos (a b : Table B) : 0 < score a b :=
  Finset.prod_pos fun i _ => bias_pos i _

theorem score_le (a b : Table B) : score a b ≤ 2 ^ Fintype.card (Cell B) := by
  have h := Finset.prod_le_prod₀ (s := Finset.univ)
    (fun i _ => (bias_pos i (a i,b i)).le) (fun i _ => bias_le i _)
  simpa only [score,Finset.prod_const,Finset.card_univ] using h

theorem score_log (a b : Table B) :
    Real.log (score a b) =
      A B b - A B a - ∑ i, Real.log (Real.cosh (delta i (a i,b i))) := by
  rw [score, Real.log_prod (fun i _ => (bias_pos i _).ne')]
  simp_rw [bias_log]
  rw [Finset.sum_sub_distrib]
  simp only [A,delta,mul_sub,Finset.sum_sub_distrib]

theorem score_log_lower (a b : Table B) :
    A B b - A B a - 1 ≤ Real.log (score a b) := by
  rw [score_log]
  refine sub_le_sub_left ?_ _
  refine (Finset.sum_le_sum (fun i _ => (Local.log_cosh_le _).trans
    (div_le_div_of_nonneg_right (delta_sq i (a i,b i)) (by norm_num : (0:ℝ) ≤ 2)))).trans ?_
  rw [← Finset.sum_div]
  linarith [sum_weight_sq B]

theorem score_log_upper (a b : Table B) :
    Real.log (score a b) ≤ A B b - A B a := by
  rw [score_log]
  apply sub_le_self
  refine Finset.sum_nonneg fun i _ => Real.log_nonneg ?_
  have h (x : ℝ) : 1 ≤ Real.cosh x := by
    nlinarith [Real.cosh_pos x,Real.cosh_sq x,sq_nonneg (Real.sinh x)]
  exact h _

theorem score_log_abs (a b : Table B) :
    |Real.log (score a b)| ≤ (⌈B⌉₊ : ℝ) + 1 := by
  exact abs_le.mpr ⟨by linarith [score_log_lower a b,A_nonneg b,A_le a],
    by linarith [score_log_upper a b,A_le b,A_nonneg a]⟩

end GaussianTilts.Normalizer
