module

public import GaussianTilts.NormalizerGrid
public import GaussianTilts.PilotBracket
public import GaussianTilts.LocalHyperbolic

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Normalizer

/-! Ideal normalizer differences. The lower bound follows from symmetrizing
the exponential moment, the upper bound from Gaussian concentration. -/

variable {d : ℕ} {f g : Space d → ℝ} {B L ξ s t : ℝ}

def C (f : Space d → ℝ) (t : ℝ) :=
  logZ (fun x => t * f x) + logZ (fun x => -t * f x)

def difference (B : ℝ) (f : Space d → ℝ) (k : ℕ) :=
  C f (beta B k) - C f (beta B (k+1))

theorem C_zero (f : Space d → ℝ) : C f 0 = 0 := by simp [C,logZ]
theorem C_one (f : Space d → ℝ) : C f 1 = logZ f + logZ (-f) := by
  simp [C,Pi.neg_def]

theorem telescope (hB : 0 < B) (f : Space d → ℝ) :
    (∑ i : Cell B, weight i * difference B f (index i)) = C f 1 := by
  rw [sum_weighted]
  exact (Finset.sum_range_sub' (fun k => C f (beta B k)) _).trans (by
    rw [beta_zero hB,beta_end,C_zero,sub_zero])

private theorem cosh_mono {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) :
    Real.cosh x ≤ Real.cosh y := by
  have he := Real.exp_le_exp.mpr h
  have h1 := Real.one_le_exp hx
  have h2 := Real.one_le_exp (hx.trans h)
  have hmul := mul_nonneg (sub_nonneg.mpr he)
    (sub_nonneg.mpr (one_le_mul_of_one_le_of_one_le h1 h2))
  rw [Real.cosh_eq,Real.cosh_eq,Real.exp_neg,Real.exp_neg]
  field_simp
  linarith

private theorem cosh_scale (hs : 0 ≤ s) (hst : s ≤ t) (x : ℝ) :
    Real.cosh (s*x) ≤ Real.cosh (t*x) := by
  rw [← Real.cosh_abs,← Real.cosh_abs (t*x),abs_mul,abs_mul,abs_of_nonneg hs,
    abs_of_nonneg (hs.trans hst)]
  exact cosh_mono (mul_nonneg hs (abs_nonneg _)) (mul_le_mul_of_nonneg_right hst (abs_nonneg _))

private def symmetric (f : Space d → ℝ) (s : ℝ) (p : Space d × Space d) :=
  Real.cosh (s * (f p.1 - f p.2))

private theorem symm_identity (hf : IsInput L f) (s : ℝ) :
    Integrable (symmetric f s) ((gaussian d).prod (gaussian d)) ∧
    (∫ p, symmetric f s p ∂(gaussian d).prod (gaussian d)) = Real.exp (C f s) := by
  let a := fun x => Real.exp (s*f x)
  let b := fun x => Real.exp (-s*f x)
  have ha : Integrable a (gaussian d) := (hf.const_mul s).integrable_exp
  have hb : Integrable b (gaussian d) := (hf.const_mul (-s)).integrable_exp
  have he : symmetric f s = fun p => (a p.1 * b p.2 + b p.1 * a p.2) / 2 := by
    funext p
    simp only [symmetric,a,b,Real.cosh_eq,← Real.exp_add]
    ring_nf
  rw [he]
  refine ⟨((ha.mul_prod hb).add (hb.mul_prod ha)).div_const _,?_⟩
  rw [integral_div,integral_add (ha.mul_prod hb) (hb.mul_prod ha),
    integral_prod_mul a b,integral_prod_mul b a,C,Real.exp_add,
    logZ,logZ,Real.exp_log (integral_exp_pos ha),Real.exp_log (integral_exp_pos hb)]
  unfold a b
  ring

theorem C_mono (hf : IsInput L f) (hs : 0 ≤ s) (hst : s ≤ t) :
    C f s ≤ C f t := by
  obtain ⟨hI,hE⟩ := symm_identity hf s
  obtain ⟨hI',hE'⟩ := symm_identity hf t
  rw [← Real.exp_le_exp,← hE,← hE']
  exact integral_mono hI hI' (fun _ => cosh_scale hs hst _)

theorem C_increment (hL : 0 ≤ L) (hf : IsInput L f) (hs : 0 ≤ s) (hst : s ≤ t) :
    C f t - C f s ≤ (t^2-s^2)*L^2 := by
  have hp := gaussian_cgf_increment hL hf hs hst
  have hn := gaussian_cgf_increment hL (show IsInput L (-f) from LipschitzWith.neg hf) hs hst
  rw [show (∫ x, (-f) x ∂gaussian d) = -(∫ x, f x ∂gaussian d) from integral_neg f] at hn
  have he (x : ℝ) : C f x = cgf f (gaussian d) x + cgf (-f) (gaussian d) x := by
    simp [C,logZ,cgf,mgf]
  rw [he,he]
  linarith

theorem ideal_difference (hB : 0 < B) (hg : IsInput (√B) g) (k : ℕ) :
    difference B g k ∈ Set.Icc (0:ℝ) 1 := by
  have h := beta_antitone hB.le (Nat.le_succ k)
  refine ⟨sub_nonneg.mpr (C_mono hg (beta_nonneg _ _) h),?_⟩
  refine (C_increment (Real.sqrt_nonneg _) hg (beta_nonneg _ _) h).trans ?_
  rw [Real.sq_sqrt hB.le,sub_mul,beta_sq hB,beta_sq hB]
  exact rem_increment B k

theorem scaled_close (_hξ : 0 ≤ ξ) (hc : ∀ x, |f x - g x| ≤ ξ)
    (ha : |t| ≤ 1) (x : Space d) : |t*f x - t*g x| ≤ ξ := by
  rw [← mul_sub,abs_mul]
  exact (mul_le_mul ha (hc x) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

theorem scaled_observed (hB : 0 < B) (hξ : 0 ≤ ξ) (hf : IsObserved B ξ f)
    {k : ℕ} (ha : |t| = beta B k) :
    IsObserved (rem B k) ξ (fun x => t*f x) := by
  obtain ⟨hm,g,hg,hc⟩ := hf
  refine ⟨measurable_const.mul hm,fun x => t*g x,?_,scaled_close hξ hc (ha.trans_le (beta_le hB k))⟩
  simpa only [ha,abs_of_nonneg (Real.sqrt_nonneg B),beta_scale hB] using hg.const_mul t

private theorem logZ_close (hB : 0 < B) (hξ : 0 ≤ ξ) (hm : Measurable f)
    (hg : IsInput (√B) g) (hc : ∀ x, |f x - g x| ≤ ξ)
    {k : ℕ} (ha : |t| = beta B k) :
    |logZ (fun x => t*f x) - logZ (fun x => t*g x)| ≤ ξ := by
  have hf := (scaled_observed hB hξ (f := f) ⟨hm,g,hg,hc⟩ ha).integrable_exp
  have hg' := (hg.const_mul t).integrable_exp
  have h := scaled_close hξ hc (ha.trans_le (beta_le hB k))
  have hu := Pilot.logZ_mono_add hf hg' (fun x => (abs_le.mp (h x)).2)
  have hl := Pilot.logZ_mono_add hg' hf (c := ξ) (fun x => by
    linarith [(abs_le.mp (h x)).1])
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem perturbed_difference (hB : 0 < B) (hξ : 0 ≤ ξ) (hf : IsObserved B ξ f) (k : ℕ) :
    difference B f k ∈ Set.Icc (-(4*ξ)) (1+4*ξ) := by
  obtain ⟨hm,g,hg,hc⟩ := hf
  have h (l : ℕ) : |C f (beta B l) - C g (beta B l)| ≤ 2*ξ := by
    have hp := logZ_close hB hξ hm hg hc (abs_of_nonneg (beta_nonneg B l))
    have hn := logZ_close (t := -beta B l) hB hξ hm hg hc (k := l) (by
      rw [abs_neg,abs_of_nonneg (beta_nonneg B l)])
    unfold C
    rw [add_sub_add_comm,two_mul]
    exact (abs_add_le _ _).trans (add_le_add hp hn)
  obtain ⟨u,v⟩ := ideal_difference hB hg k
  unfold difference at *
  have h₁ := abs_le.mp (h k)
  have h₂ := abs_le.mp (h (k+1))
  exact ⟨by linarith,by linarith⟩

end GaussianTilts.Normalizer
