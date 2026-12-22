module

public import GaussianTilts.StepCentral

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts

namespace Step
variable {d : ℕ} {n : ℝ} {g : Space d → ℝ}

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {m : ℕ}
variable {Υ : Type*} [MeasurableSpace Υ] {ν : Measure Υ} [IsProbabilityMeasure ν]
variable {C : ℝ} {V : Space d → Υ → ℝ}

/-- Exactly the log and score inputs from the local construction, at
δ = 1 / √n. The work estimate is not used in Lemma 14. -/
structure Extra (ν : Measure Υ) (C n : ℝ) (g : Space d → ℝ)
    (V : Space d → Υ → ℝ) : Prop where
  pos : ∀ x u, 0 < V x u
  meas : Measurable (Function.uncurry V)
  log_int : ∀ x, Integrable (fun u => Real.log (V x u)) ν
  log_lower : ∀ x, Real.sqrt n * g x - C ≤ ∫ u, Real.log (V x u) ∂ν
  power_int : Integrable (fun z => V z.1 z.2 ^ (9/4:ℝ)) ((gaussian d).prod ν)
  power_bound : (∫ z, V z.1 z.2 ^ (9/4:ℝ) ∂(gaussian d).prod ν) ≤ C

def extraConst (C : ℝ) := Real.exp (5*|(-9:ℝ)| + (-9:ℝ)^2/2) + C

theorem extraConst_pos (h : 0 ≤ C) : 0 < extraConst C := by unfold extraConst; positivity

theorem young_extra (x : ℝ) {a : ℝ} (ha : 0 ≤ a) :
    Real.exp (-x) * a^2 ≤ Real.exp (-9*x) + a^(9/4:ℝ) := by
  have h := Real.young_inequality_of_nonneg (Real.exp_pos (-x)).le (sq_nonneg a)
    (show (9:ℝ).HolderConjugate (9/8) by rw [Real.holderConjugate_iff]; norm_num)
  rw [← Real.exp_mul, show -x * 9 = -9*x by ring, ← Real.rpow_natCast_mul ha,
    show ((↑(2:ℕ)):ℝ)*(9/8) = 9/4 by norm_num] at h
  exact h.trans (add_le_add (div_le_self (Real.exp_pos _).le (by norm_num))
    (div_le_self (Real.rpow_nonneg ha _) (by norm_num)))

theorem Extra.weighted (hv : Extra ν C n g V) (hg : Small n g) :
    Integrable (fun z => Real.exp (-g z.1) * V z.1 z.2^2) ((gaussian d).prod ν) ∧
    (∫ z, Real.exp (-g z.1) * V z.1 z.2^2 ∂(gaussian d).prod ν) ≤ extraConst C := by
  have hi := (hg.int_mul (-9)).comp_fst ν
  have hj := hv.power_int
  have hm : Measurable (fun z : Space d × Υ => Real.exp (-g z.1) * V z.1 z.2^2) :=
    (hg.meas.comp measurable_fst).neg.exp.mul (hv.meas.pow_const _)
  have hle (z : Space d × Υ) := young_extra (g z.1) (hv.pos z.1 z.2).le
  have hI := (hi.add hj).mono_nonneg hm.aestronglyMeasurable
    (Eventually.of_forall fun z => mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
    (Eventually.of_forall hle)
  refine ⟨hI, (integral_mono hI (hi.add hj) hle).trans ?_⟩
  rw [integral_add' hi hj, integral_fun_fst (fun x => Real.exp (-9*g x)),
    probReal_univ, one_smul]
  exact add_le_add (hg.uniform _) hv.power_bound

def kappa (n : ℝ) := Real.exp (-Real.sqrt n/2)
theorem kappa_pos (n : ℝ) : 0 < kappa n := Real.exp_pos _
theorem kappa_le (n : ℝ) : kappa n ≤ 1 :=
  Real.exp_le_one_iff.mpr (by linarith [Real.sqrt_nonneg n])

def kappaConst := (64:ℝ)^4 * (Nat.factorial 4 : ℝ)
theorem kappaConst_pos : 0 < kappaConst := by unfold kappaConst; positivity

theorem kappa_rate (hn : 0 < n) : kappa n ≤ kappaConst/n^2 := by
  have h := tail_poly (Real.sqrt_pos_of_pos hn) 4
  rw [show Real.sqrt n ^ 4 = n^2 by rw [show 4=2*2 by norm_num,pow_mul,Real.sq_sqrt hn.le]] at h
  exact (Real.exp_le_exp.mpr (show -Real.sqrt n / 2 ≤ -Real.sqrt n/64 by
    linarith [Real.sqrt_nonneg n])).trans h

namespace Sensor
omit [IsProbabilityMeasure ν]
variable (p : Sensor d Ω)

/-- The unused independent tape is never queried when the flag vanishes. -/
def score (n : ℝ) (V : Space d → Υ → ℝ) (t : Batch d Ω m) (v : Υ) :=
  p.R t + kappa n * p.flag (t none) * V (t none).1 v

theorem score_meas (hv : Extra ν C n g V) :
    Measurable (Function.uncurry (p.score (m := m) n V)) :=
  (p.R_meas.comp measurable_fst).add
    ((measurable_const.mul (p.flag_meas.comp ((measurable_pi_apply none).comp
      measurable_fst))).mul (hv.meas.comp ((((measurable_pi_apply none).comp
      measurable_fst).fst).prodMk measurable_snd)))

theorem score_ge (hv : Extra ν C n g V) (t : Batch d Ω m) (v : Υ) :
    p.R t ≤ p.score n V t v :=
  le_add_of_nonneg_right (mul_nonneg
    (mul_nonneg (kappa_pos _).le (p.flag_nonneg _)) (hv.pos _ _).le)

theorem score_pos (hv : Extra ν C n g V) (t : Batch d Ω m) (v : Υ) :
    0 < p.score n V t v := lt_of_lt_of_le (p.R_pos _) (p.score_ge hv _ _)

theorem score_upper (hv : Extra ν C n g V) (t : Batch d Ω m) (v : Υ) :
    p.score n V t v ≤ p.R t + kappa n * V (t none).1 v := by
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (kappa_pos n).le (p.flag_le _)) (hv.pos _ _).le)

theorem score_sq (hv : Extra ν C n g V) (t : Batch d Ω m) (v : Υ) :
    p.score n V t v ^ 2 ≤ (1+kappa n) * (p.R t ^ 2 + kappa n * V (t none).1 v ^ 2) := by
  refine (pow_le_pow_left₀ (p.score_pos hv _ _).le (p.score_upper hv t v) 2).trans ?_
  nlinarith only [mul_nonneg (kappa_pos n).le (sq_nonneg (p.R t - V (t none).1 v))]

end Sensor
end Step
end GaussianTilts
