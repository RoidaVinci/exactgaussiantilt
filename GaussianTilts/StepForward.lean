module

public import GaussianTilts.StepMoment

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

abbrev Tape (d : ℕ) (Ω Υ : Type*) (m : ℕ) := Ω × Rest d Ω m × Υ
abbrev tapeLaw (d : ℕ) (μ : Measure Ω) (m : ℕ) (ν : Measure Υ) :=
  μ.prod ((restLaw d μ m).prod ν)

def join (a : Space d × Tape d Ω Υ m) := (attach (a.1,a.2.1) a.2.2.1, a.2.2.2)

theorem join_meas : Measurable (join (d := d) (Ω := Ω) (Υ := Υ) (m := m)) :=
  (attach_meas.comp ((measurable_fst.prodMk measurable_snd.fst).prodMk
    measurable_snd.snd.fst)).prodMk measurable_snd.snd.snd

theorem join_law (d : ℕ) (μ : Measure Ω) [IsProbabilityMeasure μ] (m : ℕ)
    (ν : Measure Υ) [IsProbabilityMeasure ν] :
    MeasurePreserving join ((gaussian d).prod (tapeLaw d μ m ν)) (joint d μ m ν) :=
  ((attach_law d μ m).prod (MeasurePreserving.id ν)).comp
    ((measurePreserving_prodAssoc (law d μ) (restLaw d μ m) ν).symm.comp
      (measurePreserving_prodAssoc (gaussian d) μ ((restLaw d μ m).prod ν)).symm)

namespace Sensor
variable (p : Sensor d Ω)

def forward (n : ℝ) (V : Space d → Υ → ℝ) (x : Space d) (t : Tape d Ω Υ m) :=
  p.score n V (attach (x,t.1) t.2.1) t.2.2

omit [IsProbabilityMeasure ν] in
theorem forward_meas (hv : Extra ν C n g V) :
    Measurable (Function.uncurry (p.forward (m:=m) n V)) :=
  (p.score_meas hv).comp join_meas

omit [IsProbabilityMeasure ν] in
theorem forward_pos (hv : Extra ν C n g V) (x : Space d) (t : Tape d Ω Υ m) :
    0 < p.forward n V x t := p.score_pos hv _ _

theorem fwd_moment (hg : Small n g) (hn : 24 ≤ n) (h : p.accurate μ n g)
    (hm : (m:ℝ)+1 = n^2) (hC : 0 ≤ C) (hv : Extra ν C n g V) :
    Integrable (fun z => Real.exp (-g z.1) * p.forward n V z.1 z.2 ^ 2)
      ((gaussian d).prod (tapeLaw d μ m ν)) ∧
    (∫ z, Real.exp (-g z.1) * p.forward n V z.1 z.2 ^ 2
      ∂(gaussian d).prod (tapeLaw d μ m ν)) ≤ 1 + momentConst C/n^2 := by
  have h₁ := p.scoreSq_bound hg hn h hm hC hv
  have h₂ := join_law d μ m ν
  have h₃ : Measurable (p.scoreSq (m:=m) n g V) :=
    (hg.meas.comp (((measurable_pi_apply none).comp measurable_fst).fst)).neg.exp.mul
      ((p.score_meas hv).pow_const _)
  exact ⟨(h₂.integrable_comp h₁.1.aestronglyMeasurable).mpr h₁.1,
    (Allocation.reindex_integral h₂ h₃).trans_le h₁.2⟩

omit [IsProbabilityMeasure ν] in
theorem log_lower (hv : Extra ν C n g V) (t : Batch d Ω m) (v : Υ) :
    -2 ≤ Real.log (p.score n V t v) :=
  (Real.le_log_iff_exp_le (p.score_pos hv _ _)).mpr ((p.R_lower _).trans (p.score_ge hv _ _))

omit [IsProbabilityMeasure ν] in
theorem log_abs (hv : Extra ν C n g V) (t : Batch d Ω m) (v : Υ) :
    |Real.log (p.score n V t v)| ≤ 3 + |Real.log (V (t none).1 v)| := by
  let b := |Real.log (V (t none).1 v)|
  have hb : 0 ≤ b := abs_nonneg _
  have h₁ : V (t none).1 v ≤ Real.exp b := by
    exact (Real.log_le_iff_le_exp (hv.pos _ _)).mp (le_abs_self _)
  have h₂ := Real.one_le_exp_iff.mpr hb
  have h₃ : Real.exp 2 + 1 ≤ Real.exp 3 := by
    rw [show (3:ℝ)=2+1 by norm_num,Real.exp_add]
    nlinarith [Real.add_one_le_exp (1:ℝ),Real.add_one_le_exp (2:ℝ)]
  refine abs_le.mpr ⟨by linarith [p.log_lower hv t v, abs_nonneg (Real.log (V (t none).1 v))],?_⟩
  apply (Real.log_le_iff_le_exp (p.score_pos hv _ _)).mpr
  rw [Real.exp_add]
  refine (p.score_upper hv _ _).trans ?_
  have h₄ := (mul_le_of_le_one_left (hv.pos (t none).1 v).le (kappa_le n)).trans h₁
  refine (add_le_add (p.R_upper _) h₄).trans ?_
  change Real.exp 2 + Real.exp b ≤ Real.exp 3 * Real.exp b
  nlinarith only [mul_le_mul_of_nonneg_right h₃ (Real.exp_pos b).le,
    mul_le_mul_of_nonneg_left h₂ (Real.exp_pos 2).le]

theorem log_int (μ : Measure Ω) [IsProbabilityMeasure μ] (m : ℕ) (hv : Extra ν C n g V)
    (x : Space d) :
    Integrable (fun t => Real.log (p.forward n V x t)) (tapeLaw d μ m ν) := by
  have hi := (((hv.log_int x).abs.comp_snd (restLaw d μ m)).comp_snd μ)
  have hm : Measurable (p.forward (m:=m) n V x) :=
    (p.forward_meas hv).comp (measurable_const.prodMk measurable_id)
  refine ((integrable_const 3).add hi).mono' hm.log.aestronglyMeasurable
    (Eventually.of_forall fun t => ?_)
  rw [Real.norm_eq_abs]
  exact p.log_abs hv (attach (x,t.1) t.2.1) t.2.2

theorem log_int_slot (μ : Measure Ω) [IsProbabilityMeasure μ] (m : ℕ)
    (hv : Extra ν C n g V) (x : Space d) (u : Ω) :
    Integrable (fun t => Real.log (p.forward n V x (u,t))) ((restLaw d μ m).prod ν) := by
  have hi := (hv.log_int x).abs.comp_snd (restLaw d μ m)
  have hm : Measurable (fun t : Rest d Ω m × Υ => p.forward n V x (u,t)) :=
    (p.forward_meas hv).comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  refine ((integrable_const 3).add hi).mono' hm.log.aestronglyMeasurable
    (Eventually.of_forall fun t => ?_)
  rw [Real.norm_eq_abs]
  exact p.log_abs hv (attach (x,u) t.1) t.2

end Sensor
end Step
end GaussianTilts
