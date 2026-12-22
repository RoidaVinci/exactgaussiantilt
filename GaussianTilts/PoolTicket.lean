module

public import GaussianTilts.PoolLevelProgram

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Paper.Balanced.Wrapper

namespace Plan
variable {p : Plan} {F : Type} [MeasurableSpace F]

abbrev Ticket (p : Plan) (F : Type) := Σ j : ℕ, p.Board j F

theorem ticket_m (p : Plan) (j : ℕ) :
    Measurable (Sigma.mk (β:=fun k : ℕ => p.Board k F) j) :=
  (Program.sigma_embedding _ j).measurable

theorem Valid.total_pos (hp : p.Valid) : 0 < p.total :=
  (hp.pos 0).trans_le (hp.summable.le_tsum 0 (fun _ _ => (hp.pos _).le))

theorem Valid.total_cast (hp : p.Valid) :
    ∑' j, ENNReal.ofReal (p.W j) = ENNReal.ofReal p.total :=
  (ENNReal.ofReal_tsum_of_nonneg (fun i => (hp.pos i).le) hp.summable).symm

def Valid.ticketLaw (_hp : p.Valid) (μ : Measure F) : Measure (p.Ticket F) :=
  (ENNReal.ofReal p.total)⁻¹ • Measure.sum (fun j => ENNReal.ofReal (p.W j) •
    (p.levelLaw j μ).map (Sigma.mk j))

instance Valid.ticket_probability (hp : p.Valid) (μ : Measure F)
    [IsProbabilityMeasure μ] : IsProbabilityMeasure (hp.ticketLaw μ) where
  measure_univ := by
    rw [ticketLaw,smul_apply,smul_eq_mul,Measure.sum_apply _ MeasurableSet.univ]
    simp only [smul_apply,smul_eq_mul,Measure.map_apply (ticket_m _ _) MeasurableSet.univ,
      preimage_univ,measure_univ,mul_one]
    rw [hp.total_cast,ENNReal.inv_mul_cancel
      (ENNReal.ofReal_pos.mpr hp.total_pos).ne' ENNReal.ofReal_ne_top]

theorem Valid.ticket_integral (hp : p.Valid) (μ : Measure F)
    {G : p.Ticket F → ℝ≥0∞} (hG : Measurable G) :
    ENNReal.ofReal p.total * (∫⁻ t, G t ∂hp.ticketLaw μ) =
      ∑' j, ENNReal.ofReal (p.W j) * (∫⁻ v, G ⟨j,v⟩ ∂p.levelLaw j μ) := by
  rw [ticketLaw,lintegral_smul_measure,smul_eq_mul,
    ENNReal.mul_inv_cancel_left (ENNReal.ofReal_pos.mpr hp.total_pos).ne'
      ENNReal.ofReal_ne_top,lintegral_sum_measure]
  simp_rw [lintegral_smul_measure,smul_eq_mul,lintegral_map hG (ticket_m _ _)]

end Plan

namespace Play

variable {p : Plan} {b : Budget} {d j : ℕ} {F R : Type}
  [MeasurableSpace F] [MeasurableSpace R]
  {D : Routines d F R} {M : Data d F R} {f : E d → ℝ} {μ : Measure F} {ν : Measure R}

abbrev Trial (p : Plan) (d : ℕ) (F : Type) := p.Ticket F × Mark d

def pack (p : Plan) (v : Trial p d F) : Σ j, Input d F p j :=
  ⟨v.1.1,v.2,v.1.2⟩

theorem pack_m (p : Plan) : Measurable (pack (d:=d) (F:=F) p) :=
  Program.measurable_sigma_prod fun j =>
    (Program.sigma_embedding (Input d F p) j).measurable.comp measurable_swap

def play (hp : p.Valid) (D : Routines d F R) : Program (Query d) (Trial p d F) Bool :=
  (Program.sigma (fun j => attempt hp j D)).pre _ (pack_m p)

def won (hp : p.Valid) (M : Data d F R) (u : Trial p d F) : Bool :=
  result hp u.1.1 M (u.2,u.1.2)

def paid (p : Plan) (M : Data d F R) (u : Trial p d F) : ℕ :=
  cost p u.1.1 M (u.2,u.1.2)

theorem won_m (hp : p.Valid) (M : Data d F R) : Measurable (won hp M) :=
  Program.measurable_sigma_prod fun j => (result_m hp j M).comp measurable_swap

theorem paid_m (p : Plan) (M : Data d F R) : Measurable (paid p M) :=
  Program.measurable_sigma_prod fun j => (cost_m p j M).comp measurable_swap

theorem play_run (hp : p.Valid) (h : Implements D f M μ ν) (u : Trial p d F) :
    (play hp D).RunsLE (f ∘ point) u (won hp M u) (paid p M u) :=
  attempt_run hp h (u.2,u.1.2)

end Play

end GaussianTilts.Paper.Balanced.Wrapper
