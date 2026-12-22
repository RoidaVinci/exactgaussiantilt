module

public import GaussianTilts.PoolTicket

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Paper.Balanced.Wrapper

open Latency (flag flag_m)

namespace Play

variable {p : Plan} {b : Budget} {d j : ℕ} {F R : Type}
  [MeasurableSpace F] [MeasurableSpace R]
  {D : Routines d F R} {M : Data d F R} {f : E d → ℝ} {μ : Measure F} {ν : Measure R}

variable [IsProbabilityMeasure μ]

def passes (hp : p.Valid) (M : Data d F R) (μ : Measure F) (m : Mark d) :=
  ∫⁻ t, flag (won hp M (t,m) = true) ∂hp.ticketLaw μ

def charge (hp : p.Valid) (M : Data d F R) (μ : Measure F) (k : ℕ) (m : Mark d) :=
  ∫⁻ t, (paid p M (t,m):ℝ≥0∞)^k ∂hp.ticketLaw μ

theorem won_flag (hp : p.Valid) (M : Data d F R) :
    Measurable (fun u => flag (won hp M u = true)) :=
  flag_m (won_m hp M (measurableSet_singleton true))

theorem passes_m (hp : p.Valid) (M : Data d F R) (μ : Measure F)
    [IsProbabilityMeasure μ] : Measurable (passes hp M μ) :=
  ((won_flag hp M).comp measurable_swap).lintegral_prod_right'

theorem charge_m (hp : p.Valid) (M : Data d F R) (μ : Measure F)
    [IsProbabilityMeasure μ] (k : ℕ) : Measurable (charge hp M μ k) :=
  ((Plan.expense_m (paid_m p M) k).comp measurable_swap).lintegral_prod_right'

theorem ticket_exchange (hp : p.Valid) (μ : Measure F) [IsProbabilityMeasure μ]
    {X : F → ℝ} (hX : Measurable X) {G : F × p.Ticket F → ℝ≥0∞} (hG : Measurable G) :
    ENNReal.ofReal p.total * (∫⁻ x, ENNReal.ofReal (X x) *
      (∫⁻ t, G (x,t) ∂hp.ticketLaw μ) ∂μ) =
      ∑' j, ENNReal.ofReal (p.W j) *
        (∫⁻ x, ENNReal.ofReal (X x) *
          (∫⁻ v, G (x,⟨j,v⟩) ∂p.levelLaw j μ) ∂μ) := by
  have h (x : F) : ENNReal.ofReal p.total * (ENNReal.ofReal (X x) *
      (∫⁻ t, G (x,t) ∂hp.ticketLaw μ)) =
      ∑' j, ENNReal.ofReal (p.W j) * (ENNReal.ofReal (X x) *
          (∫⁻ v, G (x,⟨j,v⟩) ∂p.levelLaw j μ)) := by
    rw [mul_left_comm, hp.ticket_integral μ (G:=fun t => G (x,t))
      (hG.comp (measurable_const.prodMk measurable_id)),← ENNReal.tsum_mul_left]
    exact tsum_congr fun _ => mul_left_comm _ _ _
  have hm (j : ℕ) : Measurable (fun x : F => ENNReal.ofReal (p.W j) *
      (ENNReal.ofReal (X x) * (∫⁻ v, G (x,⟨j,v⟩) ∂p.levelLaw j μ))) := by
    have hv : Measurable (fun z : F × p.Board j F => G (z.1,⟨j,z.2⟩)) :=
      hG.comp (measurable_fst.prodMk ((p.ticket_m j).comp measurable_snd))
    exact measurable_const.mul (hX.ennreal_ofReal.mul hv.lintegral_prod_right')
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  simp_rw [h]
  rw [lintegral_tsum (fun j => (hm j).aemeasurable)]
  exact tsum_congr fun _ => lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

theorem conditional_accept (hp : p.Valid) (h : Implements D f M μ ν)
    {z : Pool d} (hz : high f z) :
    ENNReal.ofReal p.total * (∫⁻ x, ENNReal.ofReal (M.S z x) *
      passes hp M μ (z,H f z,M.S z x) ∂μ) = ENNReal.ofReal (residual f z) := by
  let G := fun u : F × p.Ticket F => flag (won hp M (u.2,z,H f z,M.S z u.1) = true)
  have hm : Measurable G := (won_flag hp M).comp
    (measurable_snd.prodMk (measurable_const.prodMk
      (measurable_const.prodMk ((Ledger.s_m M z).comp measurable_fst))))
  refine (ticket_exchange hp μ (Ledger.s_m M z) hm).trans ?_
  refine Eq.trans ?_ (hp.all_levels (Ledger.good h z hz))
  refine tsum_congr fun j => congrArg (_ * ·) ?_
  refine lintegral_congr fun x => congrArg (_ * ·) ?_
  refine lintegral_congr fun u => congrArg flag ?_
  exact propext (result_eq hp j M ((z,H f z,M.S z x),u))

theorem conditional_cost (hp : p.Valid) (M : Data d F R) (μ : Measure F)
    [IsProbabilityMeasure μ] (k : ℕ) (f : E d → ℝ) (z : Pool d) :
    ENNReal.ofReal p.total * (∫⁻ x, ENNReal.ofReal (M.S z x) *
      charge hp M μ k (z,H f z,M.S z x) ∂μ) =
      ∑' j, ENNReal.ofReal (p.W j) *
        p.additional j μ (residual f z) (M.S z) (M.c z) k := by
  let G := fun u : F × p.Ticket F => (paid p M (u.2,z,H f z,M.S z u.1):ℝ≥0∞)^k
  have hm : Measurable G := (Plan.expense_m (paid_m p M) k).comp
    (measurable_snd.prodMk (measurable_const.prodMk
      (measurable_const.prodMk ((Ledger.s_m M z).comp measurable_fst))))
  exact ticket_exchange hp μ (Ledger.s_m M z) hm

def weighted (f : E d → ℝ) (M : Data d F R) (μ : Measure F) (φ : Mark d → ℝ≥0∞) :=
  ∫⁻ z, ∫⁻ x, ENNReal.ofReal (M.S z x) * φ (z,H f z,M.S z x) ∂μ ∂Ledger.active f

theorem additional_m (p : Plan) (M : Data d F R) (μ : Measure F)
    [IsProbabilityMeasure μ] (hf : Measurable f) (j k : ℕ) :
    Measurable (fun z => p.additional j μ (residual f z) (M.S z) (M.c z) k) := by
  let z := fun u : (Pool d × F) × p.Board j F => ((u.1.1,H f u.1.1,M.S u.1.1 u.1.2),u.2)
  have hz : Measurable z := (measurable_fst.fst.prodMk
    (((H_meas hf).comp measurable_fst.fst).prodMk
      (M.measurableS.comp measurable_fst))).prodMk measurable_snd
  exact (M.measurableS.ennreal_ofReal.mul
    (((Plan.expense_m (cost_m p j M) k).comp hz).lintegral_prod_right')).lintegral_prod_right'

theorem average_cost (hp : p.Valid) (M : Data d F R) (μ : Measure F)
    [IsProbabilityMeasure μ] (hf : Measurable f) (k : ℕ) :
    ENNReal.ofReal p.total * weighted f M μ (charge hp M μ k) =
      ∑' j, ENNReal.ofReal (p.W j) * Ledger.exposure p M f μ j k := by
  rw [weighted,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  simp_rw [conditional_cost hp M μ k f]
  rw [lintegral_tsum (fun j =>
    (measurable_const.fun_mul (additional_m p M μ hf j k)).aemeasurable)]
  exact tsum_congr fun _ => lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

end Play

end GaussianTilts.Paper.Balanced.Wrapper
