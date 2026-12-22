module

public import GaussianTilts.PoolRouteProgram

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Paper.Balanced.Wrapper

namespace Leave

variable {p : Plan} {b : Budget} {d j : ℕ} {F R : Type}
  [MeasurableSpace F] [MeasurableSpace R]
  {D : Routines d F R} {M : Data d F R} {f : E d → ℝ} {μ : Measure F} {ν : Measure R}

def immediate (f : E d → ℝ) (ψ : E d → ℝ≥0∞) :=
  ∫⁻ z, ENNReal.ofReal (low f z) * ψ z.1 ∂poolLaw d

def pureWeight (M : Data d F R) (f : E d → ℝ) (μ : Measure F) (φ : Mark d → ℝ≥0∞) :=
  ∫⁻ z, ∫⁻ t, φ (z,H f z,M.S z t) ∂μ ∂Ledger.active f

def plainCost (M : Data d F R) (f : E d → ℝ) (μ : Measure F) (k : ℕ) :=
  ∫⁻ z, Plan.expense μ (M.c z) k ∂Ledger.active f

def read (ψ : E d → ℝ≥0∞) (φ : Mark d → ℝ≥0∞) : Signal d → ℝ≥0∞ :=
  Sum.elim (fun _ => 0) (Sum.elim ψ φ)

theorem read_m {ψ : E d → ℝ≥0∞} {φ : Mark d → ℝ≥0∞}
    (hψ : Measurable ψ) (hφ : Measurable φ) : Measurable (read ψ φ) :=
  measurable_const.sumElim (hψ.sumElim hφ)

theorem deck_law (hp : p.Valid) (hf : Measurable f)
    {ψ : E d → ℝ≥0∞} {φ : Pool d × ℝ → ℝ≥0∞}
    (hψ : Measurable ψ) (hφ : Measurable φ) :
    ENNReal.ofReal (width p/17) *
      (∫⁻ v, test ψ φ (selected hp f v) ∂drawLaw d) =
      immediate f ψ +
        ENNReal.ofReal (4.65*p.total) * (∫⁻ z, φ (z,H f z) ∂Ledger.active f) := by
  have hm : Measurable (fun z => ENNReal.ofReal (low f z) * ψ z.1) :=
    (low_m hf).ennreal_ofReal.mul (hψ.comp measurable_fst)
  rw [deck_score hp hf hψ hφ,immediate,Ledger.active_eq hf,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,← lintegral_add_left hm]
  apply lintegral_congr
  intro z
  by_cases hz : high f z <;> simp [score,hz]

def afterPlain (M : Data d F R) (μ : Measure F) (φ : Mark d → ℝ≥0∞)
    (v : Pool d × ℝ) :=
  ∫⁻ t, φ (v.1,v.2,M.S v.1 t) ∂μ

theorem afterPlain_m [IsProbabilityMeasure μ] (M : Data d F R)
    {φ : Mark d → ℝ≥0∞} (hφ : Measurable φ) : Measurable (afterPlain M μ φ) :=
  (hφ.comp (measurable_fst.fst.prodMk
    (measurable_fst.snd.prodMk (M.measurableS.comp
      (measurable_fst.fst.prodMk measurable_snd))))).lintegral_prod_right'

theorem select_mean (M : Data d F R) (μ : Measure F) [IsProbabilityMeasure μ]
    (ψ : E d → ℝ≥0∞) (φ : Mark d → ℝ≥0∞) (v : Route d) :
    (∫⁻ t, read ψ φ (returnTo M (t,v)) ∂μ) = test ψ (afterPlain M μ φ) v := by
  rcases v with _|x|x
  · simp [returnTo,read,test]
  · simp [returnTo,read,test]
  · rfl

theorem ordinary_law (hp : p.Valid) (M : Data d F R) (μ : Measure F)
    [IsProbabilityMeasure μ] (hf : Measurable f)
    {ψ : E d → ℝ≥0∞} {φ : Mark d → ℝ≥0∞}
    (hψ : Measurable ψ) (hφ : Measurable φ) :
    ENNReal.ofReal (width p/17) *
      (∫⁻ t, read ψ φ (output hp M f t) ∂ordinaryLaw d μ) =
      immediate f ψ + ENNReal.ofReal (4.65*p.total)*pureWeight M f μ φ := by
  have hm : Measurable (fun t => read ψ φ (output hp M f t)) :=
    (read_m hψ hφ).comp (output_m hp M hf)
  rw [ordinaryLaw,lintegral_prod _ hm.aemeasurable]
  simp only [output,select_mean M μ ψ φ]
  exact deck_law hp hf hψ (afterPlain_m M hφ)

def afterCost (M : Data d F R) (μ : Measure F) (k : ℕ) (v : Pool d × ℝ) :=
  Plan.expense μ (M.c v.1) k

theorem afterCost_m [IsProbabilityMeasure μ] (M : Data d F R) (k : ℕ) :
    Measurable (afterCost M μ k) :=
  (Plan.expense_m M.measurableC k).lintegral_prod_right'.comp measurable_fst

theorem select_cost (M : Data d F R) (μ : Measure F) {k : ℕ} (hk : k ≠ 0) (v : Route d) :
    (∫⁻ t, (bill M (t,v):ℝ≥0∞)^k ∂μ) = test (fun _ => 0) (afterCost M μ k) v := by
  rcases v with _|x|x
  · simp [bill,test,hk]
  · simp [bill,test,hk]
  · rfl

theorem ordinary_cost (hp : p.Valid) (M : Data d F R) (μ : Measure F)
    [IsProbabilityMeasure μ] (hf : Measurable f) {k : ℕ} (hk : k ≠ 0) :
    ENNReal.ofReal (width p/17) * Plan.expense (ordinaryLaw d μ) (extra hp M f) k =
      ENNReal.ofReal (4.65*p.total)*plainCost M f μ k := by
  have hm := Plan.expense_m (extra_m hp M hf) k
  rw [Plan.expense,ordinaryLaw,lintegral_prod _ hm.aemeasurable]
  simp only [extra,select_cost M μ hk]
  rw [deck_law hp hf measurable_const (afterCost_m M k)]
  simp [immediate,afterCost,plainCost]

theorem mark_eq (M : Data d F R) (μ : Measure F) (ν : Measure R)
    (hf : Measurable f) (k : ℕ) :
    M.markCharge f μ ν k =
      Plan.expense ν M.r k + ENNReal.ofReal 4.65 * plainCost M f μ k := by
  rw [plainCost,Ledger.active_eq hf]
  rfl

end Leave

end GaussianTilts.Paper.Balanced.Wrapper
