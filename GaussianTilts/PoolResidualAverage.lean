module

public import GaussianTilts.PoolResidualCrossing

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Paper.Balanced.Wrapper

namespace Residual

variable {d : ℕ} {f : E d → ℝ} {q φ : ℝ → ℝ}

open Allocation (Slot iid split_law split_expect expect_measurable)

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {U : X → ℝ} {V : Y → ℝ} {n : ℕ}

def avg (n : ℕ) (U : X → ℝ) (x : Slot n → X) := 𝔼 i, U (x i)

theorem avg_m (n : ℕ) (hU : Measurable U) : Measurable (avg n U) :=
  expect_measurable (f:=fun x : Slot n → X => fun i => U (x i))
    fun _ => hU.comp (measurable_pi_apply _)

omit [MeasurableSpace X] in
theorem avg_pos (n : ℕ) (hU : ∀ x, 0 < U x) (x : Slot n → X) : 0 < avg n U x := by
  rw [avg,Fintype.expect_eq_sum_div_card]
  exact div_pos (Finset.sum_pos (fun _ _ => hU _) Finset.univ_nonempty)
    (by simp [Slot])

theorem base (μ : Measure X) [IsProbabilityMeasure μ] (hU : Measurable U)
    {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ x, g (avg 0 U x) ∂iid μ 0) = ∫⁻ t, g (U t) ∂μ := by
  let i : Slot 0 := ⟨0,by simp⟩
  have he (x : Slot 0 → X) : avg 0 U x = U (x i) := by
    have h : (fun j => U (x j)) = fun _ : Slot 0 => U (x i) := by
      funext j
      rw [show j=i by ext; exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ j.isLt)]
    unfold avg
    rw [h,Fintype.expect_const]
  simp_rw [he]
  exact (measurePreserving_eval (fun _ : Slot 0 => μ) i).lintegral_comp (hg.comp hU)

theorem combine (μ : Measure X) [IsProbabilityMeasure μ] (hU : Measurable U)
    (n : ℕ) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ x, g (avg (n+1) U x) ∂iid μ (n+1)) =
    ∫⁻ x, ∫⁻ y, g ((avg n U x + avg n U y)/2) ∂iid μ n ∂iid μ n := by
  have hm : Measurable (fun p : (Slot n → X) × (Slot n → X) =>
      g ((avg n U p.1 + avg n U p.2)/2)) :=
    hg.comp ((((avg_m n hU).comp measurable_fst).add
      ((avg_m n hU).comp measurable_snd)).div_const _)
  rw [← lintegral_prod _ hm.aemeasurable,← (split_law μ n).lintegral_comp hm]
  exact lintegral_congr fun x => congrArg g (split_expect x U)

theorem separate {X' Y' : Type} [MeasurableSpace X'] [MeasurableSpace Y']
    {τ : Measure X'} {σ : Measure Y'} [IsProbabilityMeasure σ]
    {A : X' → ℝ} {B : Y' → ℝ} (hx : Below μ U ν V) (hy : Below τ A σ B)
    (hU : Measurable U) (hV : Measurable V) (hB : Measurable B)
    (u : ∀ x, 0 < U x) (b : ∀ y, 0 < B y)
    {G : ℝ → ℝ → ℝ} (hm : Measurable (Function.uncurry G))
    (hn : ∀ x y, 0 < x → 0 < y → 0 ≤ G x y)
    (hx' : ∀ y > 0, ConvexOn ℝ (Ioi 0) (fun x => G x y))
    (hy' : ∀ x > 0, ConvexOn ℝ (Ioi 0) (G x)) :
    (∫⁻ x, ∫⁻ y, ENNReal.ofReal (G (U x) (A y)) ∂τ ∂μ) ≤
    ∫⁻ x, ∫⁻ y, ENNReal.ofReal (G (V x) (B y)) ∂σ ∂ν := by
  calc
    _ ≤ ∫⁻ x, ∫⁻ y, ENNReal.ofReal (G (U x) (B y)) ∂σ ∂μ :=
      lintegral_mono fun x => hy _ (hm.comp (measurable_const.prodMk measurable_id))
        (fun y hy => hn _ _ (u x) hy) (hy' _ (u x))
    _ = ∫⁻ y, ∫⁻ x, ENNReal.ofReal (G (U x) (B y)) ∂μ ∂σ :=
      lintegral_lintegral_swap (hm.ennreal_ofReal.comp
        ((hU.comp measurable_fst).prodMk (hB.comp measurable_snd))).aemeasurable
    _ ≤ ∫⁻ y, ∫⁻ x, ENNReal.ofReal (G (V x) (B y)) ∂ν ∂σ :=
      lintegral_mono fun y => hx _ (hm.comp (measurable_id.prodMk measurable_const))
        (fun x hx => hn _ _ hx (b y)) (hx' _ (b y))
    _ = _ := by
      apply lintegral_lintegral_swap
      exact (hm.ennreal_ofReal.comp
        ((hV.comp measurable_snd).prodMk (hB.comp measurable_fst))).aemeasurable

theorem convex_avg (hφ : ConvexOn ℝ (Ioi 0) φ) {y : ℝ} (hy : 0 < y) :
    ConvexOn ℝ (Ioi 0) (fun x => φ ((x+y)/2)) := by
  refine ⟨convex_Ioi _,fun x hx z hz a b ha hb hab => ?_⟩
  have h := hφ.2 (show (x+y)/2 ∈ Ioi (0:ℝ) from half_pos (add_pos hx hy))
    (show (z+y)/2 ∈ Ioi (0:ℝ) from half_pos (add_pos hz hy)) ha hb hab
  simp only [smul_eq_mul] at h ⊢
  rw [show (a*x+b*z+y)/2 = a*((x+y)/2) + b*((z+y)/2) by
    linear_combination (-y/2) * hab]
  exact h

theorem averages (h : Below μ U ν V) (hU : Measurable U) (hV : Measurable V)
    (u : ∀ x, 0 < U x) (v : ∀ y, 0 < V y) (n : ℕ) :
    Below (iid μ n) (avg n U) (iid ν n) (avg n V) := by
  induction n with
  | zero =>
    intro φ hm hp hc
    rw [base _ hU hm.ennreal_ofReal,base _ hV hm.ennreal_ofReal]
    exact h φ hm hp hc
  | succ n ih =>
    intro φ hm hp hc
    rw [combine _ hU _ hm.ennreal_ofReal,combine _ hV _ hm.ennreal_ofReal]
    exact separate ih ih (avg_m n hU) (avg_m n hV) (avg_m n hV)
      (avg_pos n u) (avg_pos n v) (G:=fun x y => φ ((x+y)/2))
      (hm.comp ((measurable_fst.add measurable_snd).div_const 2))
      (fun x y hx hy => hp _ (half_pos (add_pos hx hy))) (fun _ hy => convex_avg hc hy)
      (fun x hx => by simpa only [add_comm x] using convex_avg hc hx)

end Residual

end GaussianTilts.Paper.Balanced.Wrapper
