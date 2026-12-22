module

public import GaussianTilts.LatencyTail

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Latency

def discrete {ι : Type} [MeasurableSpace ι] (p : ι → ℝ) : Measure ι :=
  Measure.sum (fun i => ENNReal.ofReal (p i) • Measure.dirac i)

theorem discrete_prob {ι : Type} [MeasurableSpace ι]
    {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (h : HasSum p 1) : IsProbabilityMeasure (discrete p) := by
  constructor
  rw [discrete,Measure.sum_apply _ MeasurableSet.univ]
  simp only [smul_apply, smul_eq_mul, measure_univ,mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg hp h.summable,h.tsum_eq,ENNReal.ofReal_one]

theorem discrete_integral {ι : Type} [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {p : ι → ℝ} (f : ι → ℝ≥0∞) :
    (∫⁻ i, f i ∂discrete p) = ∑' i, ENNReal.ofReal (p i) * f i := by
  rw [discrete,lintegral_sum_measure]
  simp only [lintegral_smul_measure,lintegral_dirac,smul_eq_mul]

theorem chance_sum : HasSum chance 1 := by
  have h := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ)≤1/2)
    (by norm_num)).mul_right (1/2:ℝ)
  convert h using 1
  · ext n
    simp [chance,pow_succ]
  · norm_num

instance : IsProbabilityMeasure (discrete chance) :=
  discrete_prob (fun n => (chance_pos n).le) chance_sum

def lottery : Measure Lot :=
  ((discrete chance).prod (discrete chance)).map (fun x => ⟨x.1,x.2⟩)

instance : IsProbabilityMeasure lottery := by
  constructor
  rw [lottery, Measure.map_apply (measurable_of_countable _) MeasurableSet.univ,
    Set.preimage_univ,measure_univ]

def Lot.price (l : Lot) : ℝ := chance l.k * chance l.j

theorem lottery_integral (f : Lot → ℝ≥0∞) :
    (∫⁻ l, f l ∂lottery) = ∑' k, ∑' j, ENNReal.ofReal (Lot.price ⟨k,j⟩) * f ⟨k,j⟩ := by
  rw [lottery,lintegral_map (measurable_of_countable _) (measurable_of_countable _),
    lintegral_prod _ (measurable_of_countable _).aemeasurable, discrete_integral]
  refine tsum_congr fun k => ?_
  rw [discrete_integral,← ENNReal.tsum_mul_left]
  refine tsum_congr fun j => ?_
  simp only [Lot.price,ENNReal.ofReal_mul (chance_pos _).le,mul_assoc]

def slotLaw (l : Lot) := discrete (fun _ : Fin l.N => (l.N:ℝ)⁻¹)
instance (l : Lot) : IsProbabilityMeasure (slotLaw l) := by
  refine discrete_prob (fun _ => by positivity) ?_
  convert hasSum_fintype (fun _ : Fin l.N => (l.N:ℝ)⁻¹) using 1
  simp [mul_inv_cancel₀ (show (l.N:ℝ) ≠ 0 by exact_mod_cast l.Npos.ne')]

theorem slot_integral (l : Lot) (f : Fin l.N → ℝ≥0∞) :
    (∫⁻ i, f i ∂slotLaw l) = ∑ i, ENNReal.ofReal ((l.N:ℝ)⁻¹) * f i := by
  rw [slotLaw, discrete_integral, tsum_fintype]

def speed : ℝ := 1/4400000000

theorem speed_pos : 0 < speed := by norm_num [speed]

theorem geo_cost (n : ℕ) :
    chance n * exp (((n:ℝ)+1)/4) ≤ (2/3:ℝ)*(2/3:ℝ)^n := by
  have a : exp (1/4) ≤ 4/3 := by
    have b := add_one_le_exp (-(1/4))
    rw [exp_neg] at b
    have c : (3/4:ℝ) ≤ (exp (1/4))⁻¹ := by linarith
    rw [le_inv_comm₀ (by norm_num) (exp_pos _)] at c
    norm_num at c
    exact c
  have b : (1/2:ℝ) * exp (1/4) ≤ 2/3 := by linarith
  convert pow_le_pow_left₀ (by positivity) b (n+1) using 1
  · rw [mul_pow,← exp_natCast_mul]
    unfold chance
    push_cast
    ring_nf
  · rw [pow_succ',mul_comm]

theorem lottery_cost :
    (∫⁻ l, ENNReal.ofReal (exp (speed * l.charge)) ∂lottery) ≤ ENNReal.ofReal 4 := by
  rw [lottery_integral]
  let p (i : ℕ) := ENNReal.ofReal ((2/3)*(2/3:ℝ)^i)
  have hu : (∑' i, p i) ≤ ENNReal.ofReal 2 := by
    refine (sum_geo_bound (by norm_num : (0:ℝ)≤2/3) (by norm_num : (0:ℝ)≤2/3)
      (by norm_num) (fun _ => le_rfl)).trans (le_of_eq (by norm_num))
  have hw (l : Lot) : ENNReal.ofReal l.price * ENNReal.ofReal (exp (speed*l.charge)) ≤
      p l.k * p l.j := by
    have h : speed*l.charge ≤ ((l.k:ℝ)+1)/4 + ((l.j:ℝ)+1)/4 := by
      have a : (l.charge:ℝ) ≤ 1100000000*l.len := by exact_mod_cast l.charge_bound
      rw [Lot.cLen] at a
      unfold speed
      linarith
    unfold p Lot.price
    have a := chance_pos l.k
    have b := chance_pos l.j
    rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    refine (mul_le_mul_of_nonneg_left (exp_le_exp.mpr h) (by positivity)).trans ?_
    rw [exp_add, mul_mul_mul_comm]
    exact mul_le_mul (geo_cost _) (geo_cost _) (by positivity) (by positivity)
  refine (tsum_le_tsum (fun k => tsum_le_tsum (fun j => hw ⟨k,j⟩))).trans ?_
  change (∑' k, ∑' j, p k * p j) ≤ _
  simp_rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
  refine (mul_le_mul' hu hu).trans ?_
  rw [← ENNReal.ofReal_mul (by norm_num)]
  norm_num

end GaussianTilts.Latency
