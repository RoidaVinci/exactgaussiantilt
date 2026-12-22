module
public import GaussianTilts.BalancedRoute

@[expose] public section

/-! Uniform geometric estimates for the masses and the sizes of later column arrays. -/

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal BigOperators
noncomputable section
namespace GaussianTilts.Paper.Balanced.Wrapper

open Arc

variable {d : ℕ} {f : E d → ℝ}

theorem geom_enn {G : ℕ → ℝ≥0∞} {A r B : ℝ} (ha : 0 ≤ A) (hr : 0 ≤ r)
    (hr' : r < 1) (h : ∀ i, G i ≤ ENNReal.ofReal (A * r^i)) (hb : A/(1-r) ≤ B) :
    ∑' i, G i ≤ ENNReal.ofReal B := by
  apply (tsum_le_tsum (g := fun i => ENNReal.ofReal (A * r^i)) h).trans
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => mul_nonneg ha (pow_nonneg hr i))
    ((summable_geometric_of_lt_one hr hr').mul_left A),tsum_mul_left,
    tsum_geometric_of_lt_one hr hr',← div_eq_mul_inv]
  exact ENNReal.ofReal_mono hb

theorem mass_decay (i : ℕ) : Arc.mass fast (i+1) ≤ Arc.mass fast i * 0.00155 := by
  rw [Arc.mass]
  apply mul_le_mul_of_nonneg_left _ (fast_basic.mass_pos _).le
  have h : 3.6 ≤ s fast i := by
    change 3.6 ≤ 3.6 * 2^i
    exact le_mul_of_one_le_right (by norm_num) (one_le_pow₀ (by norm_num))
  refine le_trans (b := exp (-6.48)) (exp_le_exp.mpr ?_) ?_
  · nlinarith
  · apply exp_reduce (y := 0.667) <;> norm_num [polynomial,Finset.sum_range_succ,Nat.factorial]

theorem mass_bound (i : ℕ) : Arc.mass fast i ≤ 0.0025 * 0.00155^i := by
  induction i with
  | zero => norm_num [fast,Arc.mass]
  | succ i ih =>
    rw [pow_succ,← mul_assoc]
    exact (mass_decay i).trans (mul_le_mul_of_nonneg_right ih (by norm_num))

theorem size_bound (i : ℕ) : (size fast (i+1):ℝ) ≤ 180 * 4^i := by
  induction i with
  | zero => norm_num [fast,size,halfCount]
  | succ i ih =>
    rw [size_next,pow_succ]
    linarith

theorem later_bound (k : ℕ) :
    (∑' i, ENNReal.ofReal (Arc.mass fast (i+k))) ≤ ENNReal.ofReal (0.00251 * 0.00155^k) := by
  refine geom_enn (A := 0.0025 * 0.00155^k) (r := 0.00155) (by positivity)
    (by norm_num) (by norm_num) (fun i => ENNReal.ofReal_mono ((mass_bound _).trans_eq ?_)) ?_
  · rw [pow_add]; ring
  · apply le_of_sub_nonneg
    ring_nf
    positivity

def branchMass (i : ℕ) :=
  ENNReal.ofReal (amplitude i false) + ENNReal.ofReal (amplitude i true)

theorem enn_split (f : ℕ → ℝ≥0∞) : (∑' i, f i) = f 0 + ∑' i, f (i+1) := by
  rw [ENNReal.tsum_eq_iSup_nat' (tendsto_add_atTop_nat 1), ENNReal.tsum_eq_iSup_nat,
    ENNReal.add_iSup]
  simp only [Finset.sum_range_succ',add_comm (f 0)]

theorem mass_sum : (∑' i, branchMass i) ≤ ENNReal.ofReal 0.9 := by
  rw [enn_split branchMass]
  have hm : (∑' i, branchMass (i+1)) ≤ ENNReal.ofReal 0.00502 := by
    have h := later_bound 0
    simp only [Nat.add_zero,pow_zero,mul_one] at h
    simp only [branchMass,amplitude,tsum_add]
    refine (add_le_add h h).trans ?_
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    exact ENNReal.ofReal_mono (by norm_num)
  refine (add_le_add le_rfl hm).trans ?_
  simp only [branchMass,amplitude]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
    ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  exact ENNReal.ofReal_mono (by norm_num)

end GaussianTilts.Paper.Balanced.Wrapper
