module

public import GaussianTilts.HardPolynomial

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set Metric
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Paper.Hard

variable {n k : ℕ} {b : E (2*n) → ℝ} {z : ℂ} {q : ℝ}

theorem model_scale (n : ℕ) (hk : 0 < k) :
    scale k n * 5^n * total (full (2*n)) k ref = growth^n := by
  calc
    _ = growth^n * model (full (2*n)) k ref := by
      rw [model,growth, div_pow]
      have h := ref_pos
      field_simp
    _ = _ := by rw [normalized n hk ref_pos,mul_one]

theorem wt_pos (k : ℕ) (q r : ℝ) : 0 ≤ wt k q r :=
  pow_nonneg (le_max_right _ _) _

theorem integral_bound {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {g : E (2*n) → Y} {s : Set (E (2*n))} {a : ℝ} (ha : 0 ≤ a)
    (hk : 0 < k) (hs : MeasurableSet s)
    (h : ∀ x ∈ s, ‖g x‖ ≤ a * wt k ref (‖x‖^2)) :
    ‖∫ x in s, g x‖ ≤ a * total (full (2*n)) k ref := by
  have hi := ((full_w (2*n)).wt_int hk ref_pos).const_mul a
  have hp : ∀ x : E (2*n), 0 ≤ a * (full (2*n) x * wt k ref (‖x‖^2)) :=
    fun _ => mul_nonneg ha (mul_nonneg zero_le_one (wt_pos _ _ _))
  rw [total, ← integral_const_mul]
  refine le_trans ?_ (setIntegral_le_integral (s := s) hi (Eventually.of_forall hp))
  apply norm_integral_le_of_norm_le hi.integrableOn
  filter_upwards [ae_restrict_mem hs] with x hx
  simpa only [full,one_mul] using h x hx

theorem UnitWeight.polynomial_bound (hb : UnitWeight b) (hk : 0 < k) (hz : z ∈ window) :
    ‖polynomial (fun u => (b u:ℂ)) k z‖ ≤ total (full (2*n)) k ref := by
  unfold polynomial
  refine le_trans (integral_bound (a := 1) zero_le_one hk (central_m _) ?_) (one_mul _).le
  intro x hx
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hb.2 x).1,norm_pow]
  exact mul_le_mul (hb.2 x).2 (pow_le_pow_left₀ (norm_nonneg _)
    (window_norm hz (sq_nonneg _) ((central_iff x).mp hx)) k) (by positivity) zero_le_one

theorem UnitWeight.approx_bound (hb : UnitWeight b) (hk : 0 < k) (hz : z ∈ window) :
    ‖approximation b k z‖ ≤ growth^n := by
  have hs := scale_pos k n
  rw [approximation,norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg hs.le,norm_pow,
    ← model_scale n hk]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz.2.le _) hs.le)
    (hb.polynomial_bound hk hz) (norm_nonneg _) (by positivity)

theorem UnitWeight.tail_bound (hb : UnitWeight b) (hk : 0 < k) (hq : 5/2 ≤ q) :
    ‖∫ x in (central (2*n))ᶜ, b x * wt k q (‖x‖^2)‖ ≤
      (1-cutSq)^k * total (full (2*n)) k ref := by
  refine integral_bound (pow_nonneg (sub_nonneg.mpr cut_lt.le) k) hk (central_m _).compl ?_
  intro x hx
  have h := (hb.2 x)
  rw [Real.norm_of_nonneg (mul_nonneg h.1 (wt_pos _ _ _))]
  refine (mul_le_of_le_one_left (wt_pos _ _ _) h.2).trans ?_
  exact tail_weight k (le_of_not_ge (fun h => hx ((central_iff _).mpr h))) hq

theorem UnitWeight.approx_error (hb : UnitWeight b) (hk : 0 < k)
    (hq : q ∈ Icc (5/2:ℝ) (7/2)) :
    ‖approximation b k q - (model b k q:ℂ)‖ ≤ growth^n * (1-cutSq)^k := by
  have hp : 0 < q := by linarith [hq.1]
  have hs := scale_pos k n
  have h : ((model b k q:ℂ) - approximation b k q) =
      ((scale k n * q^n * (∫ x in (central (2*n))ᶜ, b x * wt k q (‖x‖^2)) : ℝ) : ℂ) := by
    rw [approximation,polynomial_real b k hq.2,setIntegral_compl (central_m _) (hb.wt_int hk hp),
      model,total]
    push_cast
    ring
  rw [norm_sub_rev,h,Complex.norm_real, norm_mul,Real.norm_of_nonneg (by positivity :
    0 ≤ scale k n * q^n)]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hp.le (by linarith [hq.2] : q ≤ 5) n) hs.le)
    (hb.tail_bound hk hq.1) (norm_nonneg _) (by positivity)).trans ?_
  rw [← model_scale n hk]
  exact le_of_eq (by ring)

end GaussianTilts.Paper.Hard
