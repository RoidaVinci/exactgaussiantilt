module

public import GaussianTilts.HardEstimate
public import GaussianTilts.HardWindow

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set Metric
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Paper.Hard

variable {v M C : ℝ} {n k : ℕ} {b : E (2*n) → ℝ}

def obstructionFn (v : ℝ) (b : E (2*n) → ℝ) (k : ℕ) (z : ℂ) :=
  analyticZ z * (approximation b k z - 1/2) - v

theorem UnitWeight.obstruction_diff (hb : UnitWeight b) (v : ℝ) (k : ℕ) :
    DifferentiableOn ℂ (obstructionFn v b k) window := by
  have ha := analyticZ_diff (S := window) (fun _ h => by linarith [h.1])
  exact (ha.mul (((hb.approx_diff k).differentiableOn).sub (differentiableOn_const _))).sub
    (differentiableOn_const _)

theorem obstruction_root (hv : 0 < v) (b : E (2*n) → ℝ) (k : ℕ) :
    ‖obstructionFn v b k root‖ = v := by
  rw [obstructionFn,analyticZ_root,zero_mul,zero_sub,norm_neg,Complex.norm_real,
    Real.norm_of_nonneg hv.le]

theorem pow_le_exp_mul {x : ℝ} (hx : 1 ≤ x) {n : ℕ} (hn : 1 ≤ n) :
    x ≤ exp (log x * n) := by
  rw [mul_comm,exp_natCast_mul,exp_log (by linarith)]
  exact le_self_pow₀ hx (by omega)

theorem UnitWeight.obstruction_large (hb : UnitWeight b) (hk : 0 < k) (hn : 1 ≤ n)
    (hv : 0 < v) (hM : 1 ≤ M) {z : ℂ} (hz : z ∈ window) (hm : ‖analyticZ z‖ ≤ M) :
    ‖obstructionFn v b k z‖ ≤ exp ((log (2*M+v)+log growth)*n) := by
  have hg := one_le_pow₀ (n := n) growth_ge
  have hf := hb.approx_bound hk hz
  have ht : ‖(1:ℂ)/2‖ ≤ 1 := by norm_num [norm_div]
  have hs : ‖approximation b k z-1/2‖ ≤ 2*growth^n :=
    (norm_sub_le _ _).trans (by linarith)
  rw [obstructionFn,add_mul,exp_add,mul_comm (log growth),exp_natCast_mul,
    exp_log (by linarith [growth_ge] : 0 < growth)]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hv.le]
  have h₁ := mul_le_mul hm hs (norm_nonneg _) (by linarith)
  have h₂ := mul_le_mul_of_nonneg_right
    (pow_le_exp_mul (by linarith : 1 ≤ 2*M+v) hn) (by linarith : 0 ≤ growth^n)
  nlinarith

theorem UnitWeight.obstruction_small (hb : UnitWeight b) (hk : 0 < k)
    (hM : 1 ≤ M) {q : ℝ} (hq : q ∈ Icc (5/2:ℝ) (7/2))
    (hm : ‖analyticZ q‖ ≤ M) {ε : ℝ} (hε : 0 < ε)
    (ha : |model b k q - response v q⁻¹| ≤ 2*ε) (ht : growth^n * (1-cutSq)^k ≤ ε) :
    ‖obstructionFn v b k q‖ ≤ 4*M*ε := by
  have hq' : 0 < q := by linarith [hq.1]
  have he : obstructionFn v b k q =
      analyticZ q * (approximation b k q - (response v q⁻¹:ℂ)) := by
    rw [obstructionFn,← response_eq v hq']
    ring
  have ha' : ‖(model b k q:ℂ) - (response v q⁻¹:ℂ)‖ ≤ 2*ε := by
    rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact ha
  have hx : ‖approximation b k q - (response v q⁻¹:ℂ)‖ ≤ 4*ε :=
    (norm_sub_le_norm_sub_add_norm_sub _ (model b k q:ℂ) _).trans
      (by linarith [(hb.approx_error hk hq).trans ht])
  rw [he,norm_mul]
  exact (mul_le_mul hm hx (norm_nonneg _) (by linarith)).trans (by linarith)

theorem large_degree (hM : 1 ≤ M) (C : ℝ) :
    ∃ K : ℕ, 0 < K ∧ ∀ n : ℕ, 1 ≤ n →
      growth^n * (1-cutSq)^(K*n) ≤ 1/(4*M) * exp (-C*n) := by
  have h := cut_pos
  obtain ⟨K,hK⟩ := exists_nat_gt (max 0 ((C + log growth + log (4*M))/cutSq))
  have hp : 0 < K := by exact_mod_cast (lt_of_le_of_lt (le_max_left _ _) hK)
  have hk := (div_lt_iff₀ h).mp (lt_of_le_of_lt (le_max_right _ _) hK)
  refine ⟨K,hp,fun n hn => ?_⟩
  have hg : 0 < growth := by linarith [growth_ge]
  have hr : 1 - cutSq ≤ exp (-cutSq) := by linarith [add_one_le_exp (-cutSq)]
  have ht := pow_le_pow_left₀ (sub_nonneg.mpr cut_lt.le) hr (K*n)
  refine le_trans (mul_le_mul_of_nonneg_left ht (pow_nonneg hg.le n)) ?_
  rw [one_div,inv_mul_eq_div,le_div_iff₀ (by linarith : 0 < 4*M)]
  refine (mul_le_mul_of_nonneg_left (pow_le_exp_mul (by linarith : 1 ≤ 4*M) hn)
    (by positivity : 0 ≤ growth^n * exp (-cutSq)^(K*n))).trans ?_
  rw [← exp_log hg,← exp_natCast_mul,← exp_natCast_mul,← exp_add,← exp_add,exp_le_exp]
  push_cast
  nlinarith [mul_le_mul_of_nonneg_right hk.le (Nat.cast_nonneg (α := ℝ) n)]

/-- The degree scales linearly with the budget. The resulting
dimension and accuracy constants are uniform over all experiments. -/
theorem separation (hv : 0 < v) :
    ∃ c C : ℝ, ∃ K : ℕ, 0 < c ∧ 0 < C ∧ 0 < K ∧
    ∀ n : ℕ, 1 ≤ n → ∀ F : ℝ × E (dim (K*n) n) → ℝ≥0∞,
      Reads n F → (∀ t, F t ≤ 1) →
      ∃ x, hidden x ∧ c * exp (-C*n) <
        |realPart (average F) x - response v (‖x‖^2)| := by
  obtain ⟨M,hM,hm⟩ := analyticZ_bound
  have hA : 0 ≤ log (2*M+v)+log growth :=
    add_nonneg (log_nonneg (by linarith)) (log_nonneg growth_ge)
  obtain ⟨C,hC,hbad⟩ := obstruction hv hA
  obtain ⟨K,hK,hdeg⟩ := large_degree hM C
  have hMp : 0 < M := by linarith
  refine ⟨1/(4*M),C,K,by positivity,hC,hK,fun n hn F hF h₁ => ?_⟩
  have hk : 0 < K*n := Nat.mul_pos hK hn
  have he : 0 < 1/(4*M) * exp (-C*n) := by positivity
  by_contra! h
  obtain ⟨b,hb,ha⟩ := hF.approx h₁ hk he
    (T := response v) (fun _ hp => response_cont _ (by linarith [hp.1])) h
  refine hbad n hn _ (hb.obstruction_diff v _) (obstruction_root hv _ _)
    (fun z hz => hb.obstruction_large hk hn hv hM hz (hm z hz)) ?_
  intro q hq
  refine (hb.obstruction_small hk hM hq (hm _ (window_real hq)) he (ha _ hq)
    (hdeg n hn)).trans ?_
  rw [← mul_assoc, mul_one_div_cancel (by positivity : 4*M ≠ 0),one_mul]

end GaussianTilts.Paper.Hard
