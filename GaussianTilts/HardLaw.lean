module

public import GaussianTilts.HardShell

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set Metric
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Paper.Hard

variable {d n k : ℕ} {z : E d → ℝ} {b : E (2*n) → ℝ} {p q ε : ℝ}

def dim (k n : ℕ) := 2*(k+1)+2*n

def scale (k n : ℕ) :=
  (unitVol (2*(k+1)) * ((k:ℝ)+1)) / (unitVol (dim k n) * ((k:ℝ)+1+n))

theorem scale_pos (k n : ℕ) : 0 < scale k n := by
  exact div_pos (mul_pos (unitVol_pos _) (by positivity))
    (mul_pos (unitVol_pos _) (by positivity))

def wt (k : ℕ) (q r : ℝ) := max (1-q*r) 0 ^ k

def total (b : E (2*n) → ℝ) (k : ℕ) (q : ℝ) :=
  ∫ u, b u * wt k q (‖u‖^2)

def model (b : E (2*n) → ℝ) (k : ℕ) (q : ℝ) :=
  scale k n * q^n * total b k q

theorem wt_eq (k : ℕ) (hp : 0 < p) (r : ℝ) :
    max (p-r) 0 ^ k = p^k * wt k p⁻¹ r := by
  unfold wt
  rw [← mul_pow, mul_max_of_nonneg _ _ hp.le, mul_zero, mul_sub, mul_one, ← mul_assoc,
    mul_inv_cancel₀ hp.ne',one_mul]

theorem rad_eq (hp : 0 < p) :
    rad b k p = p^k * total b k p⁻¹ := by
  rw [rad,total,← integral_const_mul]
  simp_rw [wt_eq k hp,mul_left_comm (p^k)]

theorem UnitWeight.wt_int (hb : UnitWeight b) (hk : 0 < k) (hq : 0 < q) :
    Integrable (fun u => b u * wt k q (‖u‖^2)) := by
  have hi := hb.rad_int hk q⁻¹
  simp_rw [wt_eq k (inv_pos.mpr hq),inv_inv,mul_left_comm (b _)] at hi
  have he := hi.const_mul (q^k)
  simpa only [← mul_assoc,← mul_pow,mul_inv_cancel₀ hq.ne',one_pow,one_mul] using he

def area (k n : ℕ) (p : ℝ) :=
  unitVol (dim k n) * (((k:ℝ)+1+n) * p^(k+n))

theorem area_pos (k n : ℕ) (hp : 0 < p) : 0 < area k n p :=
  mul_pos (unitVol_pos _) (by positivity)

theorem model_eq (hp : 0 < p) :
    unitVol (2*(k+1)) * (((k:ℝ)+1) * rad b k p) =
    model b k p⁻¹ * area k n p := by
  have hu := unitVol_pos (dim k n)
  rw [rad_eq hp,model,scale,area,inv_pow,pow_add]
  field_simp

theorem normalized (n : ℕ) (hk : 0 < k) (hq : 0 < q) : model (full (2*n)) k q = 1 := by
  have he := full_eq n hk (inv_pos.mpr hq)
  rw [model_eq (inv_pos.mpr hq),inv_inv] at he
  apply mul_right_cancel₀ (area_pos k n (inv_pos.mpr hq)).ne'
  rw [one_mul]
  exact he

theorem Reads.approx {F : ℝ × E (dim k n) → ℝ≥0∞} (h : Reads n F) (h₁ : ∀ t, F t ≤ 1)
    (hk : 0 < k) (hε : 0 < ε) {T : ℝ → ℝ}
    (hT : ∀ p ∈ Ioo (1/4:ℝ) (1/2), ContinuousAt T p)
    (ha : ∀ x : E (dim k n), ‖x‖^2 ∈ Icc (1/4:ℝ) (1/2) →
      |realPart (average F) x - T (‖x‖^2)| ≤ ε) :
    ∃ b : E (2*n) → ℝ, UnitWeight b ∧ ∀ q ∈ Icc (5/2:ℝ) (7/2),
      |model b k q - T q⁻¹| ≤ 2*ε := by
  obtain ⟨b,hb,he⟩ := (h.pad (m := 2*n) (by omega)).mass (m := k+1) (n := 2*n)
    h₁ (Nat.succ_pos _)
  refine ⟨b,hb,fun q hq => ?_⟩
  have hp : 0 < q := by linarith [hq.1]
  have hv : q⁻¹ ∈ Ioo (1/4:ℝ) (1/2) := by
    constructor
    · rw [lt_inv_comm₀ (by norm_num) hp]; linarith [hq.2]
    · rw [inv_lt_comm₀ hp (by norm_num)]; linarith [hq.1]
  have hu := (average_w h.measurable h₁).realPart_w
  have hB := hb.mass_deriv hk he q⁻¹
  have hV : HasDerivAt (ballMass (full (dim k n))) (area k n q⁻¹) q⁻¹ :=
    full_deriv (m := k) (n := n) (by unfold dim; omega) (inv_pos.mpr hp)
  rw [model_eq (inv_pos.mpr hp),inv_inv] at hB
  have hh := hu.ratio hε (hT _ hv) (by
    filter_upwards [Ioo_mem_nhds hv.1 hv.2] with t ht
    intro v hv
    subst t
    exact ha v ⟨ht.1.le, ht.2.le⟩) hB hV
  have hn := area_pos k n (inv_pos.mpr hp)
  rw [← sub_mul,abs_mul,abs_of_pos hn] at hh
  exact le_of_mul_le_mul_right hh hn

end GaussianTilts.Paper.Hard
