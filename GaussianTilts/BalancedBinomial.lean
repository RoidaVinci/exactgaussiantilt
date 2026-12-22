module
public import GaussianTilts.BalancedOddBias
public import GaussianTilts.BalancedNarrow

@[expose] public section

/-! The conditioning correction at 48 slots. -/

open Real Finset
noncomputable section
namespace GaussianTilts.Paper.Balanced.Moments

def B (q : ℝ) :=
  (1:ℝ)^2 / 1 * q^0 +
  (24:ℝ)^2 / 1128 * q^2 +
  (276:ℝ)^2 / 194580 * q^4 +
  (2024:ℝ)^2 / 12271512 * q^6 +
  (10626:ℝ)^2 / 377348994 * q^8 +
  (42504:ℝ)^2 / 6540715896 * q^10 +
  (134596:ℝ)^2 / 69668534468 * q^12 +
  (346104:ℝ)^2 / 482320623240 * q^14 +
  (735471:ℝ)^2 / 2254848913647 * q^16 +
  (1307504:ℝ)^2 / 7309837001104 * q^18 +
  (1961256:ℝ)^2 / 16735679449896 * q^20 +
  (2496144:ℝ)^2 / 27385657281648 * q^22 +
  (2704156:ℝ)^2 / 32247603683100 * q^24 +
  (2496144:ℝ)^2 / 27385657281648 * q^26 +
  (1961256:ℝ)^2 / 16735679449896 * q^28 +
  (1307504:ℝ)^2 / 7309837001104 * q^30 +
  (735471:ℝ)^2 / 2254848913647 * q^32 +
  (346104:ℝ)^2 / 482320623240 * q^34 +
  (134596:ℝ)^2 / 69668534468 * q^36 +
  (42504:ℝ)^2 / 6540715896 * q^38 +
  (10626:ℝ)^2 / 377348994 * q^40 +
  (2024:ℝ)^2 / 12271512 * q^42 +
  (276:ℝ)^2 / 194580 * q^44 +
  (24:ℝ)^2 / 1128 * q^46 +
  (1:ℝ)^2 / 1 * q^48

set_option maxHeartbeats 3500000 in
theorem B_eq (q : ℝ) : correction 24 q = B q := by
  norm_num [B,correction,Finset.sum_range_succ,Nat.choose_eq_factorial_div_factorial,Nat.factorial]

theorem log_bias_upper {q Q r y : ℝ} (hq : 0 ≤ q) (hu : q ≤ Q) (hr : |(-r)/16| ≤ 1)
    (hy : Arc.polynomial ((-r)/16) ≤ y) (hB : B Q * y^16 ≤ 1) :
    log (correction 24 q) ≤ r := by
  rw [log_le_iff_le_exp (correction_positive _ _)]
  refine (bias_upper hq hu 24).trans ?_
  rw [B_eq]
  have hb : 0 ≤ B Q := by rw [← B_eq]; exact (correction_positive _ _).le
  have he := Arc.exp_coefficient hr hy hb hB
  rwa [exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _),one_mul] at he

theorem sharper_bound {l v Y Q r y : ℝ} (hl : 0 ≤ l) (hv : 0 ≤ v)
    {cs qs : List ℝ} (he : ∀ x, log (cosh x) ≤ eval x 0 cs)
    (ho : ∀ x, eval (-x) 0 qs = -eval x 0 qs)
    (hp : ∀ {x}, 0 ≤ x → tanh x ≤ eval x 0 qs)
    (hu : predicted l v cs ≤ Y) (hq : predicted l v qs ≤ Q)
    (hr : |(-r)/16| ≤ 1) (hy : Arc.polynomial ((-r)/16) ≤ y)
    (hB : B Q * y^16 ≤ 1) :
    l*v - 48*Y - r ≤ sharper 24 l v := by
  have h₁ := (meanLog_bound l v he).trans hu
  have h₂ := log_bias_upper (bias_nonneg hl hv) ((bias_bound hl hv ho hp).trans hq) hr hy hB
  change _ ≤ l*v - 2*(24:ℕ)*meanLog 24 l v - log (correction 24 (meanBias 24 l v))
  push_cast
  linarith only [h₁,h₂]

end GaussianTilts.Paper.Balanced.Moments
