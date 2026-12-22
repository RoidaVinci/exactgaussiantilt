module

public import GaussianTilts.LatencyMass

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Latency

open Paper (E Search Lip Corrector Correction)
open Paper.Search (H base seed q)
open Bounded

namespace Assemble
variable {d K : ℕ} {S : Search d} {f : E d → ℝ} {L B a c η C : ℝ}
    {A : Corrector d} {D : S.Law f L B a c K}

def reserve (B L : ℝ) := exp (B*(max 1 L)^2) + 5
theorem reserve_pos (B L : ℝ) : 0 < reserve B L := by unfold reserve; positivity
theorem reserve_eq (B L : ℝ) :
    ENNReal.ofReal (reserve B L) = xp (B*(max 1 L)^2) + 5 := by
  rw [reserve,ENNReal.ofReal_add (exp_pos _).le (by norm_num),ENNReal.ofReal_ofNat]
  rfl

abbrev law (d : ℕ) (L B : ℝ) :=
  Attempt.mix (exp (B*(max 1 L)^2)) (Low.law d) High.law

def trial (L B : ℝ) (S : Search d) (A : Corrector d) :=
  (Low.trial d L B).either (High.trial S A)

def record (R : Correction A D η C) (hL : 0 ≤ L) (hf : Lip L f) :=
  (Low.record hL hf B).join (High.record R)

theorem executes (R : Correction A D η C) (hL : 0 ≤ L) (hf : Lip L f) :
    (record R hL hf).executes (trial L B S A) (law d L B) f :=
  (Low.executes hL hf B).join (High.executes R hL hf) _

theorem accepted (R : Correction A D η C) (hL : 0 ≤ L) (hf : Lip L f)
    {T : Set (E d)} (hT : MeasurableSet T) :
    ENNReal.ofReal (reserve B L) * law d L B ((record R hL hf).event T) =
      PairMass.total f * GaussianTilts.target f T := by
  rw [reserve_eq,record,law,xp,Attempt.joined_event _ _ _ _ _ hT]
  rw [High.accepted R hL hf hT,← PairMass.marginal ((Paper.lip_iff hL).mp hf) hT]
  refine (congrArg (· + _) (Low.accepted hL hf B hT)).trans ?_
  rw [add_comm,inter_comm (Search.high L B f),inter_comm (Search.high L B f)ᶜ]
  exact lintegral_inter_add_sdiff _ _ (high_m hL hf B)

theorem mass (R : Correction A D η C) (hL : 0 ≤ L) (hf : Lip L f) :
    ENNReal.ofReal (reserve B L) * law d L B (record R hL hf).ok = PairMass.total f := by
  have := ((Paper.lip_iff hL).mp hf).probability
  have he := accepted R hL hf MeasurableSet.univ
  rwa [Attempt.event,preimage_univ,inter_univ,measure_univ,mul_one] at he

theorem enough (R : Correction A D η C) (hL : 0 ≤ L) (hf : Lip L f) :
    1 ≤ ENNReal.ofReal (reserve B L) * law d L B (record R hL hf).ok := by
  rw [mass R hL hf]
  exact PairMass.total_ge ((Paper.lip_iff hL).mp hf)

theorem exact_law (R : Correction A D η C) (hL : 0 ≤ L) (hf : Lip L f) :
    ((law d L B).restrict (record R hL hf).ok).map (record R hL hf).out =
      law d L B (record R hL hf).ok • GaussianTilts.target f := by
  ext T hT
  rw [Measure.map_apply (record R hL hf).my hT,
    Measure.restrict_apply ((record R hL hf).my hT),inter_comm,smul_apply,smul_eq_mul]
  apply (ENNReal.mul_right_inj (ENNReal.ofReal_pos.mpr (reserve_pos B L)).ne'
    ENNReal.ofReal_ne_top).mp
  rw [← mul_assoc _ (law d L B (record R hL hf).ok),mass R hL hf]
  exact accepted R hL hf hT

theorem boundM (L C : ℝ) (hC : 0 < C) :
    4 + xp (C*(max 1 L)^2) ≤ xp ((C+4)*(max 1 L)^2) := by
  let s := (max 1 L)^2
  have hs : 1 ≤ s := square_ge L
  have h : 1 ≤ xp (C*s) := xp_one (mul_nonneg hC.le (zero_le_one.trans hs))
  have hx : 5 ≤ xp 4 := by
    have he : (5:ℝ) ≤ exp 4 := by linarith [add_one_le_exp 4]
    simpa [xp] using ENNReal.ofReal_le_ofReal he
  calc
    _ ≤ 4*xp (C*s) + xp (C*s) := add_le_add_left (le_mul_of_one_le_right zero_le h) _
    _ = 5*xp (C*s) := by ring
    _ ≤ xp 4*xp (C*s) := mul_le_mul' hx le_rfl
    _ ≤ _ := by rw [xp_mul]; exact xp_mono (show 4 + C*s ≤ (C+4)*s by linarith)

theorem cost (R : Correction A D η C) (hL : 0 ≤ L) (hf : Lip L f)
    (hC : 0 < C) {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1)
    (hc : 2*u ≤ c) (hv : 2*u ≤ η/(max 1 L)^2) :
    (record R hL hf).cost (law d L B) u ≤ xp ((C+4)*(max 1 L)^2) := by
  refine Attempt.joined_cost ?_ ((High.cost R hL hf hu hc hv).trans (boundM L C hC)) _
  rw [Low.cost]
  exact xp_mono (by nlinarith [square_ge L])

end Assemble

end GaussianTilts.Latency
