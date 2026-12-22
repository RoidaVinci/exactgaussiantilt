module

public import GaussianTilts.PoolOrbit

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Paper.Balanced.Wrapper

/-! The single-pair test uses the two endpoints before committing to a
whole block. Its denominator is positive on every valid pair. -/

namespace Plan
variable {p : Plan} {j : ℕ} {a T s t : ℝ} {U : Type*} [MeasurableSpace U]

def pairBill (a T s t : ℝ) :=
  T * filterConstant a 2 / 2 * (reward a T s - reward a T t)^2

def pairRate (a T s t : ℝ) := 2*pairBill a T s t/(s+t)

theorem pairRate_sym (a T s t : ℝ) : pairRate a T s t = pairRate a T t s := by
  rw [pairRate,pairRate,pairBill,pairBill,add_comm s t,sub_sq_comm]

theorem pairRate_valid (a : ℝ) (hT : 0 < T) (hs : 0 < s) (ht : 0 < t) :
    ValidTest (pairRate a T s t) := by
  have hc := filterConstant_pos a (by norm_num : (0:ℕ) < 2)
  have h₁ := (le_div_iff₀ hT).mp (reward_power a (by norm_num : (0:ℕ)<2) hT hs)
  have h₂ := (le_div_iff₀ hT).mp (reward_power a (by norm_num : (0:ℕ)<2) hT ht)
  have h : (reward a T s - reward a T t)^2 ≤ (reward a T s)^2 + (reward a T t)^2 := by
    nlinarith [mul_nonneg (reward_nn a T s) (reward_nn a T t)]
  unfold pairRate pairBill
  refine ⟨by positivity,(div_le_one (by positivity)).mpr ?_⟩
  nlinarith [mul_le_mul_of_nonneg_left h (mul_pos hT hc).le]

theorem pairRate_average (a T : ℝ) (hs : 0 < s) (ht : 0 < t) :
    (s*pairRate a T s t+t*pairRate a T t s)/2 = pairBill a T s t := by
  rw [pairRate_sym a T t s,← add_mul,pairRate,mul_div_cancel₀ _ (add_pos hs ht).ne']
  ring

def keep (p : Plan) (j : ℕ) (T s t : ℝ) : ℝ :=
  if j=0 then markFilter p.a T 0 1 s
  else if p.pair j then pairRate p.a T s t else 1

theorem keep_valid (p : Plan) (j : ℕ) (hT : 0 < T) (hs : 0 < s) (ht : 0 < t) :
    ValidTest (p.keep j T s t) := by
  unfold keep
  split
  · exact mark_valid one_pos hT hs le_rfl (reward_nn _ _ _)
  split
  · exact pairRate_valid _ hT hs ht
  · exact ⟨zero_le_one,le_rfl⟩

theorem keep_m (p : Plan) (j : ℕ) {T s t : U → ℝ}
    (hT : Measurable T) (hs : Measurable s) (ht : Measurable t) :
    Measurable (fun u => p.keep j (T u) (s u) (t u)) := by
  by_cases h : j=0
  · simp only [keep,h,ite_true,markFilter]
    exact ((hT.div hs).mul measurable_const).mul
      (((reward_m _ hT hs).sub measurable_const).pow_const _)
  by_cases ha : p.pair j
  · simp only [keep,h,ite_false,ha,ite_true,pairRate,pairBill]
    exact (measurable_const.mul (((hT.mul measurable_const).div_const _).mul
      (((reward_m _ hT hs).sub (reward_m _ hT ht)).pow_const _))).div (hs.add ht)
  · simp only [keep,h,ha,ite_false]
    exact measurable_const

namespace Valid

def first (hp : p.Valid) (j : ℕ) : p.Slot j := ⟨0,hp.size_pos j⟩

def partner (hp : p.Valid) : (j : ℕ) → p.Slot j
  | 0 => hp.first 0
  | j+1 => p.pairing j (.inr (hp.first j))

theorem distinct (hp : p.Valid) (j : ℕ) : hp.first (j+1) ≠ hp.partner (j+1) := by
  change p.pairing j (.inl (hp.first j)) ≠ p.pairing j (.inr (hp.first j))
  exact (p.pairing j).injective.ne (by simp)

def available (hp : p.Valid) (T : ℝ) (j : ℕ) (x : p.Scores j) :=
  x (hp.first j) * p.keep j T (x (hp.first j)) (x (hp.partner j))

def density (hp : p.Valid) (T : ℝ) (j : ℕ) := Sym.orbit (hp.available T j)

def proposed (_hp : p.Valid) (T : ℝ) (j : ℕ) (x : p.Scores j) :=
  T * Sym.orbit (p.gain T j) x

def finish (hp : p.Valid) (T : ℝ) (j : ℕ) (x : p.Scores j) :=
  hp.proposed T j x / (p.W j * hp.density T j x)

theorem available_m (hp : p.Valid) {T : U → ℝ} {s : U → p.Scores j}
    (hT : Measurable T) (hs : Measurable s) :
    Measurable (fun u => hp.available (T u) j (s u)) :=
  ((measurable_pi_apply _).comp hs).mul
    (p.keep_m j hT ((measurable_pi_apply _).comp hs) ((measurable_pi_apply _).comp hs))

theorem finish_m (hp : p.Valid) {T : U → ℝ} {s : U → p.Scores j}
    (hT : Measurable T) (hs : Measurable s) :
    Measurable (fun u => hp.finish (T u) j (s u)) := by
  have ha := Sym.orbit_m (g:=fun u => hp.available (T u) j) hs fun _ hx =>
    hp.available_m hT hx
  have hb := Sym.orbit_m (g:=fun u => p.gain (T u) j) hs fun _ hx => gain_m hT hx
  exact (hT.mul hb).div (measurable_const.mul ha)

theorem finish_invariant (hp : p.Valid) (T : ℝ) (x : p.Scores j)
    (σ : Equiv.Perm (p.Slot j)) :
    hp.finish T j (x ∘ σ) = hp.finish T j x := by
  unfold finish proposed density
  rw [Sym.orbit_invariant,Sym.orbit_invariant]

end Valid
end Plan

end GaussianTilts.Paper.Balanced.Wrapper
