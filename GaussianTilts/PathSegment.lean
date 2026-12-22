module

public import GaussianTilts.StepPilot
public import GaussianTilts.LocalInterface
public import GaussianTilts.GaussianBasics

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section

namespace GaussianTilts.Path

/-! Gaussian path segment and the two translated oracle families. -/

variable {d : ℕ} {B s h n ξ : ℝ} {f f₀ : Space d → ℝ}

structure Segment (B s h n : ℝ) : Prop where
  budget : 1 ≤ B
  start : 0 ≤ s
  pos : 0 < h
  stop : s+h ≤ B
  order : 1 ≤ n
  size : h ≤ 1/n

def move (B h : ℝ) (x w : Space d) := x + √(h/B) • w
def shift (B s : ℝ) (x v : Space d) := x + √(1-s/B) • v
def tail (f : Space d → ℝ) (B s : ℝ) (x v : Space d) := f (shift B s x v)
def F (f : Space d → ℝ) (B s : ℝ) (x : Space d) := logZ (tail f B s x)
def l (f : Space d → ℝ) (B s h : ℝ) (x w v : Space d) :=
  tail f B (s+h) (move B h x w) v
def g (f : Space d → ℝ) (B s h : ℝ) (x w : Space d) :=
  F f B (s+h) (move B h x w) - F f B s x
def terminal (f : Space d → ℝ) (B h : ℝ) (x w : Space d) (_ : Unit) :=
  f (move B h x w)

section Measurability
variable {X : Type*} [MeasurableSpace X] {x y : X → Space d}

@[fun_prop] theorem move_m (B h : ℝ) (hx : Measurable x) (hy : Measurable y) :
    Measurable (fun t => move B h (x t) (y t)) := by unfold move; fun_prop

@[fun_prop] theorem shift_m (B s : ℝ) (hx : Measurable x) (hy : Measurable y) :
    Measurable (fun t => shift B s (x t) (y t)) := by unfold shift; fun_prop

@[fun_prop] theorem tail_m (hf : Measurable f) (B s : ℝ)
    (hx : Measurable x) (hy : Measurable y) :
    Measurable (fun t => tail f B s (x t) (y t)) := hf.comp (shift_m B s hx hy)

theorem tail_joint (hf : Measurable f) (B s : ℝ) :
    Measurable (Function.uncurry (tail f B s)) :=
  tail_m hf _ _ measurable_fst measurable_snd

@[fun_prop] theorem F_m (hf : Measurable f) (B s : ℝ) : Measurable (F f B s) :=
  (tail_joint hf B s).exp.stronglyMeasurable.integral_prod_right'.measurable.log

theorem l_joint (hf : Measurable f) (B s h : ℝ) :
    Measurable (fun z : Space d × Space d × Space d => l f B s h z.1 z.2.1 z.2.2) :=
  tail_m hf _ _ (move_m _ _ measurable_fst measurable_snd.fst) measurable_snd.snd

theorem g_joint (hf : Measurable f) (B s h : ℝ) :
    Measurable (Function.uncurry (g f B s h)) :=
  ((F_m hf _ _).comp (move_m _ _ measurable_fst measurable_snd)).sub
    ((F_m hf _ _).comp measurable_fst)

end Measurability

theorem F_zero (f : Space d → ℝ) (B : ℝ) : F f B 0 0 = logZ f := by
  simp [F, tail, shift, logZ]

theorem F_final (f : Space d → ℝ) (hB : 0 < B) (x : Space d) : F f B B x = f x := by
  simp [F, tail, shift, logZ, div_self hB.ne']

theorem tail_input (hB : 0 < B) (_hs : s ≤ B) (hf : IsInput (√B) f)
    (x : Space d) : IsInput (√(B-s)) (tail f B s x) := by
  apply LipschitzWith.of_dist_le_mul
  intro u v
  have h := LipschitzWith.dist_le_mul hf (shift B s x u) (shift B s x v)
  rw [Real.coe_toNNReal _ (Real.sqrt_nonneg _), shift, shift, dist_eq_norm (x + √(1-s/B) • u) _,
    add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), ← mul_assoc, ← Real.sqrt_mul hB.le,
    show B*(1-s/B) = B-s from by field_simp] at h
  rw [Real.coe_toNNReal _ (Real.sqrt_nonneg _), dist_eq_norm u v]
  exact h

theorem tail_observed (hB : 0 < B) (hs : s ≤ B) (hf : IsObserved B ξ f)
    (x : Space d) : IsObserved (B-s) ξ (tail f B s x) := by
  obtain ⟨hm,f₀,h₀,he⟩ := hf
  exact ⟨tail_m hm _ _ measurable_const measurable_id, tail f₀ B s x,
    tail_input hB hs h₀ x, fun v => he _⟩

theorem tail_F_close (hB : 0 < B) (hs : s ≤ B) (hf : IsObserved B ξ f)
    (h₀ : IsInput (√B) f₀) (he : ∀ x, |f x - f₀ x| ≤ ξ) (x : Space d) :
    |F f B s x - F f₀ B s x| ≤ ξ :=
  Local.energy_close (tail_observed hB hs hf x).integrable_exp
    (tail_input hB hs h₀ x).integrable_exp (fun _ => he _)

namespace Segment

variable (H : Segment B s h n)
include H

theorem bpos : 0 < B := zero_lt_one.trans_le H.budget
theorem npos : 0 < n := zero_lt_one.trans_le H.order
theorem remaining : s < B := (lt_add_of_pos_right _ H.pos).trans_le H.stop

theorem move_dist (x w z : Space d) :
    √B * dist (move B h x w) (move B h x z) ≤ √(1/n) * dist w z := by
  rw [move, move, dist_eq_norm, add_sub_add_left_eq_sub, ← smul_sub, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), ← mul_assoc,
    ← Real.sqrt_mul H.bpos.le, mul_div_cancel₀ _ H.bpos.ne', dist_eq_norm]
  exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt H.size) (norm_nonneg _)

theorem before (hf : IsObserved B ξ f) (x : Space d) : IsObserved (B-s) ξ (tail f B s x) :=
  tail_observed H.bpos H.remaining.le hf x

theorem after (hf : IsObserved B ξ f) (x w : Space d) :
    IsObserved (B-s-h) ξ (l f B s h x w) := by
  rw [sub_sub]
  exact tail_observed H.bpos H.stop hf (move B h x w)

theorem latent_input (hf : IsInput (√B) f) (x v : Space d) :
    IsInput (√(1/n)) (fun w => l f B s h x w v) := by
  apply LipschitzWith.of_dist_le_mul
  intro w z
  refine (LipschitzWith.dist_le_mul hf _ _).trans ?_
  rw [Real.coe_toNNReal _ (Real.sqrt_nonneg _),Real.coe_toNNReal _ (Real.sqrt_nonneg _)]
  unfold shift
  rw [dist_eq_norm, add_sub_add_right_eq_sub, ← dist_eq_norm]
  exact H.move_dist _ _ _

theorem increment_input (hf : IsInput (√B) f) (x : Space d) :
    IsInput (√(1/n)) (g f B s h x) := by
  apply LipschitzWith.of_dist_le_mul
  intro w z
  rw [g,g,Real.dist_eq,sub_sub_sub_cancel_right]
  exact Local.energy_close (tail_input H.bpos H.stop hf _).integrable_exp
    (tail_input H.bpos H.stop hf _).integrable_exp (fun v => by
      simpa only [Real.dist_eq,l] using (LipschitzWith.dist_le_mul (H.latent_input hf x v) w z))

omit H in
private theorem pair_change {a b c d : ℝ} (hu : |a-c| ≤ ξ) (hv : |b-d| ≤ ξ) :
    |a-b-(c-d)| ≤ 2*ξ := by
  rw [show a-b-(c-d) = (a-c)-(b-d) by ring, two_mul]
  exact (abs_sub _ _).trans (add_le_add hu hv)

theorem increment_observed (hf : IsObserved B ξ f) (x : Space d) :
    IsObserved (1/n) (2*ξ) (g f B s h x) := by
  obtain ⟨hm,f₀,h₀,he⟩ := hf
  have h' : IsObserved B ξ f := ⟨hm,f₀,h₀,he⟩
  have hmg : Measurable (g f B s h x) := by
    unfold g
    fun_prop
  refine ⟨hmg,
    g f₀ B s h x,H.increment_input h₀ x,fun w => ?_⟩
  have h₁ := tail_F_close (s := s) (f := f) (f₀ := f₀) H.bpos H.remaining.le h' h₀ he x
  have h₂ := tail_F_close (s := s+h) (f := f) (f₀ := f₀) H.bpos H.stop h' h₀ he (move B h x w)
  unfold g
  exact pair_change (ξ := ξ) h₂ h₁

theorem regular (hf : IsObserved B ξ f) (x : Space d) :
    ∃ l₀, Local.Regular (gaussian d) (l f B s h x) l₀ (1/√n) ξ := by
  obtain ⟨hm,f₀,h₀,he⟩ := hf
  have h' : IsObserved B ξ f := ⟨hm,f₀,h₀,he⟩
  have hn := H.npos
  refine ⟨l f₀ B s h x,by positivity,(div_le_one (by positivity : 0 < √n)).mpr ?_,
    (abs_nonneg _).trans (he 0), (l_joint hm B s h).comp ((measurable_const (a := x)).prodMk measurable_id),
    (l_joint h₀.measurable B s h).comp ((measurable_const (a := x)).prodMk measurable_id),
    fun v => ?_,fun _ _ => he _,fun u => (H.after h' x u).integrable_exp⟩
  · simpa using Real.sqrt_le_sqrt H.order
  · simpa only [Real.sqrt_div zero_le_one,Real.sqrt_one] using H.latent_input h₀ x v

end Segment
end GaussianTilts.Path
