module

public import GaussianTilts.PilotRelaxation

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Joint

open Pilot Transport

variable {d : ℕ} {L a : ℝ} {f u v : Space d → ℝ} {k : ℕ}

/-- The unnormalized stationary measure of the proximal walk is
γ + exp(logZ f - a) π. The path starts from γ. -/
structure Good (f : Space d → ℝ) (L a : ℝ) (k : ℕ) : Prop where
  lip : 1 ≤ L
  obs : IsObserved (L^2) 0 f
  close : |logZ f - a| ≤ 1
  length : 2 * mixTime L 1 * log 8 ≤ k

def combine (f : Space d → ℝ) (a c : ℝ) (v : Space d → ℝ) (x : Space d) :=
  c - label f a x * (c - v x)

def transition (f : Space d → ℝ) (L a : ℝ) (k : ℕ) (c : ℝ) (v : Space d → ℝ) :=
  walk f L a (combine f a c v) k

def start (f : Space d → ℝ) (L a : ℝ) (k : ℕ) (v : Space d → ℝ) :=
  (∫ x, transition f L a k 0 v x ∂gaussian d) / labelProbability f L a k

def visit (f : Space d → ℝ) (L a : ℝ) (k : ℕ) (v : Space d → ℝ) :=
  transition f L a k (start f L a k v) v

theorem combine_alt (f : Space d → ℝ) (a c : ℝ) (v : Space d → ℝ) (x : Space d) :
    combine f a c v x = label f a x * v x + (1 - label f a x)*c := by
  unfold combine
  ring

theorem combine_bm (hf : Measurable f) (a c : ℝ) (hv : BM v) : BM (combine f a c v) :=
  (bm_const c).sub ((label_bm hf a).mul ((bm_const c).sub hv))

theorem step_mul (f : Space d → ℝ) (L a c : ℝ) (v : Space d → ℝ) :
    step f L a (fun x => c*v x) = (fun x => c*step f L a v x) := by
  funext x
  simp only [Pilot.step,noise,posterior,integral_const_mul]

theorem walk_mul (f : Space d → ℝ) (L a c : ℝ) (v : Space d → ℝ) (k : ℕ) :
    walk f L a (fun x => c*v x) k = (fun x => c*walk f L a v k x) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [walk_succ,ih,step_mul,walk_succ]

theorem walk_sub (hL : 1 ≤ L) (hf : IsObserved (L^2) 0 f) (a : ℝ)
    (hu : BM u) (hv : BM v) (k : ℕ) :
    walk f L a (fun x => u x - v x) k =
      fun x => walk f L a u k x - walk f L a v k x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [walk_succ,ih,step_sub hL hf a (hu.walk hL hf a k) (hv.walk hL hf a k),
      walk_succ,walk_succ]

theorem walk_mono (hL : 1 ≤ L) (hf : IsObserved (L^2) 0 f) (a : ℝ)
    (hu : BM u) (hv : BM v) (h : ∀ x, u x ≤ v x) (k : ℕ) :
    ∀ x, walk f L a u k x ≤ walk f L a v k x := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [walk_succ,walk_succ]
    intro x
    have h₁ := hu.walk hL hf a k
    have h₂ := hv.walk hL hf a k
    refine integral_mono (((h₁.posterior hL hf a).comp
      (by unfold observation; fun_prop)).int _) (((h₂.posterior hL hf a).comp
      (by unfold observation; fun_prop)).int _) (fun z => ?_)
    have := (potential_observed hL hf a (observation L x z)).probability
    exact integral_mono ((h₁.comp (by unfold Pilot.residual; fun_prop)).int _)
      ((h₂.comp (by unfold Pilot.residual; fun_prop)).int _) (fun _ => ih _)

namespace Good

theorem transition_bm (h : Good f L a k) (c : ℝ) (hv : BM v) : BM (transition f L a k c v) :=
  (combine_bm h.obs.1 a c hv).walk h.lip h.obs a k

theorem visit_bm (h : Good f L a k) (hv : BM v) : BM (visit f L a k v) :=
  h.transition_bm _ hv

theorem combine_average (h : Good f L a k) (c : ℝ) (hv : BM v) :
    (∫ x, combine f a c v x ∂prior f a) =
      c + exp (logZ f - a) * ∫ x, v x ∂target f := by
  have := h.obs.probability
  have he (x : Space d) : weight f a x * combine f a c v x =
      weight f a x * v x - (v x - c) := by
    have ht : weight f a x * (1 - label f a x) = 1 := by
      rw [Pilot.weight,exp_soft,label,fraction_compl,mul_one_div,div_self (by positivity)]
    rw [combine_alt]
    linear_combination (c-v x) * ht
  rw [prior_integral h.obs]
  simp_rw [he]
  rw [integral_sub (hv.int_mul (weight_integrable h.obs a))
    ((hv.sub (bm_const c)).int _), ← prior_integral h.obs,
    integral_sub (hv.int _) (integrable_const _),prior,nu_integral (hv.int _) (hv.int _)]
  simp
  ring

end Good

end GaussianTilts.Joint
