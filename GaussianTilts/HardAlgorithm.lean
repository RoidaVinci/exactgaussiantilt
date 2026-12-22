module

public import GaussianTilts.HardRead
public import GaussianTilts.PaperSimulation

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Paper.Hard

variable {m d n k : ℕ} {Ω U : Type} [MeasurableSpace Ω] [MeasurableSpace U]

theorem Reads.pre {F : Ω × E m → ℝ≥0∞} (h : Reads n F) {a : U → Ω} (ha : Measurable a) :
    Reads n (fun t : U × E m => F (a t.1,t.2)) :=
  h.modify _ ha Prod.snd measurable_snd

/-- An oracle that evaluates any known measurable transform of a single
linear observation of the hidden vector. -/
structure Sensor (m d : ℕ) where
  direction : E d → E m
  reply : E d × ℝ → ℝ
  direction_m : Measurable direction
  reply_m : Measurable reply

namespace Sensor

variable (S : Sensor m d) (P : Sampler d)

def read (v : E m) (x : E d) := S.reply (x,⟪v,S.direction x⟫)

def update (n : ℕ) (s : State × ℝ) : State :=
  (s.1.1,Function.update s.1.2 n (S.reply (P.point n s.1,s.2)))

theorem update_m (n : ℕ) : Measurable (S.update P n) := by
  refine measurable_fst.fst.prodMk (Measurable.of_eval fun i => ?_)
  by_cases hi : i = n
  · subst i
    simp only [Function.update_self]
    exact S.reply_m.comp (((P.measurable_point n).comp measurable_fst).prodMk measurable_snd)
  · simp only [Function.update_of_ne hi]
    exact (measurable_pi_apply _).comp measurable_fst.snd

theorem history (n : ℕ) {F : State × E m → ℝ≥0∞} (h : Reads k F) :
    Reads (k+n) (fun t : ℝ × E m => F (P.state (S.read t.2) t.1 n,t.2)) := by
  induction n generalizing k F with
  | zero =>
    exact h.pre (a := fun t : ℝ => (t,0)) (measurable_id.prodMk measurable_const)
  | succ n ih =>
    let G := fun t : State × E m =>
      F ((t.1.1,Function.update t.1.2 n (S.read t.2 (P.point n t.1))),t.2)
    have hh : Reads (k+1) G :=
      ⟨S.direction ∘ P.point n,_, S.direction_m.comp (P.measurable_point n),
        h.pre (S.update_m P n),fun _ _ => rfl⟩
    rw [show k+(n+1) = k+1+n by omega]
    exact ih hh

def observed (n : ℕ) (E₀ : Set (E d)) (t : ℝ × E m) : ℝ≥0∞ :=
  E₀.indicator 1 (P.reportAt (t.1,n,P.hist (S.read t.2) t.1 n))

theorem observed_reads (n : ℕ) {E₀ : Set (E d)} (hE : MeasurableSet E₀) :
    Reads n (S.observed P n E₀) := by
  let b : State → ℝ≥0∞ := fun s => E₀.indicator 1 (P.reportAt (s.1,n,s.2))
  have hb : Measurable b := (measurable_const.indicator hE).comp
    (P.measurable_reportAt.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd)))
  have h := S.history P n (k := 0) (F := fun t => b t.1) ⟨b,hb,fun _ _ => rfl⟩
  rw [zero_add] at h
  exact h

theorem observed_le (n : ℕ) (E₀ : Set (E d)) (t : ℝ × E m) :
    S.observed P n E₀ t ≤ 1 := by
  simp only [observed,Set.indicator,Pi.one_apply]
  split <;> simp

theorem final_report {f : E d → ℝ} {t : ℝ} (ht : P.Terminates f t) (hc : P.count f t ≤ n) :
    P.reportAt (t,n,P.hist f t n) = P.out f t := by
  have hh : Program.Agrees f (P.probe f t) (P.count f t) (P.hist f t n) := by
    intro i hi
    rw [P.hist_eq,ite_eq_left (hi.trans_le hc)]
  rw [Policy.reportAt,(Policy.firstEnd_eq ht hc hh).2]
  exact congrArg (fun h => P.report (P.count f t) (t,h)) (Policy.truncate_eq hh le_rfl)

theorem observed_law {A : Algorithm (E d) (E d)} (hc : A.Capped n)
    {E₀ : Set (E d)} (hE : MeasurableSet E₀) {v : E m} {r : ℝ} {b : ℝ≥0∞}
    {good : Measure (E d) → Prop} (h : A.Solves (S.read v) r b good) :
    ∃ ν : Measure (E d), IsProbabilityMeasure ν ∧ good ν ∧
      (∫⁻ t, S.observed A.policy n E₀ (t,v) ∂seedLaw) = ν E₀ := by
  obtain ⟨y,N,hy,_,ht,hg,_⟩ := h
  have hμ := Program.decode_law A.μ
  refine ⟨A.μ.map y, (Measure.isProbabilityMeasure_map_iff hy.aemeasurable).mpr
    inferInstance, hg, ?_⟩
  have hi : Measurable (E₀.indicator (1 : E d → ℝ≥0∞)) := measurable_const.indicator hE
  rw [← lintegral_indicator_one hE,lintegral_map hi hy]
  refine Eq.trans ?_ (hμ.lintegral_comp (hi.comp hy))
  refine lintegral_congr_ae ?_
  filter_upwards [hμ.quasiMeasurePreserving.ae ht] with t he
  obtain ⟨h₁,h₂,h₃⟩ := he.policy
  have ha := h₃.trans_le (hc.ends_le he)
  unfold observed
  simp only [final_report A.policy h₁ ha, h₂]

end Sensor

end GaussianTilts.Paper.Hard
