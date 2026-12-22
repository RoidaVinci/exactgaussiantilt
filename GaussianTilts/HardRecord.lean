module

public import GaussianTilts.HardChallenge
public import GaussianTilts.PaperSeedObservation

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set Metric
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Paper.Hard

open Transport

variable {d m n : ℕ}

theorem terminal {A : Algorithm (E d) (E d)} (hc : A.Capped n) (f : E d → ℝ)
    (x : A.Ω) : A.EndsAt f x (Seed.output A f x) (Seed.count A f x) := by
  classical
  let p := (Seed.routine A).raw
  have hr : Seed.returns A f x n := by
    obtain ⟨y,hy⟩ := hc x (fun j => p.history f n x j.val)
    refine ⟨(n,y),?_⟩
    change Sum.inr (n,y) = Sum.elim Sum.inl (fun v => Sum.inr (n,v))
      (A.action n (x,fun j => p.history f n x j.val))
    rw [hy]
    rfl
  have he : Seed.returns A f x (Seed.count A f x) :=
    (Nat.find_spec (Seed.end_exists A f x)).resolve_right (not_not_intro ⟨n,hr⟩)
  obtain ⟨⟨k,y⟩,hy⟩ := he
  have he' : (k,y) = (Seed.count A f x,Seed.output A f x) := by
    unfold Seed.output
    rw [← hy]
    change (k,y) = (Seed.count A f x,y)
    change Sum.inr (k,y) = Sum.elim Sum.inl (fun w => Sum.inr (Seed.count A f x,w))
      (A.action (Seed.count A f x) (x,fun j => p.history f (Seed.count A f x) x j.val)) at hy
    cases h : A.action (Seed.count A f x) (x,fun j => p.history f (Seed.count A f x) x j.val) with
    | inl u => rw [h] at hy; contradiction
    | inr u =>
      rw [h] at hy
      exact Prod.ext (Prod.mk.inj (Sum.inr.inj hy)).1 rfl
  apply Seed.ends_of_checked
  refine ⟨fun i hi => ?_,he' ▸ hy.symm⟩
  cases h : (Seed.routine A).raw.view f i x with
  | inl q => exact ⟨q,rfl⟩
  | inr w =>
    exact (Nat.find_min (Seed.end_exists A f x) hi (Or.inl ⟨w,h.symm⟩)).elim

theorem terminal_law {A : Algorithm (E d) (E d)} (hc : A.Capped n)
    {S : Sensor m d} {v : E m} (hf : Measurable (S.read v))
    {E₀ : Set (E d)} (hE : MeasurableSet E₀) :
    ∃ (y : A.Ω → E d) (N : A.Ω → ℕ), Measurable y ∧ Measurable N ∧
      (∀ᵐ t ∂A.μ, A.EndsAt (S.read v) t (y t) (N t)) ∧
      realPart (average (S.observed A.policy n E₀)) v = (A.μ.map y).real E₀ := by
  let y := Seed.output A (S.read v)
  let N := Seed.count A (S.read v)
  have hy := Seed.output_measurable A hf
  have hN := Seed.count_measurable A hf
  have he : ∀ᵐ t ∂A.μ, A.EndsAt (S.read v) t (y t) (N t) :=
    Eventually.of_forall (terminal hc _)
  have h : A.Solves (S.read v) 1 ⊤ (fun μ => μ = A.μ.map y) :=
    ⟨y,N,hy,hN,he,rfl,le_top⟩
  obtain ⟨μ,_,rfl',hμ⟩ := S.observed_law hc hE h
  exact ⟨y,N,hy,hN,he,congrArg ENNReal.toReal (hμ.trans (congrArg (· E₀) rfl'))⟩

theorem padded (h : d ≤ m) :
    ∃ (embed : E d → E m) (project : E m → E d), Measurable project ∧
      (∀ v, ‖embed v‖^2 = ‖v‖^2) ∧ (∀ v w, ⟪embed v,w⟫ = ⟪v,project w⟫) := by
  induction h with
  | refl => exact ⟨id,id,measurable_id,fun _ => rfl,fun _ _ => rfl⟩
  | step _ ih =>
    obtain ⟨e,p,hp,hn,he⟩ := ih
    exact ⟨fun v => join (e v) 0,p ∘ rest,hp.comp rest_continuous.measurable,
      fun v => by simp [norm_join,hn],fun v w => by simp [inner_join,he]⟩

theorem sensors (h : d ≤ m) :
    ∃ (S : Sensor d (m+1)) (e : E d → E m), (∀ x, ‖e x‖^2 = ‖x‖^2) ∧
      ∀ v, S.read v = family (e v) := by
  obtain ⟨e,p,hp,hn,he⟩ := padded h
  let S : Sensor d (m+1) := {
    direction := p ∘ rest
    reply := fun t => log (1+tanh (t.1 0)/16+amplitude*exp (-beta*(t.2-offset)^2))
    direction_m := hp.comp rest_continuous.measurable
    reply_m := by
      have hm : Measurable (fun t : E (m+1) × ℝ => t.1 0) :=
        (PiLp.continuous_apply 2 (fun _ : Fin (m+1) => ℝ) 0).measurable.comp measurable_fst
      simp_rw [Real.tanh_eq]
      fun_prop }
  refine ⟨S,e,hn,fun v => ?_⟩
  funext x
  unfold family
  rw [he]
  rfl

theorem event_m (m : ℕ) : MeasurableSet (event m) :=
  measurableSet_lt measurable_const
    (PiLp.continuous_apply 2 (fun _ : Fin (m+1) => ℝ) 0).measurable

end GaussianTilts.Paper.Hard
