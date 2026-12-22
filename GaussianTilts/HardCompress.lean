module

public import GaussianTilts.HardRotate

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Paper.Hard

open Transport

variable {m n : ℕ} {Ω : Type} [MeasurableSpace Ω]

theorem strip_general
    (R : E (m+1) → E (m+1) → E (m+1))
    (hmR : Measurable (Function.uncurry R))
    (hflip : ∀ q v w, ⟪R q v,w⟫ = ⟪v,R q w⟫)
    (hprobe : ∀ q u x, ⟪R q (join u x),q⟫ = x * ‖q‖)
    {F : Ω × E (m+1) → ℝ≥0∞} (h : Reads (n+1) F) :
    ∃ (q : Ω → E (m+1)), Measurable q ∧
      Reads n (fun t : (Ω × ℝ) × E m => F (t.1.1,R (q t.1.1) (join t.2 t.1.2))) := by
  obtain ⟨q,G,hq,hG,hF⟩ := h
  let a := fun t : Ω × ℝ => (t.1,t.2 * ‖q t.1‖)
  let T := fun t : (Ω × ℝ) × E m => R (q t.1.1) (join t.2 t.1.2)
  let v := fun t : (Ω × ℝ) × E (m+1) => R (q t.1.1) t.2
  have hv : Measurable v :=
    hmR.comp ((hq.comp measurable_fst.fst).prodMk measurable_snd)
  have ha : Measurable a := measurable_fst.prodMk (measurable_snd.mul
    (hq.comp measurable_fst).norm)
  have hm : Measurable (fun t => v t 0) :=
    (PiLp.continuous_apply 2 (fun _ : Fin (m+1) => ℝ) 0).measurable.comp hv
  have hh := hG.affine a ha T (rest ∘ v) (fun t => t.1.2 * v t 0)
    (rest_continuous.measurable.comp hv) (measurable_fst.snd.mul hm)
    (fun t u w => (hflip (q t.1) (join u t.2) w).trans
       (inner_join u t.2 (R (q t.1) w)))
  refine ⟨q,hq,?_⟩
  have eq : (fun t : (Ω × ℝ) × E m => F (t.1.1,R (q t.1.1) (join t.2 t.1.2))) =
      (fun t : (Ω × ℝ) × E m => G (a t.1,T t)) := by
    funext t
    exact (hF t.1.1 (T t)).trans (congrArg (fun x => G ((t.1.1,x),T t))
      (hprobe (q t.1.1) t.2 t.1.2))
  rw [eq]
  exact hh

theorem strip {F : Ω × E (m+1) → ℝ≥0∞} (h : Reads (n+1) F) :
    ∃ (q : Ω → E (m+1)), Measurable q ∧
      Reads n (fun t : (Ω × ℝ) × E m => F (t.1.1,turn (q t.1.1) (join t.2 t.1.2))) := by
  exact strip_general (fun q v => turn q v) turn_measurable turn_flip probe_turn h

/-- Under arbitrary nonnegative radial weighting, even an adaptive
experiment of length n can be reduced to n ordinary coordinates.
Crucially the same b works simultaneously for every radial weight. -/
theorem Reads.compress {F : Ω × E (m+n) → ℝ≥0∞}
    (h : Reads n F) (hF : ∀ t, F t ≤ 1) :
    ∃ b : Ω × E n → ℝ≥0∞, Measurable b ∧ (∀ t, b t ≤ 1) ∧
      ∀ (t : Ω) (w : ℝ → ℝ≥0∞), Measurable w →
        (∫⁻ v, F (t,v) * w (‖v‖^2)) =
        ∫⁻ u : E n, ∫⁻ v : E m, b (t,u) * w (‖u‖^2 + ‖v‖^2) := by
  induction n generalizing Ω with
  | zero =>
    obtain ⟨b,hb,he⟩ := h
    refine ⟨b ∘ Prod.fst, hb.comp measurable_fst, fun t => ?_, fun t w hw => ?_⟩
    · exact (he t.1 0).symm.trans_le (hF (t.1,0))
    · rw [volume_euclideanSpace_eq_dirac (Fin 0)]
      rw [lintegral_dirac]
      simp [he]
  | succ n ih =>
    obtain ⟨q,_,hh⟩ := strip (m := m+n) h
    obtain ⟨B,hB,hB₁,hcomp⟩ := ih hh (fun _ => hF _)
    let b := fun t : Ω × E (n+1) => B ((t.1,t.2 0),rest t.2)
    have hb : Measurable b := hB.comp ((measurable_fst.prodMk
      ((PiLp.continuous_apply 2 (fun _ : Fin (n+1) => ℝ) 0).measurable.comp
        measurable_snd)).prodMk (rest_continuous.measurable.comp measurable_snd))
    refine ⟨b,hb,fun _ => hB₁ _,?_⟩
    intro t w hw
    have h₁ : Measurable (fun v => F (t,v) * w (‖v‖^2)) :=
      (h.measurable.comp (measurable_const.prodMk measurable_id)).mul
        (hw.comp (measurable_id.norm.pow_const 2))
    have h₂ : Measurable (fun z : E (n+1) × E m =>
        b (t,z.1) * w (‖z.1‖^2 + ‖z.2‖^2)) :=
      (hb.comp (measurable_const.prodMk measurable_fst)).mul
        (hw.comp ((measurable_fst.norm.pow_const 2).add (measurable_snd.norm.pow_const 2)))
    refine (volume_turn (q t) h₁).trans (Eq.trans ?_ (volume_join h₂.lintegral_prod_right').symm)
    refine lintegral_congr fun x => ?_
    have he := hcomp (t,x) (fun s => w (x^2+s)) (hw.comp (measurable_const.add measurable_id))
    simpa only [LinearIsometryEquiv.norm_map,norm_join,b,join_zero,rest_join,add_assoc] using he

end GaussianTilts.Paper.Hard
