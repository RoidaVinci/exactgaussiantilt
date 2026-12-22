module
public import GaussianTilts.BalancedRebuild

@[expose] public section

/-! Refreshing a balanced pattern and exchanging the chosen velocity preserve the complete ordinary scene, even when inspected by a later gate. -/

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal BigOperators
noncomputable section
namespace GaussianTilts.Paper.Balanced.Wrapper

open Arc

variable {d : ℕ} {f : E d → ℝ}

abbrev Pattern (i : ℕ) := Word (halfCount fast i)
abbrev Raw (d i : ℕ) := Seed d (halfCount fast i)
abbrev Marked (d i : ℕ) := Forward d × Raw d i × Pattern i

abbrev markedLaw (d i : ℕ) := (forwardLaw d).prod
  ((seed d (halfCount fast i)).prod (fair (Pattern i)))

def mark (i : ℕ) (t : Forward d) (p : Raw d i × Pattern i) :
    Pool d × Draw d (halfCount fast i) :=
  let b := rebuild t.1 (theta t.2 i) p.2 p.1
  (b.1,p.2,b.2)

theorem mark_fixed (i : ℕ) (a : Fin 16) (θ : ℝ) :
    Measurable (Function.uncurry (rebuild (n := halfCount fast i) (d := d) a θ)) :=
  measurable_from_prod_countable_right (fun ε =>
    (rebuild_law (d := d) (halfCount_pos fast i) a θ ε).measurable)

theorem mark_law (i : ℕ) (t : Forward d) :
    MeasurePreserving (mark i t)
      ((seed d (halfCount fast i)).prod (fair (Pattern i)))
      ((poolLaw d).prod (drawLaw d (halfCount fast i))) := by
  have h := Fiber.lift (α := fair (Pattern i)) (mark_fixed (d := d) i t.1 (theta t.2 i))
    (fun ε => rebuild_law (halfCount_pos fast i) t.1 (theta t.2 i) ε)
  exact (Fiber.front (fair (Pattern i)) (poolLaw d) _).comp (h.comp Fiber.reverse)

theorem mark_meas (i : ℕ) : Measurable (Function.uncurry (mark (d := d) i)) := by
  have hj : Measurable (fun p : Marked d i => (p.1.1,(path p.1.2 i).1)) :=
    measurable_fst.fst.prodMk (((path_meas i).comp measurable_fst.snd).fst)
  have hm : Measurable (fun p : Marked d i =>
      rebuild p.1.1 (theta p.1.2 i) p.2.2 p.2.1) :=
    switch (j := fun p : Marked d i => (p.1.1,(path p.1.2 i).1))
      (F := fun (v : Fin 16 × ℕ) (p : Marked d i) => rebuild v.1 (angle d i v.2) p.2.2 p.2.1) hj
      (fun v => (mark_fixed i v.1 (angle d i v.2)).comp
        (measurable_snd.snd.prodMk measurable_snd.fst))
  exact hm.fst.prodMk ((measurable_snd (α := Forward d) (β := Raw d i × Pattern i)).snd.prodMk hm.snd)

def rebuildScene (i : ℕ) (p : Marked d i) := restored p.1 i p.2.2 p.2.1

theorem rebuildScene_meas (i : ℕ) : Measurable (rebuildScene (d := d) i) :=
  (mark_meas i).fst.prodMk (measurable_fst.fst.prodMk
    ((patch_meas i).comp (measurable_fst.snd.prodMk (mark_meas i).snd)))

theorem rebuildScene_law (hd : 0 < d) (i : ℕ) :
    MeasurePreserving (rebuildScene (d := d) i) (markedLaw d i) (sceneLaw d) := by
  let := forward_probability hd
  exact ((MeasurePreserving.id (poolLaw d)).prod (patch_forward_law i)).comp
    ((Fiber.front (forwardLaw d) (poolLaw d) _).comp
      (Fiber.lift (mark_meas i) (mark_law i)))

theorem raw_meas (hf : Measurable f) (i : ℕ) :
    Measurable (fun z : Forward d × Raw d i => raw f z.1.2 i z.2.1.1 z.2.2.1) := by
  have hc : Measurable (fun z : Forward d × Raw d i => precenter z.1.2 i z.2.1.1) :=
    ((measurable_const (a := cos (width d i))).smul measurable_snd.fst.fst).add
      ((path_meas i).snd.comp measurable_fst.snd)
  apply (PiLp.continuous_toLp 2 _).measurable.comp
  refine Measurable.of_eval fun j => ?_
  have hj : Measurable (fun z : Forward d × Raw d i => z.2.2.1 j) :=
    (PiLp.continuous_apply 2 (fun _ => E d) j).measurable.comp measurable_snd.snd.fst
  exact (hf.comp (hc.add ((measurable_const (a := Arc.scale fast d i)).smul hj))).div_const _

theorem weight_transport (hd : 0 < d) (hf : Measurable f) (i : ℕ) (b : Bool)
    {G : Scene d → ℝ≥0∞} (hG : Measurable G) :
    (∫⁻ x, ENNReal.ofReal (weightAt f x i b) * G x ∂sceneLaw d) =
      ∫⁻ x, ENNReal.ofReal (likelihood x.2.2 (tilt i b)
        (raw f x.1.2 i x.2.1.1.1 x.2.1.2.1)) * G (rebuildScene i x) ∂markedLaw d i := by
  have hm : Measurable (fun x => ENNReal.ofReal (weightAt f x i b) * G x) :=
    (weightAt_meas hf i b).ennreal_ofReal.mul hG
  refine ((rebuildScene_law hd i).lintegral_comp hm).symm.trans ?_
  apply lintegral_congr
  intro p
  rw [rebuildScene,restored_weight]

end GaussianTilts.Paper.Balanced.Wrapper
