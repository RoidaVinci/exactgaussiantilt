module

public import GaussianTilts.MissRamSiteStream
public import GaussianTilts.MissRamUniform

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Set Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Paper.RAM

variable {q w : ℕ}

def split (h : q ≤ w) : Reg w ≃ Reg (w-q) × Reg q :=
  (finCongr (show 2^w = 2^(w-q) * 2^q by rw [← pow_add,Nat.sub_add_cancel h])).trans
    finProdFinEquiv.symm

theorem split_high (h : q ≤ w) (z : Reg w) :
    (split h z).1.val = z.val / 2^q := rfl

theorem split_low (h : q ≤ w) (z : Reg w) :
    (split h z).2 = word q z.val := rfl

theorem split_law (h : q ≤ w) :
    MeasurePreserving (split h) (uniform w) ((uniform (w-q)).prod (uniform q)) := by
  have hm := measurable_of_countable (split h)
  refine ⟨hm,Measure.ext_of_singleton fun z => ?_⟩
  have he : split h ⁻¹' {z} = {(split h).symm z} := by ext;simp [Equiv.eq_symm_apply]
  have hp : ({z} : Set (Reg (w-q) × Reg q)) = {z.1} ×ˢ {z.2} := by
    ext ⟨_,_⟩; simp
  rw [Measure.map_apply hm (measurableSet_singleton _),he,hp,Measure.prod_prod]
  simp only [uniform,smul_apply,smul_eq_mul,Measure.count_singleton,mul_one,
    Nat.cast_pow,ENNReal.inv_pow,← pow_add,Nat.sub_add_cancel h]

theorem low_law (h : q ≤ w) :
    MeasurePreserving (fun z : Reg w => word q z.val) (uniform w) (uniform q) :=
  measurePreserving_snd.comp (split_law h)

theorem low_pi {I : Type} [Fintype I] (h : q ≤ w) :
    MeasurePreserving (fun z : I → Reg w => fun i => word q (z i).val)
      (Sites.fieldLaw I w) (Sites.fieldLaw I q) :=
  measurePreserving_pi _ _ (f := fun _ => fun z : Reg w => word q z.val)
    (fun _ => low_law h)

end GaussianTilts.Paper.RAM
