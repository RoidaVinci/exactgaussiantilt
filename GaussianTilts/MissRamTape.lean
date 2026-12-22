module

public import GaussianTilts.MissRamArithmetic
public import Mathlib.Probability.Independence.Basic

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Set Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Paper.RAM

/-! Disjoint addresses of a uniform tape. -/

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {w : ℕ}

def project (a : ι → Reg w) (z : Tape w) : ι → Reg w := z ∘ a

theorem project_law {a : ι → Reg w} (h : Function.Injective a) :
    MeasurePreserving (project a) (tapeLaw w) (Measure.pi (fun _ : ι => uniform w)) := by
  let μ := fun _ : Reg w => uniform w
  refine ⟨Measurable.of_eval fun i => measurable_pi_apply (a i),?_⟩
  have hi := (iIndepFun_pi (μ := μ) (X := fun _ => id)
    (fun _ => aemeasurable_id)).precomp h
  refine (hi.map_fun_eq_pi_map (fun i => (measurable_pi_apply (a i)).aemeasurable)).trans ?_
  exact congrArg Measure.pi (funext fun i => (measurePreserving_eval μ (a i)).map_eq)

theorem project_split {a : ι → Reg w} {b : κ → Reg w}
    (ha : Function.Injective a) (hb : Function.Injective b) (hd : ∀ i j, a i ≠ b j) :
    MeasurePreserving (fun z => (project a z,project b z)) (tapeLaw w)
      ((Measure.pi (fun _ : ι => uniform w)).prod (Measure.pi (fun _ : κ => uniform w))) := by
  let r : ι ⊕ κ → Reg w := Sum.elim a b
  have hr : Function.Injective r := by
    intro i j h
    cases i <;> cases j
    · exact congrArg _ (ha h)
    · exact False.elim (hd _ _ h)
    · exact False.elim (hd _ _ h.symm)
    · exact congrArg _ (hb h)
  exact (measurePreserving_sumPiEquivProdPi (fun _ : ι ⊕ κ => uniform w)).comp
    (project_law hr)

theorem project_nat {a : ι → ℕ} (hb : ∀ i, a i < 2^w)
    (ha : Function.Injective a) :
    MeasurePreserving (fun z : Tape w => fun i => z (word w (a i))) (tapeLaw w)
      (Measure.pi (fun _ : ι => uniform w)) :=
  project_law (a := word w ∘ a) fun i j he =>
    ha ((word_val (hb i)).symm.trans ((congrArg Fin.val he).trans (word_val (hb j))))

theorem project_stride {N k t : ℕ} (hk : 0 < k) (ht : t+N*k ≤ 2^w) :
    MeasurePreserving (fun z : Tape w => fun i : Fin N => z (word w (t+i.val*k)))
      (tapeLaw w) (Measure.pi (fun _ : Fin N => uniform w)) := by
  refine project_nat (a := fun i : Fin N => t+i.val*k) ?_ ?_
  · intro i
    exact (Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right i.isLt hk) _).trans_le ht
  · intro i j h
    exact Fin.ext (Nat.eq_of_mul_eq_mul_right hk (Nat.add_left_cancel h))

end GaussianTilts.Paper.RAM
