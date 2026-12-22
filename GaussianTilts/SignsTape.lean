module

public import GaussianTilts.SignsExecution
public import GaussianTilts.SignsSensitivity
public import GaussianTilts.Additional
public import GaussianTilts.MissRamDigits

@[expose] public section

open Set
noncomputable section
namespace GaussianTilts.Paper.Signs.Code

open scoped BigOperators
open RAM

open MeasureTheory
open scoped ENNReal

variable {w m k t r : ℕ}

theorem stream_law (hr : r ≤ w) (ht : t+ticks k m ≤ 2^w) :
    MeasurePreserving (stream (w := w) k m r t) (tapeLaw w) (Sites.fieldLaw (Fin m) r) := by
  let a := fun i : Fin m => t + backTicks (2*k) m + 5 + 9*i.val
  have hb (i : Fin m) : a i < 2^w := by
    unfold a
    unfold ticks at ht
    omega
  have hi : Function.Injective a := by
    intro i j hij
    unfold a at hij
    exact Fin.ext (by omega)
  exact (low_pi hr).comp (project_nat hb hi)

theorem stream_average (hr : r ≤ w) (ht : t+ticks k m ≤ 2^w)
    (f : Vector (Reg r) m → ℝ) :
    (∫ z, f (stream k m r t z) ∂tapeLaw w) = 𝔼 u, f u := by
  have hs := stream_law hr ht
  rw [← integral_map hs.measurable.aemeasurable
    (measurable_of_countable f).aestronglyMeasurable,hs.map_eq,Sites.field_count,
    integral_smul_measure, integral_count, ENNReal.toReal_inv,ENNReal.toReal_natCast,smul_eq_mul,
    Fintype.expect_eq_sum_div_card,div_eq_inv_mul]

theorem tape_claim : TapeClaim := by
  intro w m r k H D t hm hH hr room size clock d hd σ hi l M N oracle q x A e he hx hA v hv
  have eq (z : Tape w) :
      outputs k m (run oracle z (ticks k m) (code k) ⟨σ,t,q,none⟩).store =
        simulate k r H d (stream k m r t z) := by
    obtain ⟨τ,ho,ht⟩ := execution w m r k H D t hm hH room size clock d hd σ hi z
    rw [ht l M N oracle q _ le_rfl]
    exact ho
  simp_rw [eq]
  rw [stream_average hr clock (fun u => v (simulate k r H d u))]
  exact stable_law m k r H hm hH d x A e he hx hA v hv

end GaussianTilts.Paper.Signs.Code
