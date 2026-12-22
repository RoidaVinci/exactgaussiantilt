module

public import GaussianTilts.JointLoop

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Joint

open Pilot Transport

variable {d : ℕ} {f : Space d → ℝ} {l L : ℝ}

def fresh (j : ℕ) (z : ℝ × Space d) : Input d := (z.1,j,z.2)

theorem fresh_m (j : ℕ) : Measurable (fresh (d := d) j) :=
  measurable_fst.prodMk (measurable_const.prodMk measurable_snd)

namespace Source
variable (S : Source d l) (hL : 1 ≤ L) (hf : IsObserved (L^2) 0 f)

def sample (L : ℝ) (k j t : ℕ) : Randomized d ℝ (Space d) :=
  link (Program.pure _ (startPoint d) (startPoint_m d))
    (adapt (S.loop L k t) (fresh j) (fresh_m j))

def sampleExec (hL : 1 ≤ L) (hf : IsObserved (L^2) 0 f) (k j t : ℕ) :
    Execution (S.sample L k j t) f 1 (S.loopCost k t) :=
  ((Execution.pure f le_rfl (startPoint_m d)).link
    ((S.loopExec hL hf k t).pre (fresh_m j)) le_rfl).relax (zero_add _).le

theorem sample_moment (k j t : ℕ) :
    Moment (S.sampleExec hL hf k j t) l ((t:ℝ)*(k+l)) :=
  (((Moment.pure f l (startPoint_m d)).link
    ((S.loop_moment hL hf k t).pre (fresh_m j))).relax (zero_add _).le).mono (zero_add _).le

theorem sample_mean {k : ℕ} {a : ℝ} (h : Good f L a k)
    {v : Space d → ℝ} (hv : BM v) (hb : ∀ x, |v x| ≤ 1) (j t : ℕ) :
    (∫ u, v ((S.sampleExec h.lip h.obs k j t).value a u) ∂seedLaw) =
      ∫ x, bounded f L a k v j t x ∂gaussian d := by
  refine ((Execution.pure f le_rfl (startPoint_m d)).link_mean
    ((S.loopExec h.lip h.obs k t).pre (fresh_m j)) le_rfl a hv).trans ?_
  refine Eq.trans ?_ (gaussianDraw_integral (h.bounded_bm hv j t).meas)
  exact integral_congr_ae (Eventually.of_forall fun s =>
    S.loop_mean h hv hb t j (gaussianDraw d s))

theorem sample_error {k : ℕ} {a : ℝ} (h : Good f L a k)
    {v : Space d → ℝ} (hv : BM v) (hb : ∀ x, |v x| ≤ 1)
    (he : (∫ x, v x ∂target f) = 0) (j t : ℕ) :
    |∫ u, v ((S.sampleExec h.lip h.obs k (j+1) t).value a u) ∂seedLaw| ≤
      2*(1/2)^j + err (j+1) t := by
  rw [S.sample_mean h hv hb]
  have hi := h.ideal_accuracy hv hb he j
  have hq := (h.bounded_error hv hb (j+1) t).2
  rw [abs_le] at hi hq ⊢
  constructor <;> linarith

end Source

end GaussianTilts.Joint
