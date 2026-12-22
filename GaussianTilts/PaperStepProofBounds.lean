module

public import GaussianTilts.Statements
public import GaussianTilts.ShortNumbers

@[expose] public section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal
noncomputable section
namespace GaussianTilts.Paper.Increment

variable {d m : ℕ} {a : Plan d} {p : Record a} {x : E d}
  {n : ℝ} {b : E d → ℝ}

def scoreConstant :=
  max Path.extraBound (max Step.logConst (max (Step.momentConst Path.extraBound)
    (max Step.lossRate (Real.exp 2 * Step.lossRate))))

theorem scoreConstant_pos : 0 < scoreConstant :=
  Path.extraBound_pos.trans_le (le_max_left _ _)

def Record.sensor (p : Record a) (x : E d) : Step.Sensor d ℝ where
  estimate := p.estimate x
  threshold t := 0.49 + 0.02 * ((a.split t).2 : ℝ)
  hm := (p.mp.comp ((measurable_const.prodMk measurable_fst).prodMk
    (a.independent.measurable.comp measurable_snd).fst.fst)).sub
      (p.mm.comp (measurable_const.prodMk (a.independent.measurable.comp measurable_snd).fst.snd))
  hu := measurable_const.add (measurable_const.mul
    (measurable_subtypeVal.comp a.independent.measurable.snd))
  band t := by
    obtain ⟨h₁,h₂⟩ := (a.split t).2.property
    constructor <;> linarith

theorem central (p : Record a) (x : E d) (m : ℕ) : p.Central x m :=
  ⟨(p.sensor x).R_mean seed m, fun _ hψ => (p.sensor x).exchange seed hψ⟩

theorem extra (hv : Step.Extra a.ν Path.extraBound n b (fun w u => p.star (x,w,u))) :
    p.Extra x b n scoreConstant := by
  have h : Path.extraBound ≤ scoreConstant := le_max_left _ _
  exact ⟨fun w => ⟨hv.pos w,hv.log_int w,(sub_le_sub_left h _).trans (hv.log_lower w)⟩,
    hv.power_int,hv.power_bound.trans h⟩

theorem step_bounds (hn : Step.threshold Path.extraBound ≤ n) (hm : (m:ℝ)+1 = n^2)
    (hg : Step.Small n b) (hp : (p.sensor x).accurate seed n b)
    (hv : Step.Extra a.ν Path.extraBound n b (fun w u => p.star (x,w,u))) :
    p.Bounds x b n scoreConstant m := by
  have hn24 : 24 ≤ n :=
    (le_max_left (24:ℝ) ((2*(Path.extraBound+3))^2)).trans hn
  have hL : Step.logConst ≤ scoreConstant :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hM : Step.momentConst Path.extraBound ≤ scoreConstant :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hT : max Step.lossRate (Real.exp 2 * Step.lossRate) ≤ scoreConstant :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have h₁ := mul_le_mul_of_nonneg_right ((le_max_left _ _).trans hT)
    (Real.exp_pos (-n/64)).le
  have h₂ := mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hT)
    (Real.exp_pos (-n/64)).le
  obtain ⟨hl,⟨hi,hmom⟩,hf,ht,hc⟩ := Step.lemma9 Path.extraBound_pos.le hn hm hg hp hv
  exact ⟨hg.normalized,central p x m,
    fun w => ⟨(p.sensor x).forward_pos hv w,(hl w).1,
      (sub_le_sub_left (div_le_div_of_nonneg_right hL (sq_nonneg n)) _).trans (hl w).2⟩,
    hi,hmom.trans (add_le_add le_rfl (div_le_div_of_nonneg_right hM (sq_nonneg n))),
    (p.sensor x).flag_integrable _,(Step.Sensor.trigger_tilted hg hn24 hp).1,
    ((p.sensor x).central_trigger m hg hn24 hp).1,hf.trans h₁,ht.trans h₁,hc.trans h₂⟩

end GaussianTilts.Paper.Increment
