module

public import GaussianTilts.OrientationDraw

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Allocation.SignDP

/-! Joint measurability is proved directly for both passes, also when
the differences are random or depend measurably on prior records. -/

variable {l p : ℕ} {X : Type*} [MeasurableSpace X]

theorem cons_meas {Y : Type*} [MeasurableSpace Y] {a : X → Y} {b : X → Fin l → Y}
    (ha : Measurable a) (hb : Measurable b) :
    Measurable (fun x => (Fin.cons (a x) (b x) : Fin (l+1) → Y)) := by
  refine Measurable.of_eval fun i => ?_
  cases i using Fin.cases with
  | zero => simpa only [Fin.cons_zero] using ha
  | succ i => simpa only [Fin.cons_succ,Function.comp_def] using
      (measurable_pi_apply i).comp hb

theorem tail_meas {Y : Type*} [MeasurableSpace Y] {a : X → Fin (l+1) → Y}
    (ha : Measurable a) : Measurable (fun x => Fin.tail (a x)) :=
  Measurable.of_eval fun i => (measurable_pi_apply i.succ).comp ha

theorem get_meas (k : ℕ) {a : X → Row p} (ha : Measurable a) :
    Measurable (fun x => get (a x) k) := by
  by_cases h : k ≤ p
  · simp only [get,dite_eq_left h]
    exact (measurable_pi_apply _).comp ha
  · simp only [get,dite_eq_right h]
    exact measurable_const

theorem update_meas {a : X → Row p} {u : X → ℝ} (hu : Measurable u) (ha : Measurable a) :
    Measurable (fun x => update (u x) (a x)) := by
  refine Measurable.of_eval fun k => Finset.measurable_fun_sum _ fun t _ => ?_
  by_cases h : Even t
  · simp only [ite_eq_left h]
    exact (measurable_const.mul (hu.pow_const t)).mul (get_meas _ ha)
  · simp only [ite_eq_right h]
    exact measurable_const

theorem table_meas (p : ℕ) {d : X → Coeff l} (hd : Measurable d) :
    Measurable (fun x => table p (d x)) := by
  induction l with
  | zero =>
    simp only [table]
    exact measurable_const
  | succ l ih =>
    have ht := ih (tail_meas hd)
    simp only [table]
    exact cons_meas (update_meas ((measurable_pi_apply 0).comp hd)
      ((measurable_pi_apply 0).comp ht)) ht

theorem value_meas (m : ℕ) {a : X → Row p} {u : X → ℝ} (ha : Measurable a)
    (hu : Measurable u) : Measurable (fun x => value m (a x) (u x)) :=
  (measurable_const.mul (Finset.measurable_fun_sum _ fun t _ =>
    (measurable_const.mul (hu.pow_const _)).mul (get_meas t ha))).add_const _

theorem chance_meas (m : ℕ) {a : X → Row p} {u v : X → ℝ} (ha : Measurable a)
    (hu : Measurable u) (hv : Measurable v) (b : Bool) :
    Measurable (fun x => chance m (a x) (u x) (v x) b) := by
  have hb (c : Bool) : Measurable (fun x => branch m (a x) (u x) (v x) c) :=
    value_meas m ha (hu.add (measurable_const.mul hv))
  exact (hb b).div ((hb false).add (hb true))

theorem run_meas (m : ℕ) {d : X → Coeff l} {T : X → Table p l}
    {u : X → ℝ} {t : X → Tape l}
    (hd : Measurable d) (hT : Measurable T) (hu : Measurable u) (ht : Measurable t) :
    Measurable (fun x => run m (d x) (T x) (u x) (t x)) := by
  induction l generalizing u with
  | zero =>
    simp only [run]
    exact measurable_const.prodMk hu
  | succ l ih =>
    have hv : Measurable (fun x => d x 0) := (measurable_pi_apply 0).comp hd
    have hs := tail_meas hT
    let b := fun x => choose (chance m (Fin.tail (T x) 0) (u x) (d x 0) true) (t x 0)
    have ha : Measurable (fun x => Fin.tail (T x) 0) := (measurable_pi_apply 0).comp hs
    have hq := chance_meas (p:=p) m ha hu hv true
    have ht₀ : Measurable (fun x => t x 0) := (measurable_pi_apply 0).comp ht
    have hb : Measurable b := choose_measurable.comp (hq.prodMk ht₀)
    have hu' := hu.add (((measurable_of_countable sign).comp hb).mul hv)
    have hz := ih (tail_meas hd) hs hu' (tail_meas ht)
    simp only [run]
    exact (cons_meas hb hz.fst).prodMk hz.snd

theorem sample_meas (m p : ℕ) {d : X → Coeff l} {u : X → ℝ} {t : X → Tape l}
    (hd : Measurable d) (hu : Measurable u) (ht : Measurable t) :
    Measurable (fun x => sample m p (d x) (u x) (t x)) :=
  run_meas m hd (table_meas p hd) hu ht

theorem signs_meas (m p : ℕ) (d : Coeff l) (u : ℝ) :
    Measurable (fun t => (sample m p d u t).1) :=
  (sample_meas m p measurable_const measurable_const measurable_id).fst

end GaussianTilts.Allocation.SignDP
