module
public import GaussianTilts.BalancedSeries
public import GaussianTilts.BalancedLeaf
public import GaussianTilts.ProgramBorel

@[expose] public section

/-! A countable mixture of concrete reverse programs. A final atom represents the unused mass. -/

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal BigOperators
noncomputable section
namespace GaussianTilts.Paper.Balanced.Wrapper

open Arc

variable {d : ℕ} {f : E d → ℝ}

open scoped GaussianTilts.Program

set_option synthInstance.maxSize 4096

abbrev Tags (d : ℕ) := Σ i : ℕ, (Branch d i ⊕ Branch d i)
abbrev Reverse (d : ℕ) := Unit ⊕ Tags d

def put (i : ℕ) (b : Bool) (p : Branch d i) : Reverse d :=
  .inr ⟨i,if b then .inr p else .inl p⟩

theorem put_meas (i : ℕ) (b : Bool) : Measurable (put (d := d) i b) := by
  have h := (Program.sigma_embedding (fun j => Branch d j ⊕ Branch d j) i).measurable
  cases b with
  | false => exact measurable_inr.comp (h.comp measurable_inl)
  | true => exact measurable_inr.comp (h.comp measurable_inr)

def leafLaw (d i : ℕ) (b : Bool) :=
  ENNReal.ofReal (amplitude i b) • (branchLaw d i).map (put i b)

def padding := 1 - ∑' i, branchMass i

def reverseLaw (d : ℕ) : Measure (Reverse d) :=
  padding • Measure.dirac (.inl ()) + Measure.sum (fun i => leafLaw d i false + leafLaw d i true)

def weighted (F : Reverse d → ℝ≥0∞) (i : ℕ) (b : Bool) :=
  ENNReal.ofReal (amplitude i b) * ∫⁻ p, F (put i b p) ∂branchLaw d i

theorem reverse_integral {F : Reverse d → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ u, F u ∂reverseLaw d) = padding * F (.inl ()) +
      ∑' i, (weighted F i false + weighted F i true) := by
  rw [reverseLaw,lintegral_add_measure,lintegral_smul_measure,smul_eq_mul,
    lintegral_dirac,lintegral_sum_measure]
  simp only [leafLaw,lintegral_add_measure,lintegral_smul_measure,smul_eq_mul,
    lintegral_map hF (put_meas _ _),weighted]

theorem reverse_probability (hd : 0 < d) : IsProbabilityMeasure (reverseLaw d) := by
  let := forward_probability hd
  have he := reverse_integral (F := fun _ : Reverse d => 1) measurable_const
  simp only [weighted,lintegral_const,one_mul,measure_univ,mul_one] at he
  constructor
  refine he.trans ?_
  exact tsub_add_cancel_of_le (mass_sum.trans
    ((ENNReal.ofReal_mono (by norm_num : (0.9:ℝ) ≤ 1)).trans_eq ENNReal.ofReal_one))

theorem reverse_standard (d : ℕ) : StandardBorelSpace (Reverse d) := by infer_instance

theorem forward_standard (d : ℕ) : StandardBorelSpace (Forward d) := by infer_instance

variable {Y : Type} [MeasurableSpace Y]

def unfoldTags (y : Y) (F : (i : ℕ) → Bool → Branch d i → Y) : Reverse d → Y :=
  Sum.elim (fun _ => y) (fun t => Sum.elim (F t.1 false) (F t.1 true) t.2)

theorem unfoldTags_meas (y : Y) {F : (i : ℕ) → Bool → Branch d i → Y}
    (hF : ∀ i b, Measurable (F i b)) : Measurable (unfoldTags y F) := by
  refine measurable_const.sumElim ?_
  exact fun s hs => MeasurableSpace.measurableSet_iInf.mpr
    (fun i => (hF i false).sumElim (hF i true) hs)

omit [MeasurableSpace Y] in
theorem unfold_put (y : Y) (F : (i : ℕ) → Bool → Branch d i → Y)
    (i : ℕ) (b : Bool) (p : Branch d i) : unfoldTags y F (put i b p) = F i b p := by
  cases b <;> rfl

def hit (f : E d → ℝ) : Reverse d → Report d :=
  unfoldTags (.inl ()) fun i b p => notice f i (promote f i b p)

def pay (f : E d → ℝ) : Reverse d → ℕ :=
  unfoldTags 0 fun i b p => cost f i (promote f i b p)

theorem hit_meas (hf : Measurable f) : Measurable (hit f) :=
  unfoldTags_meas _ (fun i b => (notice_meas hf i).comp (promote_meas hf i b))

theorem pay_meas (hf : Measurable f) : Measurable (pay f) :=
  unfoldTags_meas _ (fun i b => (cost_meas hf i).comp (promote_meas hf i b))

def primitives (d : ℕ) : Routines d (Forward d) (Reverse d) where
  forward := scanForward
  reverse := Program.either (Program.pure _ (fun _ => .inl ()) measurable_const)
    (Program.sigma fun i => Program.either (leaf i false) (leaf i true))

def values (hf : Measurable f) : Data d (Forward d) (Reverse d) where
  S z t := output f (z,t)
  c z t := fee f (z,t)
  hit := hit f
  r := pay f
  measurableS := output_meas hf
  measurableC := fee_meas hf
  measurableHit := hit_meas hf
  measurableR := pay_meas hf
  floor z t := output_floor f (z,t)

theorem reverse_runs (f : E d → ℝ) (u : Reverse d) :
    (primitives d).reverse.RunsLE (f ∘ point) u (hit f u) (pay f u) := by
  rcases u with _|⟨i,p|p⟩
  · exact ⟨0,le_rfl,(Program.runs_pure _ _ measurable_const _).inl _⟩
  · obtain ⟨k,hk,hr⟩ := leaf_runs f i false p
    exact ⟨k,hk,hr⟩
  · obtain ⟨k,hk,hr⟩ := leaf_runs f i true p
    exact ⟨k,hk,hr⟩

end GaussianTilts.Paper.Balanced.Wrapper
