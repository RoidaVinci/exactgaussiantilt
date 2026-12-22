module

public import GaussianTilts.Additional

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Set Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Paper.RAM

variable {d M N w : ℕ}

instance uniform_probability (w : ℕ) : IsProbabilityMeasure (uniform w) := by
  constructor
  rw [uniform,smul_apply,smul_eq_mul,Measure.count_apply_finite _ finite_univ]
  simp
  exact ENNReal.inv_mul_cancel (by positivity) (by finiteness)

instance tape_probability (w : ℕ) : IsProbabilityMeasure (tapeLaw w) := by
  unfold tapeLaw
  infer_instance

theorem charged (v : CodePoint d M → Code N) (z : Tape w) (fuel : ℕ) (p : Cmd)
    (s : State w) (hs : s.queries ≤ s.ticks) (ht : s.ticks ≤ 2^w) :
    (run v z fuel p s).queries ≤ (run v z fuel p s).ticks ∧
      (run v z fuel p s).ticks ≤ 2^w := by
  induction fuel generalizing p s with
  | zero => exact ⟨hs,ht⟩
  | succ n ih =>
    rw [run.eq_def]
    dsimp only
    split
    · exact ⟨hs,ht⟩
    · rename_i h
      let a := {s with ticks := s.ticks+1}
      have ha : a.queries ≤ a.ticks := Nat.le_succ_of_le hs
      have hb : a.ticks ≤ 2^w := lt_of_not_ge (fun h' => h (Or.inr h'))
      cases p with
      | skip | put | draw | emit => exact ⟨ha,hb⟩
      | ask => exact ⟨Nat.succ_le_succ hs,hb⟩
      | branch => exact ih _ a ha hb
      | seq p q =>
        have hh := ih p a ha hb
        exact ih q _ hh.1 hh.2
      | loop e p =>
        change (if (e.eval s.store).val = 0 then a else
          run v z n (.loop e p) (run v z n p a)).queries ≤ _ ∧ _
        simp only
        split
        · exact ⟨ha,hb⟩
        · have hh := ih p a ha hb
          exact ih (.loop e p) _ hh.1 hh.2

theorem cost_monotone (v : CodePoint d M → Code N) (z : Tape w) (fuel : ℕ) (p : Cmd)
    (s : State w) :
    s.queries ≤ (run v z fuel p s).queries ∧ s.ticks ≤ (run v z fuel p s).ticks := by
  induction fuel generalizing p s with
  | zero => exact ⟨le_rfl,le_rfl⟩
  | succ n ih =>
    rw [run.eq_def]
    dsimp only
    split
    · exact ⟨le_rfl,le_rfl⟩
    · let a := {s with ticks := s.ticks+1}
      have ha : s.ticks ≤ a.ticks := Nat.le_succ _
      have hh (p : Cmd) :
          s.queries ≤ (run v z n p a).queries ∧ s.ticks ≤ (run v z n p a).ticks :=
        ⟨(ih p a).1, ha.trans (ih p a).2⟩
      have hk (p q : Cmd) :
          s.queries ≤ (run v z n q (run v z n p a)).queries ∧
            s.ticks ≤ (run v z n q (run v z n p a)).ticks :=
        ⟨(hh p).1.trans (ih q _).1,(hh p).2.trans (ih q _).2⟩
      cases p with
      | skip | put | draw | emit => exact ⟨le_rfl,ha⟩
      | ask => exact ⟨Nat.le_succ _,ha⟩
      | branch => exact hh _
      | seq p q => exact hk p q
      | loop e p =>
        simp only
        split
        · exact ⟨le_rfl,ha⟩
        · exact hk p (.loop e p)

theorem Layout.charged (G : Layout) (p : Cmd) (v : G.Table) (z : Tape G.width) :
    (G.execute p v z).queries ≤ (G.execute p v z).ticks ∧
      (G.execute p v z).ticks ≤ 2^G.width :=
  RAM.charged _ _ _ _ _ le_rfl (Nat.zero_le _)

end GaussianTilts.Paper.RAM
