module

public import GaussianTilts.Statements
public import GaussianTilts.PaperTranscript
public import GaussianTilts.ProgramReplay

@[expose] public section

open MeasureTheory
noncomputable section
namespace GaussianTilts.Paper.Routine

variable {Q X Y : Type} [MeasurableSpace Q] [MeasurableSpace X] [MeasurableSpace Y]
  {f : Q → ℝ} {x : X} {y : Y} {n : ℕ} {p : Program Q X Y} {A : Routine Q X Y}

/-- Only the finite list of observed replies is visible to each action. -/
def ofProgram (p : Program Q X Y) : Routine Q X Y where
  action n t := Sum.elim Sum.inl (fun v : ℕ × Y => Sum.inr v.2) (p.call t.1 n (pad n t.2))
  valid n := (measurable_inl.sumElim (measurable_inr.comp measurable_snd)).comp
    (p.measurable_call measurable_fst (measurable_const (a := n)) ((pad_m n).comp measurable_snd))

theorem ofProgram_runs (h : p.Runs f x y n) :
    (ofProgram p).EndsAt f x y n := by
  obtain ⟨q,hq,hend⟩ := h
  have hp (i : ℕ) : Program.Agrees f q i (pad i (fun j => f (q j.val))) := by
    intro j hj
    exact dite_eq_left hj
  refine ⟨fun i => q i.val,fun i => ?_,?_⟩
  · exact congrArg (Sum.elim Sum.inl (fun v : ℕ × Y => Sum.inr v.2))
      (hq _ i.isLt _ (hp _))
  · exact congrArg (Sum.elim Sum.inl (fun v : ℕ × Y => Sum.inr v.2))
      (hend _ le_rfl _ (hp _))

theorem ofProgram_runsLE (h : p.RunsLE f x y n) :
    (ofProgram p).RunsLE f x y n := by
  obtain ⟨m,hm,h⟩ := h
  exact ⟨m,hm,ofProgram_runs h⟩

def inspect (A : Routine Q X Y) (n : ℕ) (s : X × Replies) : Action Q Y :=
  Sum.elim Sum.inl (fun v => Sum.inr (n,v)) (A.action n (s.1,fun i => s.2 i.val))

theorem inspect_measurable (A : Routine Q X Y) (n : ℕ) : Measurable (A.inspect n) :=
  (measurable_inl.sumElim (measurable_inr.comp (measurable_const.prodMk measurable_id))).comp
    ((A.valid n).comp (measurable_fst.prodMk
      (Measurable.of_eval fun i => (measurable_pi_apply i.val).comp measurable_snd)))

def raw (A : Routine Q X Y) : Program Q X Y where
  step u := A.inspect u.2.1 (u.1,u.2.2)
  measurable_step := by
    have hm : Measurable (fun u : ℕ × (X × Replies) => A.inspect u.1 u.2) :=
      measurable_from_prod_countable_right fun i => A.inspect_measurable i
    exact hm.comp (measurable_snd.fst.prodMk (measurable_fst.prodMk measurable_snd.snd))

/-- Replay through the first return, leaving surplus replies for the caller. -/
def toProgram (A : Routine Q X Y) := A.raw.clean

variable [Nonempty Q]

theorem checked (h : A.EndsAt f x y n) :
    A.raw.Checked f x y n := by
  obtain ⟨q,hq,hend⟩ := h
  have hi (k : ℕ) (hk : k < n) :
      A.raw.view f k x = .inl (q ⟨k,hk⟩) := by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      have he : (fun j : Fin k => A.raw.history f k x j.val) =
          fun j : Fin k => f (q ⟨j.val,j.isLt.trans hk⟩) := by
        funext j
        rw [Program.history_eq,ite_eq_left j.isLt,ih _ j.isLt (j.isLt.trans hk)]
        rfl
      change A.inspect k (x,A.raw.history f k x) = _
      simp only [inspect,he,hq ⟨k,hk⟩]
      rfl
  refine ⟨fun i hi' => ⟨_,(hi i hi').symm⟩,?_⟩
  have he : (fun j : Fin n => A.raw.history f n x j.val) = f ∘ q := by
    funext j
    rw [Program.history_eq,ite_eq_left j.isLt,hi _ j.isLt]
    rfl
  change A.inspect n (x,A.raw.history f n x) = _
  simp only [inspect,he,hend]
  rfl

theorem toProgram_runs (h : A.EndsAt f x y n) : A.toProgram.Runs f x y n :=
  (checked h).clean

theorem toProgram_runsLE (h : A.RunsLE f x y n) : A.toProgram.RunsLE f x y n := by
  obtain ⟨m,hm,h⟩ := h
  exact ⟨m,hm,toProgram_runs h⟩

theorem toProgram_checkedLE (h : A.RunsLE f x y n) :
    A.raw.CheckedLE f x y n := by
  obtain ⟨m,hm,h⟩ := h
  exact ⟨m,hm,checked h⟩

end GaussianTilts.Paper.Routine
