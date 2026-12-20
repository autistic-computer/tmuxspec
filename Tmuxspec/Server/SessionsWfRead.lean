import Tmuxspec.Server.SessionsWfCommon

namespace Tmuxspec.Server.Sessions

theorem hasSession_preserved (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (wf : WellFormed st) : Preserved st cmd (hasSession g st inv cmd) := by
  apply finish_preserved wf
  exact (resolve_outcomes ..).bind fun _ _ => ok_preserved st cmd wf rfl

theorem sortOrder_outcomes (st : State) (cmd : Parse.Cmd) :
    Outcomes (sortOrder st cmd) (fun _ => True) (OrdinaryFailure st) := by
  unfold sortOrder
  split
  · trivial
  · dsimp only
    split
    · trivial
    · exact Or.inl ⟨_, _, rfl⟩

theorem printRow_outcomes (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (target : Find.FindState) (line : Nat) (template : String) :
    Outcomes (printRow g st inv cmd target line template) (fun _ => True) (OrdinaryFailure st) := by
  unfold printRow
  refine (matchesFilter_outcomes ..).bind fun matching _ => ?_
  cases matching
  · trivial
  · exact (expand_outcomes ..).map fun _ _ => trivial

theorem outcomes_filterMapM {f : α → CommandM (Option β)} {E : Step → Prop}
    (rows : List α) (h : ∀ row, Outcomes (f row) (fun _ => True) E) :
    Outcomes (rows.filterMapM f) (fun _ => True) E := by
  induction rows with
  | nil => trivial
  | cons row rest ih =>
    rw [List.filterMapM_cons]
    refine (h row).bind fun item _ => ?_
    cases item <;> first | exact ih | exact ih.map (fun _ _ => trivial)

theorem listFormatRows_outcomes (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (scratch : Option Format.LoopKind) (rows : List Find.FindState) (line : Nat → Nat)
    (template : String) {fallback : Unit → CommandM (List Bytes)}
    (before : ∀ arg, Outcomes (fallback arg) (fun _ => True) (OrdinaryFailure st)) :
    Outcomes (listFormatRows g st inv cmd scratch rows line template fallback)
      (fun _ => True) (OrdinaryFailure st) := by
  unfold listFormatRows
  cases g.listFormat with
  | none => exact before ()
  | some render =>
    simp only
    cases render st inv ⟨scratch, rows, flag cmd 'f', (flag cmd 'F').getD (Parse.bytes template), line⟩ with
    | ok _ => trivial
    | error reason => exact Or.inr ⟨reason, rfl⟩

theorem listSessions_preserved (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (wf : WellFormed st) : Preserved st cmd (listSessions g st inv cmd) := by
  unfold listSessions
  apply finish_preserved wf
  refine (sortOrder_outcomes st cmd).bind fun order _ => ?_
  refine (listFormatRows_outcomes g st inv cmd _ _ _ _
    (fun _ => outcomes_filterMapM _ (fun (s, i) => printRow_outcomes g st inv cmd _ i _))).bind ?_
  intro _ _
  exact ok_preserved st cmd wf rfl

theorem listWindows_preserved (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (wf : WellFormed st) : Preserved st cmd (listWindows g st inv cmd) := by
  unfold listWindows
  apply finish_preserved wf
  refine (resolve_outcomes ..).bind fun target _ => ?_
  refine (sortOrder_outcomes st cmd).bind fun order _ => ?_
  by_cases allSessions : has cmd 'a' = true
  · simp only [allSessions, ite_true, pure, Except.pure, bind, Except.bind]
    refine (listFormatRows_outcomes g st inv cmd _ _ _ _
      (fun _ => outcomes_filterMapM _ (fun row => printRow_outcomes g st inv cmd _ _ _))).bind ?_
    intro _ _
    exact ok_preserved st cmd wf rfl
  · simp only [allSessions]
    refine ((resolvedSession_outcomes st target).map
      (Q := fun _ => True) (f := fun s => [s]) fun _ _ => trivial).bind fun sessions _ => ?_
    refine (listFormatRows_outcomes g st inv cmd _ _ _ _
      (fun _ => outcomes_filterMapM _ (fun row => printRow_outcomes g st inv cmd _ _ _))).bind ?_
    intro _ _
    exact ok_preserved st cmd wf rfl

end Tmuxspec.Server.Sessions
