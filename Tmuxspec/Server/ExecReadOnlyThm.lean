import Tmuxspec.Server.Exec
import Tmuxspec.Server.ExecByteThm
import Tmuxspec.Server.SessionsWfRead
import Tmuxspec.Server.ClientsThm
import Tmuxspec.Server.PanesZoomThm
import Tmuxspec.Options.CommandsThm

namespace Tmuxspec.Server.Exec

open Parse (bytes)

theorem frameSessions {st : State} {out : Sessions.CommandM Step}
    (h : Sessions.Outcomes out (fun result => result.state = st) (Sessions.OrdinaryFailure st)) :
    (Sessions.finish out).state = st := by
  apply Sessions.finish_outcomes (P := fun result => result.state = st)
  apply h.mono (fun _ eq => eq)
  rintro e (⟨_, _, rfl⟩ | ⟨_, rfl⟩) <;> rfl

theorem hasSession_raw_frame (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd) :
    (Sessions.hasSession g st inv cmd).state = st := by
  unfold Sessions.hasSession
  apply frameSessions
  exact (Sessions.resolve_outcomes ..).bind (fun _ _ => rfl)

theorem listSessions_raw_frame (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd) :
    (Sessions.listSessions g st inv cmd).state = st := by
  unfold Sessions.listSessions
  apply frameSessions
  refine (Sessions.sortOrder_outcomes st cmd).bind fun order _ => ?_
  exact (Sessions.listFormatRows_outcomes g st inv cmd _ _ _ _
    (fun _ => Sessions.outcomes_filterMapM _ (fun (s, i) => Sessions.printRow_outcomes g st inv cmd _ i _))).bind
      (fun _ _ => rfl)

theorem listWindows_raw_frame (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd) :
    (Sessions.listWindows g st inv cmd).state = st := by
  unfold Sessions.listWindows
  apply frameSessions
  refine (Sessions.resolve_outcomes ..).bind fun target _ => ?_
  refine (Sessions.sortOrder_outcomes st cmd).bind fun order _ => ?_
  by_cases allSessions : Sessions.has cmd 'a' = true
  · simp only [allSessions, ite_true, pure, Except.pure, bind, Except.bind]
    exact (Sessions.listFormatRows_outcomes g st inv cmd _ _ _ _
      (fun _ => Sessions.outcomes_filterMapM _ (fun row => Sessions.printRow_outcomes g st inv cmd _ _ _))).bind
        (fun _ _ => rfl)
  · simp only [allSessions]
    refine ((Sessions.resolvedSession_outcomes st target).map
      (Q := fun _ => True) (f := fun s => [s]) fun _ _ => trivial).bind fun sessions _ => ?_
    exact (Sessions.listFormatRows_outcomes g st inv cmd _ _ _ _
      (fun _ => Sessions.outcomes_filterMapM _ (fun row => Sessions.printRow_outcomes g st inv cmd _ _ _))).bind
        (fun _ _ => rfl)

theorem sessionBoundary_frame (st : State) (cmd : Parse.Cmd) (result : Step) (same : result.state = st) :
    (Sessions.commandBoundary st cmd result).state = st := by
  unfold Sessions.commandBoundary
  split <;> first | rfl | exact same | (split <;> first | rfl | exact same)

theorem paneBoundary_frame (st : State) (name : String) (result : Step) (same : result.state = st) :
    (Panes.finish st name result).state = st := by
  unfold Panes.finish
  split <;> first | rfl | exact same | (split <;> first | rfl | exact same)

theorem displayMessage_raw_frame (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd) :
    (Panes.displayMessage g st inv cmd).state = st := by
  unfold Panes.displayMessage
  simp only [Id.run, Pure.pure]
  repeat first | rfl | dsimp only | split

theorem selectPane_style_raw_frame (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (getStyle : Panes.has cmd 'g' = true) (noSet : Panes.flag cmd 'P' = none)
    (last : Panes.has cmd 'l' = false) (mark : Panes.has cmd 'm' = false) (unmark : Panes.has cmd 'M' = false) :
    (Panes.selectPane g st inv cmd).state = st := by
  unfold Panes.selectPane Panes.withWindow Panes.withTarget
  simp only [getStyle, noSet, last, mark, unmark, Bool.false_or, Bool.false_eq_true, ite_false, ite_true,
    Option.elim, Id.run, Pure.pure]
  unfold Panes.failedTarget
  repeat first | rfl | dsimp only | split

theorem listPanes_raw_frame (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd) :
    (Panes.listPanes g st inv cmd).state = st :=
  Panes.listPanes_state g st inv cmd

theorem showEnvironment_raw_frame (store : Env.Store) (args : Env.ShowEnvArgs) (target : Env.Target) :
    (Env.showEnvironment store args target).store = store := by
  unfold Env.showEnvironment
  repeat first | rfl | dsimp only | split

theorem showBuffer_raw_frame (store : Buffers.Store) (name : Option Bytes) (sink : Buffers.ShowSink) :
    (Buffers.show_buffer store name sink).store = store := by
  unfold Buffers.show_buffer
  repeat first | rfl | dsimp only | unfold Buffers.failure | split

theorem listBuffers_raw_frame (store : Buffers.Store) (options : Buffers.ListOptions) (expand : Buffers.Format) :
    (Buffers.list_buffers store options expand).store = store := by
  unfold Buffers.list_buffers
  repeat first | rfl | dsimp only | split

theorem saveBuffer_raw_frame (store : Buffers.Store) (name : Option Bytes) (path : Bytes)
    (append : Bool) (context : Buffers.Context) :
    (Buffers.save_buffer store name path append context).store = store := by
  unfold Buffers.save_buffer
  repeat first | rfl | dsimp only | unfold Buffers.failure | split

theorem listCommands_raw_frame (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd) :
    ((Clients.listCommands g st inv cmd).step inv).state = st := by
  unfold Clients.listCommands
  repeat first | rfl | dsimp only | split

theorem family_read_names {cmd : Parse.Cmd} (read : isFamilyReadOnly cmd = true) :
    Sessions.entryName cmd = bytes "has-session" ∨ Sessions.entryName cmd = bytes "list-sessions" ∨
    Sessions.entryName cmd = bytes "list-windows" ∨ Sessions.entryName cmd = bytes "list-panes" ∨
    Sessions.entryName cmd = bytes "display-message" ∨
    (Sessions.entryName cmd = bytes "select-pane" ∧ Sessions.has cmd 'g' = true ∧
      Sessions.flag cmd 'P' = none ∧ Sessions.has cmd 'm' = false ∧
      Sessions.has cmd 'M' = false ∧ Sessions.has cmd 'l' = false) := by
  unfold isFamilyReadOnly at read
  rcases Bool.or_eq_true_iff.mp read with simple | style
  · have names : Sessions.entryName cmd ∈ (["has-session", "list-sessions", "list-windows",
        "list-panes", "display-message"].map bytes) := List.contains_iff_mem.mp simple
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at names
    rcases names with h | h | h | h | h
    all_goals simp only [h, true_or, or_true]
  · simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none, List.any_cons, List.any_nil,
      Bool.or_false, Bool.not_eq_true, Bool.or_eq_false_iff] at style
    have noMarks : Sessions.has cmd 'm' = false ∧ Sessions.has cmd 'M' = false ∧ Sessions.has cmd 'l' = false := by
      have raw := style.2
      cases m : Sessions.has cmd 'm' <;> cases n : Sessions.has cmd 'M' <;> cases l : Sessions.has cmd 'l' <;>
        simp [m, n, l] at raw ⊢
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨style.1.1.1, style.1.1.2, style.1.2, noMarks.1, noMarks.2.1, noMarks.2.2⟩))))

theorem checkedStep_frame (st : State) (cmd : Parse.Cmd) (step : Step) (same : step.state = st) :
    (Sessions.checkedStep st cmd step).state = st := by
  rw [Sessions.checkedStep_eq]
  split
  · exact sessionBoundary_frame st cmd step same
  · rfl

theorem groupCommand_readonly_none (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (h : Sessions.entryName cmd = bytes "has-session" ∨
      Sessions.entryName cmd = bytes "list-sessions" ∨
      Sessions.entryName cmd = bytes "list-windows" ∨
      Sessions.entryName cmd = bytes "list-panes" ∨
      Sessions.entryName cmd = bytes "display-message" ∨
      Sessions.entryName cmd = bytes "select-pane") :
    Sessions.groupCommand (Sessions.entryName cmd) g st inv cmd = none := by
  unfold Sessions.groupCommand
  rcases h with name | name | name | name | name | name
  all_goals
    rw [name]
    by_cases hA : (!st.sessions.any (·.group.isSome)) = true <;>
      simp [hA, bytes_beq, bytes_eq_iff]

theorem groupedExecutor_readonly_eq (st : State) (name : String)
    (h : name = "list-panes" ∨ name = "display-message" ∨ name = "select-pane") :
    Panes.groupedExecutor st name = Panes.executor name := by
  unfold Panes.groupedExecutor
  split
  · rfl
  · rcases h with rfl | rfl | rfl <;> rfl

theorem familyStep_raw_readonly {params : Params} {full : Full} {inv : Invocation} {cmd : Parse.Cmd}
    {check : Bool} {result : Step} (read : isFamilyReadOnly cmd = true)
    (ran : familyStep params full inv cmd check = some result) : result.state = full.state := by
  let g := givenForCommand params full inv cmd
  rcases family_read_names read with name | name | name | name | name | ⟨name, get, noSet, mark, unmark, last⟩
  · have found : Sessions.command (bytes "has-session") = some Sessions.hasSession := by
      unfold Sessions.command
      simp [bytes_beq, List.find?_cons]
    have noGrp := groupCommand_readonly_none (givenForCommand params full inv cmd) full.state inv cmd (Or.inl name)
    rw [name] at noGrp
    have raw : result.state = full.state := by
      unfold familyStep at ran
      cases check with
      | true =>
        simp only [ite_true, Sessions.runWithGroups_eq, Sessions.run, name, noGrp, found,
          Option.map_some, Option.orElse] at ran
        cases ran
        exact checkedStep_frame _ _ _ (hasSession_raw_frame _ _ _ _)
      | false =>
        simp only [Bool.false_eq_true, ite_false, runSessionUnchecked, name, noGrp, found,
          Option.map_some, Option.orElse] at ran
        cases ran
        exact sessionBoundary_frame _ _ _ (hasSession_raw_frame _ _ _ _)
    exact raw
  · have found : Sessions.command (bytes "list-sessions") = some Sessions.listSessions := by
      unfold Sessions.command
      simp [bytes_beq, List.find?_cons]
    have noGrp := groupCommand_readonly_none (givenForCommand params full inv cmd) full.state inv cmd (Or.inr (Or.inl name))
    rw [name] at noGrp
    unfold familyStep at ran
    cases check with
    | true =>
      simp only [ite_true, Sessions.runWithGroups_eq, Sessions.run, name, noGrp, found,
        Option.map_some, Option.orElse] at ran
      cases ran
      exact checkedStep_frame _ _ _ (listSessions_raw_frame _ _ _ _)
    | false =>
      simp only [Bool.false_eq_true, ite_false, runSessionUnchecked, name, noGrp, found,
        Option.map_some, Option.orElse] at ran
      cases ran
      exact sessionBoundary_frame _ _ _ (listSessions_raw_frame _ _ _ _)
  · have found : Sessions.command (bytes "list-windows") = some Sessions.listWindows := by
      unfold Sessions.command
      simp [bytes_beq, List.find?_cons]
    have noGrp := groupCommand_readonly_none (givenForCommand params full inv cmd) full.state inv cmd (Or.inr (Or.inr (Or.inl name)))
    rw [name] at noGrp
    unfold familyStep at ran
    cases check with
    | true =>
      simp only [ite_true, Sessions.runWithGroups_eq, Sessions.run, name, noGrp, found,
        Option.map_some, Option.orElse] at ran
      cases ran
      exact checkedStep_frame _ _ _ (listWindows_raw_frame _ _ _ _)
    | false =>
      simp only [Bool.false_eq_true, ite_false, runSessionUnchecked, name, noGrp, found,
        Option.map_some, Option.orElse] at ran
      cases ran
      exact sessionBoundary_frame _ _ _ (listWindows_raw_frame _ _ _ _)
  · have absent : Sessions.command (bytes "list-panes") = none := by
      unfold Sessions.command
      simp [bytes_beq, List.find?_cons]
    have noGrp := groupCommand_readonly_none (givenForCommand params full inv cmd) full.state inv cmd (Or.inr (Or.inr (Or.inr (Or.inl name))))
    rw [name] at noGrp
    have paneName : Panes.entryName cmd = bytes "list-panes" := name
    have decoded : Panes.textOf (Panes.entryName cmd) = "list-panes" := by
      rw [paneName]
      decide +kernel
    have paneEq : Panes.runWithGroups (givenForCommand params full inv cmd) full.state inv cmd =
        Panes.run (givenForCommand params full inv cmd) full.state inv cmd := by
      simp [Panes.runWithGroups, Panes.run, groupedExecutor_readonly_eq _ _ (Or.inl decoded)]
    unfold familyStep at ran
    cases check with
    | true =>
      simp only [ite_true, Sessions.runWithGroups_eq, Sessions.run, name, noGrp, absent,
        Option.map_none, Option.orElse, paneEq] at ran
      exact Panes.run_observation_state ran (Or.inl decoded)
    | false =>
      simp only [Bool.false_eq_true, ite_false, runSessionUnchecked, name, noGrp, absent,
        Option.map_none, Option.orElse, paneEq] at ran
      exact Panes.run_observation_state ran (Or.inl decoded)
  · have absent : Sessions.command (bytes "display-message") = none := by
      unfold Sessions.command
      simp [bytes_beq, List.find?_cons]
    have noGrp := groupCommand_readonly_none (givenForCommand params full inv cmd) full.state inv cmd (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl name)))))
    rw [name] at noGrp
    have paneName : Panes.entryName cmd = bytes "display-message" := name
    have decoded : Panes.textOf (Panes.entryName cmd) = "display-message" := by
      rw [paneName]
      decide +kernel
    have paneEq : Panes.runWithGroups (givenForCommand params full inv cmd) full.state inv cmd =
        Panes.run (givenForCommand params full inv cmd) full.state inv cmd := by
      simp [Panes.runWithGroups, Panes.run, groupedExecutor_readonly_eq _ _ (Or.inr (Or.inl decoded))]
    unfold familyStep at ran
    cases check with
    | true =>
      simp only [ite_true, Sessions.runWithGroups_eq, Sessions.run, name, noGrp, absent,
        Option.map_none, Option.orElse, paneEq] at ran
      exact Panes.run_observation_state ran (Or.inr decoded)
    | false =>
      simp only [Bool.false_eq_true, ite_false, runSessionUnchecked, name, noGrp, absent,
        Option.map_none, Option.orElse, paneEq] at ran
      exact Panes.run_observation_state ran (Or.inr decoded)
  · have absent : Sessions.command (bytes "select-pane") = none := by
      unfold Sessions.command
      simp [bytes_beq, List.find?_cons]
    have noGrp := groupCommand_readonly_none (givenForCommand params full inv cmd) full.state inv cmd (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr name)))))
    rw [name] at noGrp
    have paneName : Panes.entryName cmd = bytes "select-pane" := name
    have decoded : Panes.textOf (Panes.entryName cmd) = "select-pane" := by
      rw [paneName]
      decide +kernel
    have paneEq : Panes.runWithGroups (givenForCommand params full inv cmd) full.state inv cmd =
        Panes.run (givenForCommand params full inv cmd) full.state inv cmd := by
      simp [Panes.runWithGroups, Panes.run, groupedExecutor_readonly_eq _ _ (Or.inr (Or.inr decoded))]
    have same (c : Char) : Panes.has cmd c = Sessions.has cmd c := by cases cmd; rfl
    have flagSame (c : Char) : Panes.flag cmd c = Sessions.flag cmd c := by cases cmd; rfl
    unfold familyStep at ran
    cases check with
    | true =>
      simp only [ite_true, Sessions.runWithGroups_eq, Sessions.run, name, noGrp, absent,
        Option.map_none, Option.orElse, paneEq] at ran
      exact Panes.run_style_query_state ran decoded ((same _).trans get) ((flagSame _).trans noSet)
        ((same _).trans last) ((same _).trans mark) ((same _).trans unmark)
    | false =>
      simp only [Bool.false_eq_true, ite_false, runSessionUnchecked, name, noGrp, absent,
        Option.map_none, Option.orElse, paneEq] at ran
      exact Panes.run_style_query_state ran decoded ((same _).trans get) ((flagSame _).trans noSet)
        ((same _).trans last) ((same _).trans mark) ((same _).trans unmark)

theorem client_detailed_raw_frame (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (read : isClientReadOnly (Sessions.entryName cmd) = true) {result : Clients.Result st}
    (ran : Clients.runDetailed g st inv cmd = some result) : result.change.state = st := by
  have names : Sessions.entryName cmd ∈
      (["list-clients", "list-commands", "show-messages", "start-server"].map bytes) := List.contains_iff_mem.mp read
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at names
  have run : Clients.run g st inv cmd = some (result.step inv) := by simp only [Clients.run, ran, Option.map_some]
  rcases names with name | name | name | name
  · exact Clients.list_clients_readonly name run
  · rw [Clients.run_list_commands_dispatch _ _ _ _ name] at run
    exact congrArg Step.state (Option.some.inj run).symm |>.trans (listCommands_raw_frame _ _ _ _)
  · have handled : Clients.handles (bytes "show-messages") = true := by decide +kernel
    have decoded : (String.fromUTF8? (ByteArray.mk (bytes "show-messages").toArray)).getD "" =
      "show-messages" := by decide +kernel
    simp only [Clients.runDetailed, name, handled, Bool.not_true, Bool.false_eq_true, ite_false, decoded] at ran
    split at ran
    · cases ran
      rfl
    · split at ran
      · cases ran
        rfl
      · split at ran <;> cases ran <;> rfl
  · have handled : Clients.handles (bytes "start-server") = true := by decide +kernel
    have decoded : (String.fromUTF8? (ByteArray.mk (bytes "start-server").toArray)).getD "" =
      "start-server" := by decide +kernel
    simp only [Clients.runDetailed, name, handled, Bool.not_true, Bool.false_eq_true, ite_false, decoded] at ran
    split at ran <;> cases ran <;> rfl

end Tmuxspec.Server.Exec
