import Tmuxspec.Server.Witness

namespace Tmuxspec.Server.Witness

open Parse (bytes)
open Tmuxspec.Server

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

theorem fastBuild_eq (ops : Parse.BuildOps) (ctx : Parse.Ctx) (fuel : Nat) :
    (∀ noAlias cursor current raw,
      fastCommands ops ctx noAlias cursor current raw fuel =
        Parse.Build.commands ops ctx noAlias cursor current raw) ∧
    (∀ noAlias cursor group args,
      fastCommand ops ctx noAlias cursor group args fuel =
        Parse.Build.command ops ctx noAlias cursor group args) ∧
    (∀ noAlias cursor args,
      fastArguments ops ctx noAlias cursor args fuel =
        Parse.Build.arguments ops ctx noAlias cursor args) := by
  induction fuel with
  | zero => exact ⟨fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨ihCmds, ihCmd, ihArgs⟩ := ih
    refine ⟨?_, ?_, ?_⟩
    · intro noAlias cursor current raw
      rw [Parse.Build.commands.eq_def]
      cases raw with
      | nil => rfl
      | cons head rest =>
        obtain ⟨line, args⟩ := head
        simp only [fastCommands, ihCmd, ihCmds]; rfl
    · intro noAlias cursor group args
      rw [Parse.Build.command.eq_def]
      simp only [fastCommand, ihCmds, ihArgs]; rfl
    · intro noAlias cursor args
      rw [Parse.Build.arguments.eq_def]
      cases args with
      | nil => rfl
      | cons head rest =>
        cases head with
        | text text => simp only [fastArguments, ihArgs]
        | block raw => simp only [fastArguments, ihCmds, ihArgs]

theorem buildParsed_eq_fastBuilder (fuel : Nat) :
    Queue.buildParsed = fastBuilder fuel := by
  funext ctx env firstGroup raw
  exact ((fastBuild_eq (Parse.buildOps ctx) ctx fuel).1 ctx.flags.noAlias
    ⟨env, ctx.firstLine, firstGroup⟩ none raw).symm

theorem boot_eq_fastBoot (params : Exec.Params) (fuel : Nat) :
    Exec.boot params =
      { Exec.boot params with inputs := { (Exec.boot params).inputs with build := fastBuilder fuel } } := by
  unfold Exec.boot
  simp only [buildParsed_eq_fastBuilder fuel]

theorem witnessQueueInputs_eq_fast (fuel : Nat) :
    witnessQueueInputs = { witnessQueueInputs with build := fastBuilder fuel } := by
  unfold witnessQueueInputs
  simp only [buildParsed_eq_fastBuilder fuel]

theorem witnessState_wellFormed : Server.WellFormed witnessState :=
  @of_decide_eq_true (Server.WellFormed witnessState) (Sessions.decideState witnessState) (by decide +kernel)

theorem witnessFull_wellFormed : Exec.WellFormed witnessFull := by
  refine ⟨witnessState_wellFormed, ?_,
    ⟨by simp [witnessFull, Buffers.Store.namesDistinct],
     by simp [witnessFull, Buffers.Store.liveOrdersDistinct]⟩, trivial⟩
  intro id
  change id ∈ witnessEnvironment.sessions ↔ id ∈ witnessState.sessions.map Session.id
  simp [witnessEnvironment, witnessState, devSession, opsSession]

theorem witnessState_ungrouped : Exec.Ungrouped witnessState := by
  intro s hs
  simp only [witnessState, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl <;> rfl

theorem witnessFull_fullInvariant : Exec.FullInvariant witnessFull :=
  ⟨witnessFull_wellFormed,
    Groups.allUngrouped_groupsOK witnessState_ungrouped,
    Groups.allUngrouped_synchronized witnessState_ungrouped⟩

theorem witnessState_paneCountsFit : Panes.PaneCountsFit witnessState := by
  intro w hw
  simp only [witnessState, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl <;> decide

theorem witnessState_sessions_shape :
    witnessState.sessions.map (fun s => (s.id, s.name, s.links.map Winlink.index,
      s.links.map Winlink.window, s.current, s.lastWindows)) =
      [(0, bytes "dev", [0, 1, 3], [0, 1, 1], 0, [1, 3]),
       (1, bytes "ops", [0], [1], 0, [])] := by
  decide +kernel

theorem witnessState_windows_shape :
    witnessState.windows.map (fun w => (w.id, w.name, w.panes.map Pane.id)) =
      [(0, bytes "editor", [0, 1]), (1, bytes "shared", [2])] := by
  decide +kernel

theorem witnessState_client_mark_shape :
    witnessState.clients.map (fun c => (c.name, c.session, c.control)) =
      [(bytes "ctl", some 0, true)] ∧
    witnessState.marked = some ⟨0, 0, 0⟩ := by
  decide +kernel

def envValue (env : Env.Environment) (name : String) : Option Bytes :=
  (Env.environ_find env (Env.cstr name)).bind fun e => e.value.map (·.data)

theorem witnessState_options_env_shape :
    (Options.options_get_string witnessCatalog witnessState.options .globalSession (bytes "@role")).toOption =
      some (bytes "api") ∧
    (Options.options_get_number witnessCatalog witnessState.options (.session 0) (bytes "status")).toOption =
      some 0 ∧
    envValue witnessFull.environment.global "EDITOR" = some (bytes "nvim") ∧
    (witnessFull.environment.sessions[0]?.bind (fun e => envValue e "ENV")) = some (bytes "staging") ∧
    (Options.get witnessCatalog witnessState.options .globalSession (bytes "after-split-window")).isSome = true ∧
    (Options.get witnessCatalog witnessState.options (.session 1) (bytes "alert-bell")).isSome = true := by
  decide +kernel

theorem not_wellFormed_of_bad_mark {st : State} {m : Mark}
    (hm : st.marked = some m)
    (bad : (st.sessions.any fun s => s.id == m.session &&
      s.links.any fun l => l.index == m.index &&
        st.windows.any fun w => w.id == l.window && (w.panes.map Pane.id).contains m.pane) = false) :
    ¬ Server.WellFormed st := by
  intro wf
  obtain ⟨s, hs, l, hl, w, hw, es, el, ew, hp⟩ := wf.markedPane m hm
  have hTrue : (st.sessions.any fun s => s.id == m.session &&
      s.links.any fun l => l.index == m.index &&
        st.windows.any fun w => w.id == l.window && (w.panes.map Pane.id).contains m.pane) = true :=
    List.any_eq_true.mpr ⟨s, hs, Bool.and_eq_true_iff.mpr ⟨by simp [es],
      List.any_eq_true.mpr ⟨l, hl, Bool.and_eq_true_iff.mpr ⟨by simp [el],
        List.any_eq_true.mpr ⟨w, hw, Bool.and_eq_true_iff.mpr ⟨by simp [ew],
          List.contains_iff_mem.mpr hp⟩⟩⟩⟩⟩⟩
  rw [bad] at hTrue
  cases hTrue

theorem not_wellFormed_of_dup_lastWindows {st : State} {id a : Nat}
    (h : (sessionById st id).map Session.lastWindows = some [a, a]) : ¬ Server.WellFormed st := by
  intro wf
  cases hs : sessionById st id with
  | none => simp [hs] at h
  | some s =>
    simp [hs] at h
    have nd := (wf.sessionsValid s (List.mem_of_find?_eq_some hs)).lastWindows.1
    rw [h] at nd
    simp at nd

theorem not_groupedInputException_of_name {g : Given} {st : State} {inv : Invocation} {cmd : Parse.Cmd}
    (h1 : Sessions.entryName cmd ≠ bytes "new-session")
    (h2 : Sessions.entryName cmd ≠ bytes "new-window")
    (h3 : Sessions.entryName cmd ≠ bytes "link-window")
    (h4 : Sessions.entryName cmd ≠ bytes "move-window")
    (h5 : Sessions.entryName cmd ≠ bytes "kill-window") :
    ¬ Groups.GroupedInputException g st inv cmd := by
  rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩)
  · exact h1 h
  · exact h2 h
  · exact h3 h
  · exact h4 h
  · exact h5 h

theorem not_groupedExceptional_of_ungrouped {g : Given} {st : State} {inv : Invocation} {cmd : Parse.Cmd}
    (un : st.sessions.any (·.group.isSome) = false)
    (plain : Panes.Plain st cmd) :
    ¬ Panes.GroupedExceptional g st inv cmd := by
  unfold Panes.GroupedExceptional Panes.GroupedExceptionalRaw
  rintro (exc | ⟨hasGrp, _⟩)
  · exact Panes.not_exceptional_of plain exc
  · rw [un] at hasGrp
    cases hasGrp

theorem not_queueWellFormed_of_sourceDepth {q : Queue.QueueData} {key : Option Nat}
    (bad : (Queue.get q.sourceDepth key).getD 0 ≠ q.openSources key) :
    ¬ q.WellFormed ∧ ¬ Exec.QueueOK q := by
  have hNotWf : ¬ q.WellFormed := fun wf => bad (wf.sourceDepth key)
  exact ⟨hNotWf, fun ok => hNotWf ok.1⟩

theorem mapM_ok_eq (xs : List α) (f : α → β) :
    xs.mapM (m := Except Exec.Diagnostic) (fun x => Except.ok (f x)) = Except.ok (xs.map f) := by
  induction xs with
  | nil => rfl
  | cons a t ih =>
    simp only [List.mapM_cons, List.map_cons, ih, pure, Except.pure, bind, Except.bind]

theorem prepare_ok_direct (full : Exec.Full) (name : Bytes) (rest : List Bytes)
    (hEnds : ∀ b ∈ name :: rest, Parse.Build.argumentEnd b = (false, some b))
    (hAlias : (Parse.Build.aliasFor (Exec.parserContext full) name).isNone = true)
    (i : Nat) (hLook : Parse.lookup Parse.table name = .ok i)
    (hCov : (match Parse.table[i]? with
      | none => true
      | some e => match Exec.coverageFor e.name with | some (.outside _) => false | _ => true) = true)
    (hParse : (Parse.parseCmd Parse.table 0 0 ((name :: rest).map Parse.Value.text)).isOk = true) :
    Exec.prepare full (name :: rest) = .ok (directCmd (name :: rest)) := by
  have hSplit : Parse.splitArguments 0 (name :: rest) = [(0, .text name :: rest.map Parse.RawArg.text)] := by
    unfold Parse.splitArguments
    rw [Panes.splitPlainArguments 0 (name :: rest) [] hEnds]
    rfl
  unfold Exec.prepare directCmd
  simp only [hSplit, hAlias, hLook, ite_true, pure, Except.pure, bind, Except.bind,
    List.mapM_map, Function.comp_def, mapM_ok_eq]
  cases hp : Parse.parseCmd Parse.table 0 0 (Parse.Value.text name :: rest.map Parse.Value.text) with
  | error e => simp [List.map_cons, hp, Except.isOk, Except.toBool] at hParse
  | ok c =>
    cases hTab : Parse.table[i]? with
    | none => simp [hp, Except.toOption]
    | some e =>
      simp only [hTab] at hCov
      cases hC : Exec.coverageFor e.name with
      | none => simp [hC, hp, Except.toOption]
      | some cov =>
        simp only [hC] at hCov
        cases cov with
        | outside _ => cases hCov
        | modelled | partly _ => simp [hC, hp, Except.toOption]

theorem outcome_eq_outside {x : Exec.Outcome} {r : Bytes}
    (h : (match x with | .outside s => s == r | .step _ | .rejected _ => false) = true) : x = .outside r := by
  cases x with
  | step _ | rejected _ => cases h
  | outside s =>
    simp only [beq_iff_eq] at h
    rw [h]

theorem queueResult_eq_outside {x : Queue.Result} {r : Bytes}
    (h : (match x with | .outside s => s == r | .done _ | .blocked _ | .exhausted => false) = true) :
    x = .outside r := by
  cases x with
  | done _ | blocked _ | exhausted => cases h
  | outside s =>
    simp only [beq_iff_eq] at h
    rw [h]

theorem reply_eq_outside {x : Exec.Reply} {r : Bytes}
    (h : (match x with | .outside s => s == r | _ => false) = true) : x = .outside r := by
  cases x with
  | outside s =>
    simp only [beq_iff_eq] at h
    rw [h]
  | ok | client _ | command _ _ | rejected _ | state _ | coverage | bad => cases h

theorem witnessState_noGroups : witnessState.sessions.any (·.group.isSome) = false := by
  decide +kernel

theorem witnessSplit_prepare : Exec.prepare witnessFull splitArgv = .ok splitCmd :=
  prepare_ok_direct witnessFull _ _ (by decide +kernel) (by decide +kernel) 82
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem witnessSplit_inputSafe :
    Exec.InputSafe Panes.GroupedExceptional witnessParams witnessFull witnessInv splitArgv := by
  intro cmd hPrep
  rw [witnessSplit_prepare] at hPrep
  cases hPrep
  rintro (hGrp | hPane)
  · exact not_groupedInputException_of_name (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) hGrp
  · exact not_groupedExceptional_of_ungrouped witnessState_noGroups (.inl (by decide +kernel)) hPane

theorem witnessSplit_net_redundant_closed :
    Exec.ValidOutcome (Exec.dispatchUnchecked witnessParams witnessFull witnessInv splitArgv) ∧
      Exec.dispatch witnessParams witnessFull witnessInv splitArgv =
        Exec.dispatchUnchecked witnessParams witnessFull witnessInv splitArgv :=
  Exec.net_redundant_closed witnessFull_fullInvariant witnessState_paneCountsFit witnessSplit_inputSafe

theorem witnessSplit_dispatch_concrete :
    ∃ res,
      Exec.dispatch witnessParams witnessFull witnessInv splitArgv = .step res ∧
      Exec.dispatch witnessParams witnessFull witnessInv splitArgv =
        Exec.dispatchUnchecked witnessParams witnessFull witnessInv splitArgv ∧
      Exec.WellFormed res.full ∧
      res.status = .ok ∧
      res.full.state.windows.map (fun w => (w.id, w.panes.map Pane.id)) =
        [(0, [0, 1, 3]), (1, [2])] := by
  obtain ⟨hValid, hEq⟩ := witnessSplit_net_redundant_closed
  have hCheck : (match Exec.dispatchUnchecked witnessParams witnessFull witnessInv splitArgv with
      | .step res => res.status == .ok &&
          res.full.state.windows.map (fun w => (w.id, w.panes.map Pane.id)) == [(0, [0, 1, 3]), (1, [2])]
      | .outside _ | .rejected _ => false) = true := by
    decide +kernel
  cases hRun : Exec.dispatchUnchecked witnessParams witnessFull witnessInv splitArgv with
  | outside _ | rejected _ => simp [hRun] at hCheck
  | step res =>
    simp only [hRun, Bool.and_eq_true, beq_iff_eq] at hCheck
    obtain ⟨hOk, hPanes⟩ := hCheck
    exact ⟨res, hEq.trans hRun, hEq.trans hRun, hValid res hRun, hOk, hPanes⟩

theorem witnessSelectLayout_prepare : Exec.prepare witnessFull selectLayoutArgv = .ok selectLayoutCmd :=
  prepare_ok_direct witnessFull _ _ (by decide +kernel) (by decide +kernel) 63
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem witnessSelectLayout_inputSafe :
    Exec.InputSafe Panes.GroupedExceptional witnessParams witnessFull witnessInv selectLayoutArgv := by
  intro cmd hPrep
  rw [witnessSelectLayout_prepare] at hPrep
  cases hPrep
  rintro (hGrp | hPane)
  · exact not_groupedInputException_of_name (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) hGrp
  · exact not_groupedExceptional_of_ungrouped witnessState_noGroups (.inl (by decide +kernel)) hPane

theorem witnessSelectLayout_net_redundant_closed :
    Exec.ValidOutcome (Exec.dispatchUnchecked witnessParams witnessFull witnessInv selectLayoutArgv) ∧
      Exec.dispatch witnessParams witnessFull witnessInv selectLayoutArgv =
        Exec.dispatchUnchecked witnessParams witnessFull witnessInv selectLayoutArgv :=
  Exec.net_redundant_closed witnessFull_fullInvariant witnessState_paneCountsFit witnessSelectLayout_inputSafe

def rootDir : Cell → Option Dir
  | .node d _ _ _ => some d
  | .pane _ _ _ => none

theorem witnessSelectLayout_dispatch_concrete :
    ∃ res,
      Exec.dispatch witnessParams witnessFull witnessInv selectLayoutArgv = .step res ∧
      Exec.dispatch witnessParams witnessFull witnessInv selectLayoutArgv =
        Exec.dispatchUnchecked witnessParams witnessFull witnessInv selectLayoutArgv ∧
      Exec.WellFormed res.full ∧
      res.status = .ok ∧
      (windowById witnessState 0).map (fun w => rootDir w.layout.root) = some (some .lr) ∧
      (windowById res.full.state 0).map (fun w => (w.panes.map Pane.id, rootDir w.layout.root)) =
        some ([0, 1], some .tb) := by
  obtain ⟨hValid, hEq⟩ := witnessSelectLayout_net_redundant_closed
  have hBefore : (windowById witnessState 0).map (fun w => rootDir w.layout.root) = some (some .lr) := by
    decide +kernel
  have hCheck : (match Exec.dispatchUnchecked witnessParams witnessFull witnessInv selectLayoutArgv with
      | .step res => res.status == .ok &&
          (windowById res.full.state 0).map (fun w => (w.panes.map Pane.id, rootDir w.layout.root)) ==
            some ([0, 1], some .tb)
      | .outside _ | .rejected _ => false) = true := by
    decide +kernel
  cases hRun : Exec.dispatchUnchecked witnessParams witnessFull witnessInv selectLayoutArgv with
  | outside _ | rejected _ => simp [hRun] at hCheck
  | step res =>
    simp only [hRun, Bool.and_eq_true, beq_iff_eq] at hCheck
    obtain ⟨hOk, hLay⟩ := hCheck
    exact ⟨res, hEq.trans hRun, hEq.trans hRun, hValid res hRun, hOk, hBefore, hLay⟩

theorem witnessSwapAcross_prepare : Exec.prepare witnessFull swapAcrossArgv = .ok swapAcrossCmd :=
  prepare_ok_direct witnessFull _ _ (by decide +kernel) (by decide +kernel) 85
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

example : ¬ Panes.Plain witnessState swapAcrossCmd ∧
    Exec.ValidOutcome (Exec.dispatchUnchecked witnessParams witnessFull witnessInv swapAcrossArgv) ∧
    Exec.dispatch witnessParams witnessFull witnessInv swapAcrossArgv =
      Exec.dispatchUnchecked witnessParams witnessFull witnessInv swapAcrossArgv := by
  refine ⟨by decide +kernel, Exec.net_redundant_closed_plain witnessFull_wellFormed witnessState_ungrouped
    witnessState_paneCountsFit ?_⟩
  intro cmd parsed
  cases Except.ok.inj (parsed.symm.trans witnessSwapAcross_prepare)
  decide +kernel

theorem witnessSwapAcross_inputSafe :
    Exec.InputSafe Panes.GroupedExceptional witnessParams witnessFull witnessInv swapAcrossArgv := by
  intro cmd parsed
  have same := Except.ok.inj (parsed.symm.trans witnessSwapAcross_prepare)
  subst cmd
  intro exceptional
  rcases exceptional with session | pane
  · rcases session with ⟨name, _⟩ | ⟨name, _⟩ | ⟨name, _⟩ | ⟨name, _⟩ | ⟨name, _⟩ <;>
      exact absurd name (by decide +kernel)
  · have raw := (Panes.groupedExceptional_ungrouped witnessState_ungrouped).mp pane
    exact (by decide +kernel : ¬ Panes.Exceptional
      (Exec.givenForCommand witnessParams witnessFull witnessInv swapAcrossCmd)
      witnessState witnessInv swapAcrossCmd) raw

theorem witnessSwapAcross_unchecked_hides_mark :
    (match Exec.dispatchUnchecked witnessParams witnessFull witnessInv swapAcrossArgv with
    | .step result => result.status == .ok && (findMark result.full.state).isNone &&
      result.full.state.displacedMark.isSome &&
      @decide (Server.WellFormed result.full.state) (Sessions.decideState result.full.state)
    | .outside _ | .rejected _ => false) = true := by
  decide +kernel

theorem witnessSwapAcross_dispatch_hides_mark :
    (match Exec.dispatch witnessParams witnessFull witnessInv swapAcrossArgv with
    | .step result => result.status == .ok && (findMark result.full.state).isNone
    | .outside _ | .rejected _ => false) = true := by
  decide +kernel

theorem witnessSplit_panes_ordinary :
    ¬ Panes.Exceptional witnessGiven witnessState witnessInv splitCmd :=
  Panes.not_exceptional_of (.inl (by decide +kernel))

theorem witnessSplit_run_wellFormed_all :
    ∃ r, Panes.run witnessGiven witnessState witnessInv splitCmd = some r ∧
      Server.WellFormed r.state ∧ r.status = .ok ∧
      r.state.windows.map (fun w => (w.id, w.panes.map Pane.id)) = [(0, [0, 1, 3]), (1, [2])] := by
  have hCheck : (match Panes.run witnessGiven witnessState witnessInv splitCmd with
      | some r => r.status == .ok &&
          r.state.windows.map (fun w => (w.id, w.panes.map Pane.id)) == [(0, [0, 1, 3]), (1, [2])]
      | none => false) = true := by
    decide +kernel
  cases hRun : Panes.run witnessGiven witnessState witnessInv splitCmd with
  | none => simp [hRun] at hCheck
  | some r =>
    simp only [hRun, Bool.and_eq_true, beq_iff_eq] at hCheck
    obtain ⟨hOk, hPanes⟩ := hCheck
    exact ⟨r, rfl,
      Panes.run_wellFormed_all witnessFull_wellFormed.server witnessState_ungrouped
        witnessState_paneCountsFit hRun witnessSplit_panes_ordinary,
      hOk, hPanes⟩

theorem witnessKillPane_panes_ordinary :
    ¬ Panes.Exceptional witnessGiven witnessState witnessInv killPaneCmd :=
  Panes.not_exceptional_of (.inl (by decide +kernel))

theorem witnessKillPane_run_wellFormed_all :
    ∃ r, Panes.run witnessGiven witnessState witnessInv killPaneCmd = some r ∧
      Server.WellFormed r.state ∧ r.status = .ok ∧
      r.state.windows.map (fun w => (w.id, w.panes.map Pane.id)) = [(0, [0]), (1, [2])] := by
  have hCheck : (match Panes.run witnessGiven witnessState witnessInv killPaneCmd with
      | some r => r.status == .ok &&
          r.state.windows.map (fun w => (w.id, w.panes.map Pane.id)) == [(0, [0]), (1, [2])]
      | none => false) = true := by
    decide +kernel
  cases hRun : Panes.run witnessGiven witnessState witnessInv killPaneCmd with
  | none => simp [hRun] at hCheck
  | some r =>
    simp only [hRun, Bool.and_eq_true, beq_iff_eq] at hCheck
    obtain ⟨hOk, hPanes⟩ := hCheck
    exact ⟨r, rfl,
      Panes.run_wellFormed_all witnessFull_wellFormed.server witnessState_ungrouped
        witnessState_paneCountsFit hRun witnessKillPane_panes_ordinary,
      hOk, hPanes⟩

theorem witnessSwapSame_panes_ordinary :
    ¬ Panes.Exceptional witnessGiven witnessState witnessInv swapSameCmd := by
  decide +kernel

theorem witnessSwapSame_run_wellFormed_all :
    ∃ r, Panes.run witnessGiven witnessState witnessInv swapSameCmd = some r ∧
      Server.WellFormed r.state ∧ r.status = .ok ∧
      r.state.windows.map (fun w => (w.id, w.panes.map Pane.id)) = [(0, [1, 0]), (1, [2])] := by
  have hCheck : (match Panes.run witnessGiven witnessState witnessInv swapSameCmd with
      | some r => r.status == .ok &&
          r.state.windows.map (fun w => (w.id, w.panes.map Pane.id)) == [(0, [1, 0]), (1, [2])]
      | none => false) = true := by
    decide +kernel
  cases hRun : Panes.run witnessGiven witnessState witnessInv swapSameCmd with
  | none => simp [hRun] at hCheck
  | some r =>
    simp only [hRun, Bool.and_eq_true, beq_iff_eq] at hCheck
    obtain ⟨hOk, hPanes⟩ := hCheck
    exact ⟨r, rfl,
      Panes.run_wellFormed_all witnessFull_wellFormed.server witnessState_ungrouped
        witnessState_paneCountsFit hRun witnessSwapSame_panes_ordinary,
      hOk, hPanes⟩

theorem witnessSwapAcross_panes_not_exceptional :
    ¬ Panes.Exceptional witnessGiven witnessState witnessInv swapAcrossCmd := by
  decide +kernel

theorem witnessSwapAcross_panes_wellFormed :
    (match Panes.run witnessGiven witnessState witnessInv swapAcrossCmd with
    | some result => result.status == .ok && (findMark result.state).isNone &&
      @decide (Server.WellFormed result.state) (Sessions.decideState result.state)
    | none => false) = true := by
  decide +kernel

theorem witnessNewSession_safe :
    ¬ Sessions.Exceptional witnessGiven witnessState witnessInv newSessionCmd := by
  unfold Sessions.Exceptional
  decide +kernel

theorem witnessNewSession_raw_wellFormed :
    let step := Sessions.raw witnessGiven witnessState witnessInv newSessionCmd
    Server.WellFormed step.state ∧ step.status = .ok ∧
      step.state.sessions.map Session.name = [bytes "dev", bytes "ops", bytes "qa"] := by
  have hWf := Sessions.raw_wellFormed witnessFull_wellFormed.server witnessNewSession_safe
  have hCheck : let step := Sessions.raw witnessGiven witnessState witnessInv newSessionCmd
      step.status = .ok ∧
      step.state.sessions.map Session.name = [bytes "dev", bytes "ops", bytes "qa"] := by
    decide +kernel
  exact ⟨hWf, hCheck.1, hCheck.2⟩

theorem witnessMoveWindow_safe :
    ¬ Sessions.Exceptional witnessGiven witnessState witnessInv moveWindowCmd := by
  unfold Sessions.Exceptional
  decide +kernel

theorem witnessMoveWindow_raw_wellFormed :
    let step := Sessions.raw witnessGiven witnessState witnessInv moveWindowCmd
    Server.WellFormed step.state ∧ step.status = .ok ∧
      (sessionById step.state 0).map (fun s => s.links.map Winlink.index) = some [0, 1, 4] := by
  have hWf := Sessions.raw_wellFormed witnessFull_wellFormed.server witnessMoveWindow_safe
  have hCheck : let step := Sessions.raw witnessGiven witnessState witnessInv moveWindowCmd
      step.status = .ok ∧
      (sessionById step.state 0).map (fun s => s.links.map Winlink.index) = some [0, 1, 4] := by
    decide +kernel
  exact ⟨hWf, hCheck.1, hCheck.2⟩

theorem witnessKillWindow_safe :
    ¬ Sessions.Exceptional witnessGiven witnessState witnessInv killWindowCmd := by
  unfold Sessions.Exceptional
  decide +kernel

theorem witnessKillWindow_raw_wellFormed :
    let step := Sessions.raw witnessGiven witnessState witnessInv killWindowCmd
    Server.WellFormed step.state ∧ step.status = .ok ∧
      step.state.windows.map Window.id = [1] ∧ step.state.marked = none := by
  have hWf := Sessions.raw_wellFormed witnessFull_wellFormed.server witnessKillWindow_safe
  have hCheck : let step := Sessions.raw witnessGiven witnessState witnessInv killWindowCmd
      step.status = .ok ∧ step.state.windows.map Window.id = [1] ∧ step.state.marked = none := by
    decide +kernel
  exact ⟨hWf, hCheck.1, hCheck.2.1, hCheck.2.2⟩

theorem witnessNewWindow_safe :
    ¬ Sessions.Exceptional witnessGiven witnessState witnessInv newWindowCmd := by
  unfold Sessions.Exceptional
  decide +kernel

theorem witnessNewWindow_raw_wellFormed :
    let step := Sessions.raw witnessGiven witnessState witnessInv newWindowCmd
    Server.WellFormed step.state ∧ step.status = .ok ∧
      step.state.windows.map Window.id = [0, 1, 2] := by
  have hWf := Sessions.raw_wellFormed witnessFull_wellFormed.server witnessNewWindow_safe
  have hCheck : let step := Sessions.raw witnessGiven witnessState witnessInv newWindowCmd
      step.status = .ok ∧ step.state.windows.map Window.id = [0, 1, 2] := by
    decide +kernel
  exact ⟨hWf, hCheck.1, hCheck.2⟩

theorem witnessMoveRenumber_exceptional :
    Sessions.Exceptional witnessGiven witnessState witnessInv moveWindowRenumberCmd := by
  unfold Sessions.Exceptional
  decide +kernel

theorem witnessMoveRenumber_raw_fails_wf :
    let step := Sessions.raw witnessGiven witnessState witnessInv moveWindowRenumberCmd
    step.status = .ok ∧
      (sessionById step.state 0).map Session.lastWindows = some [1, 1] ∧
      ¬ Server.WellFormed step.state := by
  have hCheck : let step := Sessions.raw witnessGiven witnessState witnessInv moveWindowRenumberCmd
      step.status = .ok ∧ (sessionById step.state 0).map Session.lastWindows = some [1, 1] := by
    decide +kernel
  exact ⟨hCheck.1, hCheck.2, not_wellFormed_of_dup_lastWindows hCheck.2⟩

theorem witnessQueueParams_preservesAll :
    Queue.PreservesAll witnessQueueParams Server.WellFormed := by
  refine ⟨(fun _ _ _ _ _ h => by cases h), ?_⟩
  intro exec hExec st q prep inv step data wf ran
  have eq : exec = Exec.queueDelegate witnessParams witnessQueueInputs witnessFull.keys :=
    Option.some.inj hExec.symm
  subst eq
  exact Exec.queueDelegate_preserves witnessParams witnessQueueInputs witnessFull.keys wf ran

theorem witnessSplit_runText_preserves_all :
    (Queue.runText witnessQueueParams witnessQState (some 0) splitText).Holds Server.WellFormed :=
  Queue.runText_preserves_all witnessQueueParams Server.WellFormed witnessQueueParams_preservesAll
    witnessQState (some 0) splitText witnessFull_wellFormed.server

theorem witnessSplit_runText_concrete :
    ∃ next,
      Queue.runText witnessQueueParams witnessQState (some 0) splitText = .done next ∧
      Server.WellFormed next.state ∧
      next.state.windows.map (fun w => (w.id, w.panes.map Pane.id)) = [(0, [0, 1, 3]), (1, [2])] ∧
      (Queue.get next.queue.hookCounts (.globalSession, bytes "after-split-window")).map Hooks.Count.fires =
        some 1 ∧
      envValue next.queue.environment.global "SPLIT_HOOK" = some (bytes "fired") := by
  have hHolds := witnessSplit_runText_preserves_all
  have hCheck : (match Queue.runText witnessQueueParams witnessQState (some 0) splitText with
      | .done next =>
          next.state.windows.map (fun w => (w.id, w.panes.map Pane.id)) == [(0, [0, 1, 3]), (1, [2])] &&
          (Queue.get next.queue.hookCounts (.globalSession, bytes "after-split-window")).map Hooks.Count.fires ==
            some 1 &&
          envValue next.queue.environment.global "SPLIT_HOOK" == some (bytes "fired")
      | _ => false) = true := by
    unfold witnessQueueParams
    rw [witnessQueueInputs_eq_fast 24]
    decide +kernel
  cases hRun : Queue.runText witnessQueueParams witnessQState (some 0) splitText with
  | blocked _ | outside _ | exhausted => simp [hRun] at hCheck
  | done next =>
    rw [hRun] at hHolds
    simp only [hRun, Bool.and_eq_true, beq_iff_eq, and_assoc] at hCheck
    obtain ⟨hPanes, hCount, hEnv⟩ := hCheck
    exact ⟨next, rfl, hHolds, hPanes, hCount, hEnv⟩

theorem witnessSource_runText_concrete :
    ∃ next,
      Queue.runText witnessQueueParams witnessQState (some 0) sourceFileText = .done next ∧
      Server.WellFormed next.state ∧
      envValue next.queue.environment.global "SOURCED" = some (bytes "yes") := by
  have hHolds := Queue.runText_preserves_all witnessQueueParams Server.WellFormed
    witnessQueueParams_preservesAll witnessQState (some 0) sourceFileText witnessFull_wellFormed.server
  have hCheck : (match Queue.runText witnessQueueParams witnessQState (some 0) sourceFileText with
      | .done next => envValue next.queue.environment.global "SOURCED" == some (bytes "yes")
      | _ => false) = true := by
    unfold witnessQueueParams
    rw [witnessQueueInputs_eq_fast 24]
    decide +kernel
  cases hRun : Queue.runText witnessQueueParams witnessQState (some 0) sourceFileText with
  | blocked _ | outside _ | exhausted => simp [hRun] at hCheck
  | done next =>
    rw [hRun] at hHolds
    simp only [hRun, beq_iff_eq] at hCheck
    exact ⟨next, rfl, hHolds, hCheck⟩

def uncheckedQueueParams : Queue.Params :=
  { witnessQueueParams with
    execQueued := none
    exec := fun st inv argv =>
      match Exec.dispatchUnchecked witnessParams { witnessFull with state := st } inv argv with
      | .step r => some (Exec.asStep r)
      | .outside _ | .rejected _ => none }

theorem witnessSwapAcross_unchecked_runText_hides_mark :
    (match Queue.runText uncheckedQueueParams witnessQState (some 0) swapAcrossText with
    | .done next => (findMark next.state).isNone && next.state.displacedMark.isSome &&
      @decide (Server.WellFormed next.state) (Sessions.decideState next.state)
    | _ => false) = true := by
  unfold uncheckedQueueParams witnessQueueParams
  rw [witnessQueueInputs_eq_fast 24]
  decide +kernel

theorem uncheckedQueueParams_not_preservesAll :
    ¬ Queue.PreservesAll uncheckedQueueParams Server.WellFormed := by
  intro preserves
  have checked : (match Exec.dispatchUnchecked witnessParams witnessFull witnessInv moveWindowRenumberArgv with
    | .step result => (sessionById result.full.state 0).map Session.lastWindows == some [1, 1]
    | .outside _ | .rejected _ => false) = true := by decide +kernel
  cases ran : Exec.dispatchUnchecked witnessParams witnessFull witnessInv moveWindowRenumberArgv with
  | outside _ | rejected _ => simp [ran] at checked
  | step result =>
    simp only [ran, beq_iff_eq] at checked
    have delegate : uncheckedQueueParams.exec witnessState witnessInv moveWindowRenumberArgv =
        some (Exec.asStep result) := by
      change (match Exec.dispatchUnchecked witnessParams witnessFull witnessInv moveWindowRenumberArgv with
        | .step r => some (Exec.asStep r)
        | .outside _ | .rejected _ => none) = some (Exec.asStep result)
      rw [ran]
    exact (not_wellFormed_of_dup_lastWindows checked)
      (preserves.1 _ _ _ _ witnessState_wellFormed delegate)

theorem witnessSwapAcross_guarded_runText_hides_mark :
    (match Queue.runText witnessQueueParams witnessQState (some 0) swapAcrossText with
    | .done next => (findMark next.state).isNone && next.state.displacedMark.isSome
    | _ => false) = true := by
  unfold witnessQueueParams
  rw [witnessQueueInputs_eq_fast 24]
  decide +kernel

theorem witnessSplit_execRunText_queueWellFormed :
    ∃ next,
      Exec.runText witnessParams witnessQueueInputs witnessQueueState (some 0) splitText = .done next ∧
      Exec.QueueOK next.queue ∧
      (Queue.get next.queue.hookCounts (.globalSession, bytes "after-split-window")).map Hooks.Count.fires =
        some 1 ∧
      envValue next.queue.environment.global "SPLIT_HOOK" = some (bytes "fired") := by
  have hOk := Exec.runText_queueWellFormed witnessParams witnessQueueInputs witnessQueueState
    (some 0) splitText (Exec.queued_queueOK witnessFull)
  have hCheck : (match Exec.runText witnessParams witnessQueueInputs witnessQueueState (some 0) splitText with
      | .done next =>
          (Queue.get next.queue.hookCounts (.globalSession, bytes "after-split-window")).map Hooks.Count.fires ==
            some 1 &&
          envValue next.queue.environment.global "SPLIT_HOOK" == some (bytes "fired")
      | _ => false) = true := by
    rw [witnessQueueInputs_eq_fast 24]
    decide +kernel
  cases hRun : Exec.runText witnessParams witnessQueueInputs witnessQueueState (some 0) splitText with
  | blocked _ | outside _ | rejected _ | exhausted => simp [hRun] at hCheck
  | done next =>
    rw [hRun] at hOk
    simp only [hRun, Bool.and_eq_true, beq_iff_eq] at hCheck
    obtain ⟨hCount, hEnv⟩ := hCheck
    exact ⟨next, rfl, hOk, hCount, hEnv⟩

theorem witnessWaitFor_execRunText_queueWellFormed :
    ∃ q,
      Exec.runText witnessParams witnessQueueInputs witnessQueueState (some 0) waitForLockText = .blocked q ∧
      Server.WellFormed q.state ∧
      Exec.QueueOK q.queue ∧
      q.queue.allItems.length = 1 ∧
      q.queue.waitRefs.length = 1 ∧
      (Queue.get q.queue.channels (bytes "gate")).map (fun ch => (ch.locked, ch.lockers.length)) =
        some (true, 1) := by
  have hOk := Exec.runText_queueWellFormed witnessParams witnessQueueInputs witnessQueueState
    (some 0) waitForLockText (Exec.queued_queueOK witnessFull)
  have hWf := Exec.runText_wellFormed witnessParams witnessQueueInputs witnessQueueState
    (some 0) waitForLockText witnessFull_wellFormed.server
  have hCheck : (match Exec.runText witnessParams witnessQueueInputs witnessQueueState (some 0) waitForLockText with
      | .blocked q =>
          q.queue.allItems.length == 1 && q.queue.waitRefs.length == 1 &&
          (Queue.get q.queue.channels (bytes "gate")).map (fun ch => (ch.locked, ch.lockers.length)) ==
            some (true, 1)
      | _ => false) = true := by
    rw [witnessQueueInputs_eq_fast 24]
    decide +kernel
  cases hRun : Exec.runText witnessParams witnessQueueInputs witnessQueueState (some 0) waitForLockText with
  | done _ | outside _ | rejected _ | exhausted => simp [hRun] at hCheck
  | blocked q =>
    rw [hRun] at hOk hWf
    simp only [hRun, Bool.and_eq_true, beq_iff_eq, and_assoc] at hCheck
    obtain ⟨hItems, hWaits, hChan⟩ := hCheck
    exact ⟨q, rfl, hWf.server, hOk, hItems, hWaits, hChan⟩

theorem witnessAlert_execRunAlertInput_queueWellFormed :
    ∃ q after,
      Exec.runText witnessParams witnessQueueInputs witnessQueueState (some 0) waitForLockText = .blocked q ∧
      Exec.runAlertInput witnessParams witnessQueueInputs q alertBellInput = .blocked after ∧
      Exec.QueueOK after.queue ∧
      (sessionById after.state 0).map (fun s => (Alerts.mask s 1, Alerts.mask s 3)) = some (1, 1) ∧
      (sessionById after.state 1).map (fun s => Alerts.mask s 0) = some 1 ∧
      (Queue.get after.queue.hookCounts (.session 1, bytes "alert-bell")).map Hooks.Count.fires = some 1 ∧
      envValue after.queue.environment.global "ALERT_BELL" = some (bytes "fired") ∧
      envValue after.queue.environment.global "SOURCED" = some (bytes "yes") ∧
      after.queue.waitRefs.length = 1 := by
  have hCheck : (match Exec.runText witnessParams witnessQueueInputs witnessQueueState (some 0) waitForLockText with
      | .blocked q =>
        match Exec.runAlertInput witnessParams witnessQueueInputs q alertBellInput with
        | .blocked after =>
            (sessionById after.state 0).map (fun s => (Alerts.mask s 1, Alerts.mask s 3)) == some (1, 1) &&
            (sessionById after.state 1).map (fun s => Alerts.mask s 0) == some 1 &&
            (Queue.get after.queue.hookCounts (.session 1, bytes "alert-bell")).map Hooks.Count.fires == some 1 &&
            envValue after.queue.environment.global "ALERT_BELL" == some (bytes "fired") &&
            envValue after.queue.environment.global "SOURCED" == some (bytes "yes") &&
            after.queue.waitRefs.length == 1
        | _ => false
      | _ => false) = true := by
    rw [witnessQueueInputs_eq_fast 24]
    decide +kernel
  obtain ⟨q, hWait, hWf, hOk, _, _, _⟩ := witnessWaitFor_execRunText_queueWellFormed
  rw [hWait] at hCheck
  have hAlertOk := Exec.runAlertInput_queueWellFormed witnessParams witnessQueueInputs q alertBellInput hWf hOk
  cases hAlert : Exec.runAlertInput witnessParams witnessQueueInputs q alertBellInput with
  | done _ | outside _ | rejected _ | exhausted => simp [hAlert] at hCheck
  | blocked after =>
    rw [hAlert] at hAlertOk
    simp only [hAlert, Bool.and_eq_true, beq_iff_eq, and_assoc] at hCheck
    obtain ⟨hM0, hM1, hCnt, hBell, hSrc, hW⟩ := hCheck
    exact ⟨q, after, hWait, hAlert, hAlertOk, hM0, hM1, hCnt, hBell, hSrc, hW⟩

theorem witnessExe_queueWellFormed : witnessExe.QueueWellFormed :=
  Exec.exe_queueWellFormed witnessParams witnessExeRequests

theorem witnessExe_concrete :
    witnessExe.full.state.sessions.map (fun s => (s.id, s.name, s.links.map Winlink.window)) =
      [(0, bytes "dev", [0, 1]), (1, bytes "ops", [1])] ∧
    witnessExe.full.state.windows.map (fun w => (w.id, w.name, w.panes.map Pane.id)) =
      [(0, bytes "editor", [0, 1]), (1, bytes "shared", [2])] ∧
    witnessExe.full.state.clients.map (fun c => (c.name, c.session, c.control)) =
      [(bytes "ctl", some 0, true)] ∧
    witnessExe.full.state.marked = some ⟨0, 0, 0⟩ ∧
    (Queue.get witnessExe.queue.queue.hookCounts (.globalSession, bytes "@ping")).map Hooks.Count.fires =
      some 1 ∧
    envValue witnessExe.full.environment.global "PING_HOOK" = some (bytes "fired") ∧
    envValue witnessExe.full.environment.global "SOURCED" = some (bytes "yes") ∧
    (sessionById witnessExe.full.state 0).map (fun s => Alerts.mask s 1) = some 1 ∧
    (sessionById witnessExe.full.state 1).map (fun s => Alerts.mask s 0) = some 1 ∧
    (Queue.get witnessExe.queue.queue.channels (bytes "gate")).map (fun ch => (ch.locked, ch.lockers.length)) =
      some (true, 1) ∧
    witnessExe.queue.queue.waitRefs.length = 1 ∧
    (Queue.get witnessExe.queue.queue.sourceDepth (some 0)).getD 0 = 0 := by
  have hCheck :
      (let exe := witnessExe
       exe.full.state.sessions.map (fun s => (s.id, s.name, s.links.map Winlink.window)) ==
         [(0, bytes "dev", [0, 1]), (1, bytes "ops", [1])] &&
       exe.full.state.windows.map (fun w => (w.id, w.name, w.panes.map Pane.id)) ==
         [(0, bytes "editor", [0, 1]), (1, bytes "shared", [2])] &&
       exe.full.state.clients.map (fun c => (c.name, c.session, c.control)) ==
         [(bytes "ctl", some 0, true)] &&
       exe.full.state.marked == some ⟨0, 0, 0⟩ &&
       (Queue.get exe.queue.queue.hookCounts (.globalSession, bytes "@ping")).map Hooks.Count.fires ==
         some 1 &&
       envValue exe.full.environment.global "PING_HOOK" == some (bytes "fired") &&
       envValue exe.full.environment.global "SOURCED" == some (bytes "yes") &&
       (sessionById exe.full.state 0).map (fun s => Alerts.mask s 1) == some 1 &&
       (sessionById exe.full.state 1).map (fun s => Alerts.mask s 0) == some 1 &&
       (Queue.get exe.queue.queue.channels (bytes "gate")).map (fun ch => (ch.locked, ch.lockers.length)) ==
         some (true, 1) &&
       exe.queue.queue.waitRefs.length == 1 &&
       (Queue.get exe.queue.queue.sourceDepth (some 0)).getD 0 == 0) = true := by
    unfold witnessExe
    rw [boot_eq_fastBoot witnessParams 24]
    decide +kernel
  simp only [Bool.and_eq_true, beq_iff_eq, and_assoc] at hCheck
  exact hCheck

def startupQueueState : Exec.QueueState :=
  { witnessQueueState with queue := { witnessQueueState.queue with cfgFinished := false } }

theorem startupQueueState_wf_not_queueOK :
    startupQueueState.queue.WellFormed ∧ ¬ Exec.QueueOK startupQueueState.queue := by
  have hBase := (Exec.queued_queueOK witnessFull).1
  refine ⟨⟨hBase.distinct, hBase.contexts, hBase.waiters, hBase.foreground, hBase.sourceDepth,
    hBase.events, hBase.queueKeys, hBase.channelKeys, hBase.idBound, hBase.jobIds, hBase.jobBound,
    hBase.jobContexts, hBase.tailFresh, hBase.nonFreshCommand, hBase.uniqueWaits, hBase.sourceJobs⟩,
    fun ok => by cases ok.2⟩

theorem startupSource_runText_breaks_queueOK :
    ∃ bad,
      Exec.runText witnessParams witnessQueueInputs startupQueueState (some 0) sourceFileText = .done bad ∧
      (Queue.get bad.queue.sourceDepth (some 0)).getD 0 = 1 ∧
      bad.queue.openSources (some 0) = 0 ∧
      ¬ bad.queue.WellFormed ∧
      ¬ Exec.QueueOK bad.queue := by
  have hCheck : (match Exec.runText witnessParams witnessQueueInputs startupQueueState (some 0) sourceFileText with
      | .done bad =>
          (Queue.get bad.queue.sourceDepth (some 0)).getD 0 == 1 &&
          bad.queue.openSources (some 0) == 0
      | _ => false) = true := by
    rw [witnessQueueInputs_eq_fast 24]
    decide +kernel
  cases hRun : Exec.runText witnessParams witnessQueueInputs startupQueueState (some 0) sourceFileText with
  | blocked _ | outside _ | rejected _ | exhausted => simp [hRun] at hCheck
  | done bad =>
    simp only [hRun, Bool.and_eq_true, beq_iff_eq] at hCheck
    obtain ⟨hD, hO⟩ := hCheck
    have hBad := not_queueWellFormed_of_sourceDepth (q := bad.queue) (key := some 0)
      (by rw [hD, hO]; decide)
    exact ⟨bad, rfl, hD, hO, hBad.1, hBad.2⟩

theorem startupAlert_runAlertInput_breaks_queueOK :
    ∃ bad,
      Exec.runAlertInput witnessParams witnessQueueInputs startupQueueState alertBellInput = .done bad ∧
      (Queue.get bad.queue.sourceDepth (some 0)).getD 0 = 1 ∧
      bad.queue.openSources (some 0) = 0 ∧
      ¬ bad.queue.WellFormed ∧
      ¬ Exec.QueueOK bad.queue := by
  have hCheck : (match Exec.runAlertInput witnessParams witnessQueueInputs startupQueueState alertBellInput with
      | .done bad =>
          (Queue.get bad.queue.sourceDepth (some 0)).getD 0 == 1 &&
          bad.queue.openSources (some 0) == 0
      | _ => false) = true := by
    rw [witnessQueueInputs_eq_fast 24]
    decide +kernel
  cases hRun : Exec.runAlertInput witnessParams witnessQueueInputs startupQueueState alertBellInput with
  | blocked _ | outside _ | rejected _ | exhausted => simp [hRun] at hCheck
  | done bad =>
    simp only [hRun, Bool.and_eq_true, beq_iff_eq] at hCheck
    obtain ⟨hD, hO⟩ := hCheck
    have hBad := not_queueWellFormed_of_sourceDepth (q := bad.queue) (key := some 0)
      (by rw [hD, hO]; decide)
    exact ⟨bad, rfl, hD, hO, hBad.1, hBad.2⟩

def startupExe : Exec.Exe :=
  { witnessExe with queue := { witnessExe.queue with queue := { witnessExe.queue.queue with cfgFinished := false } } }

theorem startupExe_wf_not_queueWellFormed :
    startupExe.queue.queue.WellFormed ∧ ¬ startupExe.QueueWellFormed := by
  have hBase := witnessExe_queueWellFormed.1
  refine ⟨⟨hBase.distinct, hBase.contexts, hBase.waiters, hBase.foreground, hBase.sourceDepth,
    hBase.events, hBase.queueKeys, hBase.channelKeys, hBase.idBound, hBase.jobIds, hBase.jobBound,
    hBase.jobContexts, hBase.tailFresh, hBase.nonFreshCommand, hBase.uniqueWaits, hBase.sourceJobs⟩,
    fun ok => by cases ok.2.1⟩

theorem startupExe_step_breaks_queueWellFormed :
    let next := (Exec.step startupExe (.text none sourceFileText)).1
    (Queue.get next.queue.queue.sourceDepth none).getD 0 = 1 ∧
      next.queue.queue.openSources none = 0 ∧
      ¬ next.queue.queue.WellFormed ∧
      ¬ next.QueueWellFormed := by
  have hCheck :
      (let next := (Exec.step startupExe (.text none sourceFileText)).1
       (Queue.get next.queue.queue.sourceDepth none).getD 0 == 1 &&
       next.queue.queue.openSources none == 0) = true := by
    unfold startupExe witnessExe
    rw [boot_eq_fastBoot witnessParams 24]
    decide +kernel
  simp only [Bool.and_eq_true, beq_iff_eq] at hCheck
  have hBad := not_queueWellFormed_of_sourceDepth
    (q := (Exec.step startupExe (.text none sourceFileText)).1.queue.queue)
    (key := none) (by rw [hCheck.1, hCheck.2]; decide)
  exact ⟨hCheck.1, hCheck.2, hBad.1, fun ok => hBad.1 ok.1⟩

theorem witnessExe_swapAcross_hides_mark :
    let next := (Exec.step witnessExe (.run none swapAcrossArgv)).1
    (findMark next.full.state).isNone = true ∧ next.full.state.displacedMark.isSome = true := by
  unfold witnessExe
  rw [boot_eq_fastBoot witnessParams 24]
  decide +kernel

theorem witnessQueueState_queueStateOK :
    Exec.QueueStateOK witnessQueueState.state witnessQueueState.queue :=
  Exec.queued_queueStateOK witnessFull

theorem witnessWaitFor_execRunText_queueStateOK :
    ∃ q,
      Exec.runText witnessParams witnessQueueInputs witnessQueueState (some 0) waitForLockText = .blocked q ∧
      Server.WellFormed q.state ∧
      Exec.QueueStateOK q.state q.queue ∧
      q.queue.allItems.length = 1 ∧
      q.queue.waitRefs.length = 1 := by
  have hOk := Exec.runText_queueStateOK witnessParams witnessQueueInputs witnessQueueState
    (some 0) waitForLockText (fun cid h => by cases Option.some.inj h; decide) witnessQueueState_queueStateOK
  obtain ⟨q, hWait, hWf, _, hItems, hWaits, _⟩ := witnessWaitFor_execRunText_queueWellFormed
  rw [hWait] at hOk
  exact ⟨q, hWait, hWf, hOk, hItems, hWaits⟩

theorem witnessAlert_execRunAlertInput_queueStateOK :
    ∃ q after,
      Exec.runText witnessParams witnessQueueInputs witnessQueueState (some 0) waitForLockText = .blocked q ∧
      Exec.runAlertInput witnessParams witnessQueueInputs q alertBellInput = .blocked after ∧
      Exec.QueueStateOK after.state after.queue ∧
      after.queue.waitRefs.length = 1 := by
  obtain ⟨q, hWait, hWf, hOkQ, _, _⟩ := witnessWaitFor_execRunText_queueStateOK
  obtain ⟨q', after, hWait', hAlert, _, _, _, _, _, _, hRefs⟩ := witnessAlert_execRunAlertInput_queueWellFormed
  have hEq : q = q' := by
    have h := hWait.symm.trans hWait'
    cases h; rfl
  subst hEq
  have hOkA := Exec.runAlertInput_queueStateOK witnessParams witnessQueueInputs q alertBellInput hWf hOkQ
  rw [hAlert] at hOkA
  exact ⟨q, after, hWait, hAlert, hOkA, hRefs⟩

theorem witnessExe_disconnect_queueWellFormed :
    let next := (Exec.step witnessExe (.disconnect 0)).1
    next.QueueWellFormed ∧
      next.full.state.clients = [] ∧
      next.queue.queue.waitRefs = [] ∧
      next.queue.queue.jobs = [] ∧
      Queue.items next.queue.queue (some 0) = [] := by
  have hWf : Server.WellFormed witnessExe.full.state :=
    (Exec.exe_reachable witnessParams witnessExeRequests).wellFormed.server
  have hQOk := Exec.exe_step_queueWellFormed witnessExe_queueWellFormed hWf (.disconnect 0)
  have hCheck :
      (let next := (Exec.step witnessExe (.disconnect 0)).1
       next.full.state.clients.isEmpty &&
       next.queue.queue.waitRefs.isEmpty &&
       next.queue.queue.jobs.isEmpty &&
       (Queue.items next.queue.queue (some 0)).isEmpty) = true := by
    unfold witnessExe
    rw [boot_eq_fastBoot witnessParams 24]
    decide +kernel
  simp only [Bool.and_eq_true, List.isEmpty_iff, and_assoc] at hCheck
  exact ⟨hQOk, hCheck.1, hCheck.2.1, hCheck.2.2.1, hCheck.2.2.2⟩

theorem deadClientQueueState_queueOK_not_queueStateOK :
    Exec.QueueOK deadClientQueueState.queue ∧
      ¬ Exec.QueueStateOK deadClientQueueState.state deadClientQueueState.queue := by
  refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, rfl⟩, fun h => ?_⟩
  · simp [deadClientQueueState, Queue.QueueData.allItems]
  · intro it hit cmd hB
    simp only [deadClientQueueState, Queue.QueueData.allItems, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.mem_singleton] at hit
    subst hit; cases hB
  · intro _ _ hCh; cases hCh
  · intro _ hJ; cases hJ
  · intro key
    cases key <;> simp [deadClientQueueState, witnessQueueState, Exec.queued, Queue.get,
      Queue.QueueData.openSources, Queue.QueueData.allItems, Queue.sourceCallbackFor, deadClientItem]
  · intro _ hW; cases hW
  · simp [deadClientQueueState]
  · simp [deadClientQueueState, witnessQueueState, Exec.queued]
  · intro it hit
    simp only [deadClientQueueState, Queue.QueueData.allItems, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.mem_singleton] at hit
    subst hit; decide +kernel
  · simp [deadClientQueueState, witnessQueueState, Exec.queued]
  · intro _ hJ; cases hJ
  · intro _ hJ; cases hJ
  · intro e he it hit
    simp only [deadClientQueueState, List.mem_singleton] at he
    subst he; cases hit
  · intro it hit hPh
    simp only [deadClientQueueState, Queue.QueueData.allItems, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.mem_singleton] at hit
    subst hit; exact (hPh rfl).elim
  · simp [deadClientQueueState, witnessQueueState, Exec.queued, Queue.QueueData.waitRefs]
  · intro _ hJ; cases hJ
  · have hLt := h.2.2.liveQueues 1 [deadClientItem] (by simp [deadClientQueueState]) (List.cons_ne_nil _ _)
    have hLen : deadClientQueueState.state.clients.length = 1 := rfl
    omega

def witnessDisplaySub : Queue.QState :=
  Queue.textInput witnessQueueParams witnessQState (some 0) displayText

def witnessDisplayItem : Queue.Item :=
  match witnessDisplaySub.queue.queues with
  | [(_, [it])] => it
  | _ => { id := 0, context := 0, client := none, body := .callback .noop }

def witnessDisplayCmd : Queue.Command :=
  match witnessDisplayItem.body with
  | .command cmd => cmd
  | .callback _ => { argv := [], group := 0, line := 0 }

def witnessDisplayPrep : Queue.Prepared :=
  match Queue.prepare witnessQueueParams witnessDisplaySub.state
      (Queue.begun witnessQueueParams witnessDisplaySub witnessDisplayItem)
      witnessDisplayItem witnessDisplayCmd
      (witnessQueueParams.metadata witnessDisplayCmd.name) with
  | .ok (_, prep, _, _) => prep
  | .error _ => { client := none, targetClient := none, target := {}, parent := witnessDisplayItem, command := witnessDisplayCmd }

def witnessDisplayDel : Step × Queue.QueueData :=
  (Queue.delegated witnessQueueParams witnessDisplaySub.state
    (Queue.begun witnessQueueParams witnessDisplaySub witnessDisplayItem)
    witnessDisplayPrep
    (Queue.invocationFor witnessQueueParams witnessDisplaySub.state
      (Queue.begun witnessQueueParams witnessDisplaySub witnessDisplayItem)
      witnessDisplayItem)).getD
    ({ state := witnessDisplaySub.state }, witnessDisplaySub.queue)

theorem witnessDisplay_queues :
    witnessDisplaySub.queue.queues = [(some 0, [witnessDisplayItem])] := by
  have hShape : witnessDisplaySub.queue.queues.map (fun e => (e.1, e.2.length)) = [(some 0, 1)] := by
    unfold witnessDisplaySub witnessQueueParams
    rw [witnessQueueInputs_eq_fast 24]
    decide +kernel
  unfold witnessDisplayItem
  cases hQ : witnessDisplaySub.queue.queues with
  | nil => rw [hQ] at hShape; cases hShape
  | cons e rest =>
    cases rest with
    | cons _ _ => simp [hQ] at hShape
    | nil =>
      obtain ⟨k, xs⟩ := e
      cases xs with
      | nil => simp [hQ] at hShape
      | cons it tl =>
        cases tl with
        | cons _ _ => simp [hQ] at hShape
        | nil =>
          simp only [hQ, List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq, and_true] at hShape
          have hK : k = some 0 := hShape.1
          subst hK
          rfl

theorem witnessDisplay_item_fresh_body :
    witnessDisplayItem.phase = .fresh ∧
    witnessDisplayItem.body = .command witnessDisplayCmd ∧
    (witnessDisplayItem.client.isSome && (Queue.clientAt witnessDisplaySub.state witnessDisplayItem.client).isNone) = false := by
  have hPh : witnessDisplayItem.phase = .fresh := by
    unfold witnessDisplayItem witnessDisplaySub witnessQueueParams
    rw [witnessQueueInputs_eq_fast 24]
    decide +kernel
  have hAl : (witnessDisplayItem.client.isSome && (Queue.clientAt witnessDisplaySub.state witnessDisplayItem.client).isNone) = false := by
    unfold witnessDisplayItem witnessDisplaySub witnessQueueParams
    rw [witnessQueueInputs_eq_fast 24]
    decide +kernel
  have hIsCmd : (match witnessDisplayItem.body with | .command _ => true | .callback _ => false) = true := by
    unfold witnessDisplayItem witnessDisplaySub witnessQueueParams
    rw [witnessQueueInputs_eq_fast 24]
    decide +kernel
  refine ⟨hPh, ?_, hAl⟩
  unfold witnessDisplayCmd
  cases hB : witnessDisplayItem.body with
  | command cmd => rfl
  | callback cb => rw [hB] at hIsCmd; cases hIsCmd

theorem witnessDisplay_prepare_eq :
    Queue.prepare witnessQueueParams witnessDisplaySub.state
      (Queue.begun witnessQueueParams witnessDisplaySub witnessDisplayItem)
      witnessDisplayItem witnessDisplayCmd
      (witnessQueueParams.metadata witnessDisplayCmd.name) =
    .ok (Queue.begun witnessQueueParams witnessDisplaySub witnessDisplayItem, witnessDisplayPrep,
      Queue.invocationFor witnessQueueParams witnessDisplaySub.state
        (Queue.begun witnessQueueParams witnessDisplaySub witnessDisplayItem) witnessDisplayItem, false) := by
  unfold witnessDisplayPrep
  unfold Queue.prepare
  dsimp only
  have hMeta :
      (witnessQueueParams.metadata witnessDisplayCmd.name).targetClient = some 'c' ∧
      (witnessQueueParams.metadata witnessDisplayCmd.name).clientCanFail = true ∧
      (witnessQueueParams.metadata witnessDisplayCmd.name).source = none := by
    unfold witnessDisplayCmd witnessDisplayItem witnessDisplaySub witnessQueueParams
    rw [witnessQueueInputs_eq_fast 24]
    decide +kernel
  obtain ⟨_, hCanFail, hNoSrc⟩ := hMeta
  rw [hCanFail, hNoSrc]
  have hSrcEq :
      Queue.targetFor witnessQueueParams (toFind witnessQueueParams.given witnessDisplaySub.state)
        (Queue.invocationFor witnessQueueParams witnessDisplaySub.state
          (Queue.begun witnessQueueParams witnessDisplaySub witnessDisplayItem) witnessDisplayItem)
        (Find.findClient (toFind witnessQueueParams.given witnessDisplaySub.state)
          ⟨(Queue.invocationFor witnessQueueParams witnessDisplaySub.state
              (Queue.begun witnessQueueParams witnessDisplaySub witnessDisplayItem) witnessDisplayItem).client,
           (Queue.invocationFor witnessQueueParams witnessDisplaySub.state
              (Queue.begun witnessQueueParams witnessDisplaySub witnessDisplayItem) witnessDisplayItem).current⟩
          ((witnessQueueParams.metadata witnessDisplayCmd.name).targetClient.bind witnessDisplayCmd.flag))
        witnessDisplayCmd none =
      .ok ((Find.fromClient (toFind witnessQueueParams.given witnessDisplaySub.state)
        (Find.findClient (toFind witnessQueueParams.given witnessDisplaySub.state)
          ⟨(Queue.invocationFor witnessQueueParams witnessDisplaySub.state
              (Queue.begun witnessQueueParams witnessDisplaySub witnessDisplayItem) witnessDisplayItem).client,
           (Queue.invocationFor witnessQueueParams witnessDisplaySub.state
              (Queue.begun witnessQueueParams witnessDisplaySub witnessDisplayItem) witnessDisplayItem).current⟩
          ((witnessQueueParams.metadata witnessDisplayCmd.name).targetClient.bind witnessDisplayCmd.flag)) {}).getD {}, none, false) := rfl
  rw [hSrcEq]
  simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
    Bind.bind, Except.bind, Option.elim_none]
  have hTgt :
      (match Queue.targetFor witnessQueueParams (toFind witnessQueueParams.given witnessDisplaySub.state)
          (Queue.invocationFor witnessQueueParams witnessDisplaySub.state
            (Queue.begun witnessQueueParams witnessDisplaySub witnessDisplayItem) witnessDisplayItem)
          (Find.findClient (toFind witnessQueueParams.given witnessDisplaySub.state)
            ⟨(Queue.invocationFor witnessQueueParams witnessDisplaySub.state
                (Queue.begun witnessQueueParams witnessDisplaySub witnessDisplayItem) witnessDisplayItem).client,
             (Queue.invocationFor witnessQueueParams witnessDisplaySub.state
                (Queue.begun witnessQueueParams witnessDisplaySub witnessDisplayItem) witnessDisplayItem).current⟩
            ((witnessQueueParams.metadata witnessDisplayCmd.name).targetClient.bind witnessDisplayCmd.flag))
          witnessDisplayCmd (witnessQueueParams.metadata witnessDisplayCmd.name).target with
      | .ok (_, none, false) => true
      | _ => false) = true := by
    unfold witnessDisplayCmd witnessDisplayItem witnessDisplaySub witnessQueueParams
    rw [witnessQueueInputs_eq_fast 24]
    decide +kernel
  generalize Queue.targetFor witnessQueueParams (toFind witnessQueueParams.given witnessDisplaySub.state)
      (Queue.invocationFor witnessQueueParams witnessDisplaySub.state
        (Queue.begun witnessQueueParams witnessDisplaySub witnessDisplayItem) witnessDisplayItem)
      (Find.findClient (toFind witnessQueueParams.given witnessDisplaySub.state)
        ⟨(Queue.invocationFor witnessQueueParams witnessDisplaySub.state
            (Queue.begun witnessQueueParams witnessDisplaySub witnessDisplayItem) witnessDisplayItem).client,
         (Queue.invocationFor witnessQueueParams witnessDisplaySub.state
            (Queue.begun witnessQueueParams witnessDisplaySub witnessDisplayItem) witnessDisplayItem).current⟩
        ((witnessQueueParams.metadata witnessDisplayCmd.name).targetClient.bind witnessDisplayCmd.flag))
      witnessDisplayCmd (witnessQueueParams.metadata witnessDisplayCmd.name).target = tgtRes at hTgt ⊢
  cases tgtRes with
  | error _ => cases hTgt
  | ok triple =>
    obtain ⟨t, msg, fl⟩ := triple
    cases msg with
    | some _ => cases hTgt
    | none =>
      cases fl with
      | true => cases hTgt
      | false => rfl

theorem witnessDisplay_plan_done :
    Queue.plan witnessQueueParams witnessDisplaySub.state
      (Queue.begun witnessQueueParams witnessDisplaySub witnessDisplayItem) witnessDisplayPrep = .ok .delegate ∧
    Queue.takeCommandDone witnessQueueParams
      (Queue.begun witnessQueueParams witnessDisplaySub witnessDisplayItem) (some 0) =
      (Queue.begun witnessQueueParams witnessDisplaySub witnessDisplayItem, none) := by
  refine ⟨?_, rfl⟩
  unfold Queue.plan
  have hName : String.fromUTF8! ⟨witnessDisplayPrep.command.name.toArray⟩ = "display-message" := by
    unfold witnessDisplayPrep witnessDisplayCmd witnessDisplayItem witnessDisplaySub witnessQueueParams
    rw [witnessQueueInputs_eq_fast 24]
    decide +kernel
  rw [hName]; rfl

theorem witnessDisplay_delegated_eq :
    Queue.delegated witnessQueueParams witnessDisplaySub.state
      (Queue.begun witnessQueueParams witnessDisplaySub witnessDisplayItem) witnessDisplayPrep
      (Queue.invocationFor witnessQueueParams witnessDisplaySub.state
        (Queue.begun witnessQueueParams witnessDisplaySub witnessDisplayItem) witnessDisplayItem) =
    some witnessDisplayDel := by
  unfold witnessDisplayDel
  cases h : Queue.delegated witnessQueueParams witnessDisplaySub.state
      (Queue.begun witnessQueueParams witnessDisplaySub witnessDisplayItem) witnessDisplayPrep
      (Queue.invocationFor witnessQueueParams witnessDisplaySub.state
        (Queue.begun witnessQueueParams witnessDisplaySub witnessDisplayItem) witnessDisplayItem) with
  | none =>
    have hIsSome : (Queue.delegated witnessQueueParams witnessDisplaySub.state
      (Queue.begun witnessQueueParams witnessDisplaySub witnessDisplayItem) witnessDisplayPrep
      (Queue.invocationFor witnessQueueParams witnessDisplaySub.state
        (Queue.begun witnessQueueParams witnessDisplaySub witnessDisplayItem) witnessDisplayItem)).isSome = true := by
      unfold witnessDisplayPrep witnessDisplayCmd witnessDisplayItem witnessDisplaySub witnessQueueParams
      rw [witnessQueueInputs_eq_fast 24]
      decide +kernel
    simp [h] at hIsSome
  | some _ => rfl

theorem witnessDisplay_delegated_options :
    witnessDisplayDel.1.state.options = witnessState.options ∧
    witnessDisplayDel.1.state.clients = [ctlClient] := by
  have hCheck :
      (let st := witnessDisplayDel.1.state
       st.options == witnessState.options && st.clients == [ctlClient]) = true := by
    unfold witnessDisplayDel witnessDisplayPrep witnessDisplayCmd witnessDisplayItem witnessDisplaySub witnessQueueParams
    rw [witnessQueueInputs_eq_fast 24]
    decide +kernel
  simp only [Bool.and_eq_true, beq_iff_eq] at hCheck
  exact hCheck

theorem witnessDisplay_hook_entries_empty (target : Find.FindState) (owner : Options.Node) (entry : Options.Entry)
    (hOpt : Queue.hookOption witnessDisplayDel.1.state target (bytes "after-display-message") = some (owner, entry)) :
    Options.options_array_items entry = [] := by
  have hFindNode : ∀ node, Options.options_get_only Options.catalog witnessState.options node
      (bytes "after-display-message") = none := by
    intro node
    cases node with
    | server => decide +kernel
    | globalSession => decide +kernel
    | globalWindow => decide +kernel
    | session sid =>
      match sid with
      | 0 => decide +kernel
      | 1 => decide +kernel
      | sid' + 2 =>
        simp [Options.options_get_only, Options.options_entries, Options.nodeTree, witnessState,
          witnessOptions, Options.lookupEntries]
    | window wid =>
      match wid with
      | 0 => decide +kernel
      | 1 => decide +kernel
      | wid' + 2 =>
        simp [Options.options_get_only, Options.options_entries, Options.nodeTree, witnessState,
          witnessOptions, Options.lookupEntries]
    | pane pid =>
      match pid with
      | 0 => decide +kernel
      | 1 => decide +kernel
      | 2 => decide +kernel
      | pid' + 3 =>
        simp [Options.options_get_only, Options.options_entries, Options.nodeTree, witnessState,
          witnessOptions, Options.paneRecord, Options.lookupEntries]
  have hGetNone : ∀ node, Options.get Options.catalog witnessState.options node
      (bytes "after-display-message") = none := by
    intro node
    unfold Options.get
    have hAll : ∀ ns : List Options.Node,
        ns.findSome? (fun o => Options.options_get_only Options.catalog witnessState.options o (bytes "after-display-message")) = none := by
      intro ns
      induction ns with
      | nil => rfl
      | cons a as ih => simp [hFindNode a, ih]
    exact hAll _
  unfold Queue.hookOption at hOpt
  rw [witnessDisplay_delegated_options.1] at hOpt
  dsimp only at hOpt
  rw [hGetNone] at hOpt
  have hPane : target.pane.bind ((fun node => Options.get Options.catalog witnessState.options node (bytes "after-display-message")) ∘ Options.Node.pane) = none := by
    cases target.pane with
    | none => rfl
    | some p => simp [hGetNone]
  have hWin : target.window.bind ((fun node => Options.get Options.catalog witnessState.options node (bytes "after-display-message")) ∘ Options.Node.window) = none := by
    cases target.window with
    | none => rfl
    | some w => simp [hGetNone]
  rw [hPane, hWin] at hOpt
  cases hOpt

theorem witnessDisplay_delegated_props :
    Queue.DelegateSame (Queue.begun witnessQueueParams witnessDisplaySub witnessDisplayItem) witnessDisplayDel.2 ∧
    Queue.extraEvents witnessQueueParams witnessDisplayPrep
      (witnessQueueParams.metadata witnessDisplayCmd.name) witnessDisplayDel.1 = [] ∧
    witnessDisplayDel.1.status = .ok ∧
    witnessDisplayDel.1.lines = [bytes "hi"] ∧
    witnessDisplayDel.1.error = none ∧
    Queue.delegatedEventsList witnessQueueParams witnessDisplaySub.state
      (Queue.recordStep witnessDisplayDel.2 witnessDisplaySub.state witnessDisplayPrep witnessDisplayDel.1)
      witnessDisplayPrep witnessDisplayDel.1 = [] ∧
    Queue.activeHookName witnessDisplayPrep (witnessQueueParams.metadata witnessDisplayCmd.name)
      (Queue.completedAs witnessDisplayDel.1) = some (bytes "after-display-message") := by
  have hQDel : Exec.queueDelegate witnessParams witnessQueueInputs witnessFull.keys witnessDisplaySub.state
      (Queue.begun witnessQueueParams witnessDisplaySub witnessDisplayItem) witnessDisplayPrep
      (Queue.invocationFor witnessQueueParams witnessDisplaySub.state
        (Queue.begun witnessQueueParams witnessDisplaySub witnessDisplayItem) witnessDisplayItem) =
      some (witnessDisplayDel.1, witnessDisplayDel.2) := by
    simpa [Queue.delegated, witnessQueueParams, Exec.queueParams] using witnessDisplay_delegated_eq
  have hSafe := Exec.queueDelegate_safe witnessParams witnessQueueInputs witnessFull.keys hQDel
  have hCheck :
      (let del := witnessDisplayDel
       let beg := Queue.begun witnessQueueParams witnessDisplaySub witnessDisplayItem
       del.2.output == beg.output &&
       del.2.number == beg.number &&
       del.2.capture == beg.capture &&
       (Queue.extraEvents witnessQueueParams witnessDisplayPrep
         (witnessQueueParams.metadata witnessDisplayCmd.name) del.1).isEmpty &&
       del.1.status == .ok &&
       del.1.lines == [bytes "hi"] &&
       del.1.error.isNone &&
       (Queue.delegatedEventsList witnessQueueParams witnessDisplaySub.state
         (Queue.recordStep del.2 witnessDisplaySub.state witnessDisplayPrep del.1)
         witnessDisplayPrep del.1).isEmpty &&
       Queue.activeHookName witnessDisplayPrep (witnessQueueParams.metadata witnessDisplayCmd.name)
         (Queue.completedAs del.1) == some (bytes "after-display-message")) = true := by
    unfold witnessDisplayDel witnessDisplayPrep witnessDisplayCmd witnessDisplayItem witnessDisplaySub witnessQueueParams
    rw [witnessQueueInputs_eq_fast 24]
    decide +kernel
  simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff, Option.isNone_iff_eq_none, and_assoc] at hCheck
  obtain ⟨hOut, hNum, hCap, hEv, hSt, hLn, hEr, hDelEv, hHook⟩ := hCheck
  exact ⟨⟨hSafe.toWorkStill, hSafe.contexts, hSafe.nextId, hSafe.cfgFinished, hOut, hNum, hCap⟩,
    hEv, hSt, hLn, hEr, hDelEv, hHook⟩

theorem prepare_parent_command_witness (p : Queue.Params) (st : State) (q : Queue.QueueData)
    (item : Queue.Item) (cmd : Queue.Command) (metadata : Queue.Metadata)
    {q' : Queue.QueueData} {prep : Queue.Prepared} {inv : Invocation} {failed : Bool}
    (h : Queue.prepare p st q item cmd metadata = .ok (q', prep, inv, failed)) :
    prep.parent = item ∧ prep.command = cmd := by
  unfold Queue.prepare at h
  dsimp only at h
  split at h
  · cases h; exact ⟨rfl, rfl⟩
  · obtain ⟨⟨_, _, _⟩, _, h1⟩ := Queue.except_bind_ok h
    dsimp only at h1
    split at h1
    · cases h1; exact ⟨rfl, rfl⟩
    · obtain ⟨⟨_, _, _⟩, _, h2⟩ := Queue.except_bind_ok h1
      cases h2; exact ⟨rfl, rfl⟩

theorem witnessDisplay_runText_single :
    ∃ next,
      Queue.runText witnessQueueParams witnessQState (some 0) displayText = .done next ∧
      next.state = witnessDisplayDel.1.state ∧
      next.state.clients = [ctlClient] ∧
      next.state.options = witnessState.options ∧
      next.queue.output =
        [⟨some 0, .control, bytes "%begin 0 1 1"⟩,
         ⟨some 0, .control, bytes "hi"⟩,
         ⟨some 0, .control, bytes "%end 0 1 1"⟩] := by
  obtain ⟨hFresh, hBody, hAlive⟩ := witnessDisplay_item_fresh_body
  obtain ⟨hPlan, hNoDone⟩ := witnessDisplay_plan_done
  obtain ⟨hSame, hEv, hStat, hLines, hErr, hDelEv, hHookName⟩ := witnessDisplay_delegated_props
  have hPrepFields := prepare_parent_command_witness _ _ _ _ _ _ witnessDisplay_prepare_eq
  have hOrd : Queue.OrdinaryStep witnessQueueParams witnessDisplaySub (some 0) witnessDisplayItem
      witnessDisplayCmd witnessDisplayPrep witnessDisplayDel.1 witnessDisplayDel.2 := {
    fresh := hFresh
    body := hBody
    alive := hAlive
    parent := hPrepFields.1
    command := hPrepFields.2
    prepared := witnessDisplay_prepare_eq
    choice := hPlan
    noDone := hNoDone
    exec := witnessDisplay_delegated_eq
    same := hSame
    events := hEv
    completed := Or.inl hStat
    noSplitWait := by
      unfold witnessDisplayPrep witnessDisplayCmd witnessDisplayItem witnessDisplaySub witnessQueueParams
      rw [witnessQueueInputs_eq_fast 24]
      decide +kernel
    noWaiters := rfl
    ctxFresh := by
      unfold witnessDisplayPrep witnessDisplayCmd witnessDisplayItem witnessDisplaySub witnessQueueParams
      rw [witnessQueueInputs_eq_fast 24]; decide +kernel
    noLifecycle := fun _ _ ev hMem => by rw [hDelEv] at hMem; cases hMem
    hooks := fun target name owner entry hAct hOpt => by
      rw [hHookName, Option.some.injEq] at hAct
      subst hAct
      exact witnessDisplay_hook_entries_empty target owner entry hOpt
  }
  have hOutStep : Queue.ClientOutputStep 0 witnessDisplaySub witnessDisplayPrep ctlClient := {
    recipient := by
      unfold witnessDisplayPrep witnessDisplayCmd witnessDisplayItem witnessDisplaySub witnessQueueParams
      rw [witnessQueueInputs_eq_fast 24]; decide +kernel
    parentClient := by
      unfold witnessDisplayPrep witnessDisplayCmd witnessDisplayItem witnessDisplaySub witnessQueueParams
      rw [witnessQueueInputs_eq_fast 24]; decide +kernel
    client := rfl
    visible := Or.inl rfl
  }
  obtain ⟨next, hRun, hState, hOut⟩ :=
    Queue.runText_single witnessQueueParams witnessQState displayText ctlClient witnessDisplayItem
      witnessDisplayCmd witnessDisplayPrep witnessDisplayDel.1 witnessDisplayDel.2
      witnessDisplaySub rfl rfl witnessDisplay_queues rfl (n := 998) rfl hOrd hOutStep
  refine ⟨next, hRun, hState, hState ▸ witnessDisplay_delegated_options.2, hState ▸ witnessDisplay_delegated_options.1, ?_⟩
  have hSubOut : witnessDisplaySub.queue.output = [] := rfl
  have hSubNum : witnessDisplaySub.queue.number = 0 := rfl
  have hCtxCtrl : (Queue.contextAt witnessDisplaySub.queue witnessDisplayPrep.parent.context).control = true := by
    unfold witnessDisplayPrep witnessDisplayCmd witnessDisplayItem witnessDisplaySub witnessQueueParams
    rw [witnessQueueInputs_eq_fast 24]; decide +kernel
  have hEndCtrl : Queue.endGuardControl witnessQueueParams witnessDisplaySub.state
      witnessDisplayDel.1.state witnessDisplaySub.queue (some 0) = true := by
    simp [Queue.endGuardControl, Queue.clientAt, witnessDisplay_delegated_options.2, ctlClient]
  rw [hOut, hSubOut, hSubNum, hEndCtrl, hCtxCtrl]
  have hCtl : ctlClient.control = true := rfl
  rw [hCtl]
  simp only [List.nil_append, Queue.stepOutputFor, Queue.bodyOutputFor, hLines, hErr, hStat,
    beq_iff_eq, reduceCtorEq, ↓reduceIte, List.map_cons, List.map_nil, Option.toList_none,
    List.append_nil, List.cons_append]
  have hBeg : Queue.guardLine witnessQueueParams 1 "begin" true = bytes "%begin 0 1 1" := by
    unfold Queue.guardLine witnessQueueParams Exec.queueParams; decide +kernel
  have hEnd : Queue.guardLine witnessQueueParams 1 "end" true = bytes "%end 0 1 1" := by
    unfold Queue.guardLine witnessQueueParams Exec.queueParams; decide +kernel
  rw [hBeg, hEnd]

theorem witnessTermState_wellFormed : Server.WellFormed witnessTermState :=
  @of_decide_eq_true (Server.WellFormed witnessTermState) (Sessions.decideState witnessTermState) (by decide +kernel)

theorem witnessTermState_findBounds : Server.FindBounds witnessTermGiven witnessTermState := by
  refine ⟨by decide +kernel, ?_, ?_, ?_, ?_⟩
  · intro s hs l hl
    simp only [witnessTermState, witnessState, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · simp only [devSession, List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl <;> decide +kernel
    · simp only [opsSession, List.mem_cons, List.not_mem_nil, or_false] at hl
      subst hl; decide +kernel
  · intro s hs
    simp only [witnessTermState, witnessState, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl <;> decide +kernel
  · intro w hw
    simp only [witnessTermState, witnessState, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;> decide +kernel
  · intro w hw p hp
    simp only [witnessTermState, witnessState, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · simp only [findWindow, editorWindow, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with ⟨_, rfl | rfl, rfl⟩ <;>
        (unfold Find.Resolution.rectInRange Find.Resolution.intMax Find.Resolution.uintMax; decide +kernel)
    · simp only [findWindow, sharedWindow, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with ⟨_, rfl, rfl⟩
      unfold Find.Resolution.rectInRange Find.Resolution.intMax Find.Resolution.uintMax; decide +kernel

theorem witnessTermState_findStrings : Server.FindStrings witnessTermState := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s hs
    simp only [witnessTermState, witnessState, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl <;> decide +kernel
  · intro w hw
    simp only [witnessTermState, witnessState, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;> decide +kernel
  · intro w hw p hp
    simp only [witnessTermState, witnessState, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · simp only [editorWindow, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> decide +kernel
    · simp only [sharedWindow, List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp; decide +kernel
  · intro c hc
    simp only [witnessTermState, witnessState, List.mem_cons, List.not_mem_nil, or_false] at hc
    subst hc
    exact ⟨by decide +kernel, by decide +kernel, fun _ h => by cases h⟩

theorem witnessTermState_toFind_wf : Find.WellFormed (toFind witnessTermGiven witnessTermState) :=
  Server.toFind_wellFormed witnessTermState_wellFormed witnessTermState_findBounds witnessTermState_findStrings

theorem witnessTerm_acyclic : Queue.NoHookCycle witnessTermHooks witnessTermCalls := by
  intro h _ hPath
  cases hPath with
  | step _ _ hCall =>
    have hNe : bytes "@hook-a" ≠ bytes "@hook-b" := by decide +kernel
    exact hNe (hCall.1.symm.trans hCall.2)
  | trans _ hCall hRest =>
    cases hRest with
    | step _ _ hCall2 =>
      have hNe : bytes "@hook-b" ≠ bytes "@hook-a" := by decide +kernel
      exact hNe (hCall.2.symm.trans hCall2.1)
    | trans _ hCall2 _ =>
      have hNe : bytes "@hook-b" ≠ bytes "@hook-a" := by decide +kernel
      exact hNe (hCall.2.symm.trans hCall2.1)

theorem lookupEntries_mem_eq (c : Options.Catalog) (name : Bytes) (entries : List Options.Entry) (e : Options.Entry)
    (h : Options.lookupEntries c name entries = some e) :
    e ∈ entries ∧ (e.name = name ∨ e.name = Options.options_map_name c name) := by
  unfold Options.lookupEntries at h
  cases h1 : entries.find? (fun entry => entry.name == name) with
  | some e1 =>
    rw [h1] at h
    cases Option.some.inj h
    have hB : (e.name == name) = true := @List.find?_some _ (fun entry : Options.Entry => entry.name == name) _ _ h1
    exact ⟨List.mem_of_find?_eq_some h1, Or.inl (beq_iff_eq.mp hB)⟩
  | none =>
    rw [h1] at h
    simp only [Option.orElse_none] at h
    have hB : (e.name == Options.options_map_name c name) = true :=
      @List.find?_some _ (fun entry : Options.Entry => entry.name == Options.options_map_name c name) _ _ h
    exact ⟨List.mem_of_find?_eq_some h, Or.inr (beq_iff_eq.mp hB)⟩

theorem options_map_name_eq_of_not_rename (name target : Bytes)
    (hNot : Options.catalog.renames.all (fun p => p.2 != target) = true)
    (hEq : Options.options_map_name Options.catalog name = target) :
    name = target := by
  unfold Options.options_map_name at hEq
  cases hF : Options.catalog.renames.find? (fun pair => pair.1 == name) with
  | none => simp [hF] at hEq; exact hEq
  | some pair =>
    simp only [hF, Option.map_some, Option.getD_some] at hEq
    have hMem := List.mem_of_find?_eq_some hF
    have hAll := List.all_eq_true.mp hNot pair hMem
    rw [hEq] at hAll
    simp at hAll

theorem witnessTerm_hookOption_cases (target : Find.FindState) (name : Bytes) (owner : Options.Node) (entry : Options.Entry)
    (hOpt : Queue.hookOption witnessTermState target name = some (owner, entry)) :
    entry.name = name ∧
    (entry ∈ witnessTermOptions.globalSession.entries ∨
     entry ∈ witnessTermOptions.globalWindow.entries ∨
     entry = ⟨bytes "status", .scalar (.number 0)⟩ ∨
     entry = alertBellHookEntry) := by
  have hNodeEntries : ∀ nd, ∀ e ∈ Options.options_entries witnessTermOptions nd,
      e ∈ witnessTermOptions.globalSession.entries ∨
      e ∈ witnessTermOptions.globalWindow.entries ∨
      e = ⟨bytes "status", .scalar (.number 0)⟩ ∨
      e = alertBellHookEntry := by
    intro nd e he
    cases nd with
    | server => cases he
    | globalSession => exact Or.inl he
    | globalWindow => exact Or.inr (Or.inl he)
    | session sid =>
      match sid with
      | 0 =>
        simp only [Options.options_entries, Options.nodeTree, witnessTermOptions, witnessOptions,
          List.find?, beq_self_eq_true, Option.map_some, Option.getD_some, List.mem_singleton] at he
        exact Or.inr (Or.inr (Or.inl he))
      | 1 =>
        have h01 : (0 == 1) = false := rfl
        simp only [Options.options_entries, Options.nodeTree, witnessTermOptions, witnessOptions,
          List.find?, h01, beq_self_eq_true, Option.map_some, Option.getD_some,
          List.mem_singleton] at he
        exact Or.inr (Or.inr (Or.inr he))
      | sid' + 2 =>
        simp [Options.options_entries, Options.nodeTree, witnessTermOptions, witnessOptions] at he
    | window wid =>
      match wid with
      | 0 => simp [Options.options_entries, Options.nodeTree, witnessTermOptions, witnessOptions] at he
      | 1 => simp [Options.options_entries, Options.nodeTree, witnessTermOptions, witnessOptions] at he
      | wid' + 2 => simp [Options.options_entries, Options.nodeTree, witnessTermOptions, witnessOptions] at he
    | pane pid =>
      match pid with
      | 0 => simp [Options.options_entries, Options.nodeTree, Options.paneRecord, witnessTermOptions, witnessOptions] at he
      | 1 => simp [Options.options_entries, Options.nodeTree, Options.paneRecord, witnessTermOptions, witnessOptions] at he
      | 2 => simp [Options.options_entries, Options.nodeTree, Options.paneRecord, witnessTermOptions, witnessOptions] at he
      | pid' + 3 => simp [Options.options_entries, Options.nodeTree, Options.paneRecord, witnessTermOptions, witnessOptions] at he
  have hGet : ∀ nd, Options.get Options.catalog witnessTermOptions nd name = some (owner, entry) →
      (entry.name = name ∨ entry.name = Options.options_map_name Options.catalog name) ∧
      (entry ∈ witnessTermOptions.globalSession.entries ∨
       entry ∈ witnessTermOptions.globalWindow.entries ∨
       entry = ⟨bytes "status", .scalar (.number 0)⟩ ∨
       entry = alertBellHookEntry) := by
    intro nd hg
    unfold Options.get at hg
    obtain ⟨o, _, hOnly⟩ := List.exists_of_findSome?_eq_some hg
    unfold Options.options_get_only at hOnly
    cases hL : Options.lookupEntries Options.catalog name (Options.options_entries witnessTermOptions o) with
    | none => simp [hL] at hOnly
    | some e0 =>
      simp only [hL, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hOnly
      obtain ⟨_, rfl⟩ := hOnly
      obtain ⟨hMem, hNm⟩ := lookupEntries_mem_eq Options.catalog name _ e0 hL
      exact ⟨hNm, hNodeEntries o e0 hMem⟩
  have hRaw : (entry.name = name ∨ entry.name = Options.options_map_name Options.catalog name) ∧
      (entry ∈ witnessTermOptions.globalSession.entries ∨
       entry ∈ witnessTermOptions.globalWindow.entries ∨
       entry = ⟨bytes "status", .scalar (.number 0)⟩ ∨
       entry = alertBellHookEntry) := by
    unfold Queue.hookOption at hOpt
    dsimp only at hOpt
    cases h1 : Options.get Options.catalog witnessTermState.options
        ((target.session.map Options.Node.session).getD .globalSession) name with
    | some loc =>
      rw [h1] at hOpt
      cases Option.some.inj hOpt
      exact hGet _ h1
    | none =>
      rw [h1] at hOpt
      simp only [Option.orElse_none] at hOpt
      cases h2 : target.pane.bind ((fun node => Options.get Options.catalog witnessTermState.options node name) ∘ Options.Node.pane) with
      | some loc =>
        rw [h2] at hOpt
        cases Option.some.inj hOpt
        cases hP : target.pane with
        | none => simp [hP] at h2
        | some pid =>
          simp only [hP, Option.bind_some, Function.comp_apply] at h2
          exact hGet _ h2
      | none =>
        rw [h2] at hOpt
        simp only [Option.orElse_none] at hOpt
        cases hW : target.window with
        | none => simp [hW] at hOpt
        | some wid =>
          simp only [hW, Option.bind_some, Function.comp_apply] at hOpt
          exact hGet _ hOpt
  refine ⟨?_, hRaw.2⟩
  rcases hRaw.1 with hEq | hMap
  · exact hEq
  · have hNotRen : Options.catalog.renames.all (fun p => p.2 != entry.name) = true := by
      rcases hRaw.2 with hGS | hGW | hSt | hAB
      · simp only [witnessTermOptions, witnessOptions, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hGS
        rcases hGS with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl) <;> decide +kernel
      · simp only [witnessTermOptions, witnessOptions, List.mem_cons, List.not_mem_nil, or_false] at hGW
        rcases hGW with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
      · subst hSt; decide +kernel
      · subst hAB; decide +kernel
    exact (options_map_name_eq_of_not_rename name entry.name hNotRen hMap.symm).symm

theorem not_builtinEventName_of_ne (name : Bytes)
    (hNotUser : Options.isUser name = false)
    (hNotAtt : name ≠ bytes "client-attached")
    (hNotCls : name ≠ bytes "client-closed")
    (hNotEv : ∀ e : Events.Event, (match e with | .afterCommand .. | .commandError .. => False | _ => True) →
      name ≠ Events.eventName e) :
    ¬ Queue.BuiltinEventName name := by
  intro h
  rcases h with hU | ⟨e, hNo, hEq⟩ | hA | hC
  · rw [hNotUser] at hU; cases hU
  · exact hNotEv e hNo hEq
  · exact hNotAtt hA
  · exact hNotCls hC

theorem defaultShell_not_hookTarget :
    ¬ (bytes "default-shell" ∈ witnessTermHooks ∨ Queue.BuiltinEventName (bytes "default-shell")) := by
  intro h
  rcases h with hIn | hEv
  · revert hIn; decide +kernel
  · exact not_builtinEventName_of_ne (bytes "default-shell") (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
      (fun e hNo hEq => by cases e <;> first | exact hNo | (dsimp only [Events.eventName] at hEq; revert hEq; decide +kernel)) hEv

theorem defaultSize_not_hookTarget :
    ¬ (bytes "default-size" ∈ witnessTermHooks ∨ Queue.BuiltinEventName (bytes "default-size")) := by
  intro h
  rcases h with hIn | hEv
  · revert hIn; decide +kernel
  · exact not_builtinEventName_of_ne (bytes "default-size") (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
      (fun e hNo hEq => by cases e <;> first | exact hNo | (dsimp only [Events.eventName] at hEq; revert hEq; decide +kernel)) hEv

def cmdWithLG (line group : Nat) : Parse.Cmd → Parse.Cmd
  | .mk idx _ _ flags args => .mk idx line group flags args

theorem setGroup_cmdWithLG (line group : Nat) (cmd : Parse.Cmd) :
    Parse.Build.setGroup group (cmdWithLG line group cmd) = cmdWithLG line group cmd := by
  cases cmd; rfl

theorem parseCmd_ok_any {values : List Parse.Value} {cmd0 : Parse.Cmd}
    (h : Parse.parseCmd Parse.table 0 0 values = .ok cmd0)
    (line group : Nat) :
    Parse.parseCmd Parse.table line group values =
      .ok (cmdWithLG line group cmd0) := by
  cases cmd0 with
  | mk idx _ _ flags args =>
    unfold Parse.parseCmd at h ⊢
    cases values with
    | nil => cases h
    | cons v tail =>
      cases v with
      | block _ => cases h
      | text name =>
        simp only [Bind.bind, Except.bind] at h ⊢
        cases hL : Parse.lookup Parse.table name with
        | error e => rw [hL] at h; cases h
        | ok index =>
          rw [hL] at h
          dsimp only at h ⊢
          cases hT : Parse.table[index]? with
          | none => rw [hT] at h; cases h
          | some entry =>
            rw [hT] at h
            dsimp only at h ⊢
            cases hP : Parse.Args.parsePositionals entry tail with
            | error e => rw [hP] at h; cases h
            | ok res =>
              rw [hP] at h
              cases h; rfl

theorem parseCmd_ok_zero {values : List Parse.Value}
    (hOk : (Parse.parseCmd Parse.table 0 0 values).isOk = true)
    (line group : Nat) :
    let cmd0 := (Parse.parseCmd Parse.table 0 0 values).toOption.getD default
    Parse.parseCmd Parse.table line group values =
      .ok (cmdWithLG line group cmd0) := by
  cases h : Parse.parseCmd Parse.table 0 0 values with
  | error e => rw [h] at hOk; cases hOk
  | ok cmd0 => exact parseCmd_ok_any h line group

theorem parseCmd_err_any {values : List Parse.Value} {err : Bytes}
    (h : Parse.parseCmd Parse.table 0 0 values = .error err)
    (line group : Nat) :
    Parse.parseCmd Parse.table line group values = .error err := by
  unfold Parse.parseCmd at h ⊢
  cases values with
  | nil => exact h
  | cons v tail =>
    cases v with
    | block _ => exact h
    | text name =>
      simp only [Bind.bind, Except.bind] at h ⊢
      cases hL : Parse.lookup Parse.table name with
      | error e => rw [hL] at h; exact h
      | ok index =>
        rw [hL] at h
        dsimp only at h ⊢
        cases hT : Parse.table[index]? with
        | none => rw [hT] at h; exact h
        | some entry =>
          rw [hT] at h
          dsimp only at h ⊢
          cases hP : Parse.Args.parsePositionals entry tail with
          | error e => rw [hP] at h; exact h
          | ok res => rw [hP] at h; cases h

theorem parseCmd_err_zero {values : List Parse.Value}
    (hErr : (Parse.parseCmd Parse.table 0 0 values).isOk = false)
    (line group : Nat) :
    ∃ err, Parse.parseCmd Parse.table line group values = .error err := by
  cases h : Parse.parseCmd Parse.table 0 0 values with
  | ok _ => rw [h] at hErr; cases hErr
  | error e => exact ⟨e, parseCmd_err_any h line group⟩

theorem fastArguments_text (ops : Parse.BuildOps) (ctx : Parse.Ctx) (noAlias : Bool)
    (cursor : Parse.Build.Cursor) (vals : List Bytes) (fuel : Nat) (hLen : vals.length < fuel) :
    fastArguments ops ctx noAlias cursor (vals.map Parse.RawArg.text) fuel =
      .ok (vals.map Parse.Value.text, cursor) := by
  induction vals generalizing fuel with
  | nil =>
    cases fuel with
    | zero => omega
    | succ _ => rfl
  | cons a as ih =>
    cases fuel with
    | zero => omega
    | succ n =>
      simp only [List.map_cons, fastArguments, ih n (by simp at hLen; omega),
        Bind.bind, Except.bind, Pure.pure, Except.pure]

theorem fastCommand_text (ctx : Parse.Ctx) (hAl : ctx.aliases = []) (noAlias : Bool)
    (cursor : Parse.Build.Cursor) (group : Nat) (vals : List Bytes)
    (fuel : Nat) (hNe : vals ≠ []) (hLen : vals.length < fuel) :
    fastCommand (Parse.buildOps ctx) ctx noAlias cursor group (vals.map Parse.RawArg.text) (fuel + 1) =
      match Parse.parseCmd Parse.table cursor.line group (vals.map Parse.Value.text) with
      | .error message => .error (Parse.Build.atLine ctx cursor.line message, cursor.env)
      | .ok cmd => .ok ([Parse.Build.setGroup group cmd], Parse.Build.allocate cursor) := by
  cases vals with
  | nil => exact (hNe rfl).elim
  | cons a as =>
    cases noAlias
    · have hNoAl : Parse.Build.aliasFor ctx a = none := by simp [Parse.Build.aliasFor, hAl]
      have hArgs := fastArguments_text (Parse.buildOps ctx) ctx false cursor (a :: as) fuel hLen
      unfold fastCommand
      simp only [↓reduceDIte, List.map_cons, hNoAl]
      rw [← List.map_cons, hArgs]
      rfl
    · have hArgs := fastArguments_text (Parse.buildOps ctx) ctx true cursor (a :: as) fuel hLen
      unfold fastCommand
      simp only [Bool.true_eq_false, ↓reduceDIte]
      rw [hArgs]
      rfl

theorem fastCommands_nil (ops : Parse.BuildOps) (ctx : Parse.Ctx) (noAlias : Bool)
    (cursor : Parse.Build.Cursor) (current : Option Parse.Build.Group) (fuel : Nat) :
    fastCommands ops ctx noAlias cursor current [] (fuel + 1) =
      .ok ([], if current.isSome then Parse.Build.allocate cursor else cursor) := rfl

theorem fastCommands_cons_none (ops : Parse.BuildOps) (ctx : Parse.Ctx) (noAlias : Bool)
    (cursor : Parse.Build.Cursor) (line : Nat) (args : List Parse.RawArg)
    (rest : List Parse.RawCommand) (fuel : Nat) :
    fastCommands ops ctx noAlias cursor none ((line, args) :: rest) (fuel + 1) = do
      let group : Parse.Build.Group := ⟨line, cursor.nextGroup⟩
      let cursor := Parse.Build.allocate cursor
      let (first, cursor) ← fastCommand ops ctx noAlias { cursor with line } group.id args fuel
      let (rest, cursor) ← fastCommands ops ctx noAlias cursor (some group) rest fuel
      return (first ++ rest, cursor) := rfl

theorem fastCommands_cons_some_oneGroup (ops : Parse.BuildOps) (ctx : Parse.Ctx) (noAlias : Bool)
    (cursor : Parse.Build.Cursor) (group : Parse.Build.Group) (line : Nat) (args : List Parse.RawArg)
    (rest : List Parse.RawCommand) (fuel : Nat) (hOG : ctx.flags.oneGroup = true) :
    fastCommands ops ctx noAlias cursor (some group) ((line, args) :: rest) (fuel + 1) = do
      let (first, cursor) ← fastCommand ops ctx noAlias { cursor with line } group.id args fuel
      let (rest, cursor) ← fastCommands ops ctx noAlias cursor (some group) rest fuel
      return (first ++ rest, cursor) := by
  rw [fastCommands.eq_def]
  simp only [hOG, Bool.true_or, ↓reduceIte]

theorem parseInto_single_cmd (pctx : Parse.Ctx) (hAl : pctx.aliases = []) (d : Queue.QueueData)
    (verbose : Bool) (text : Bytes) (line : Nat) (vals : List Bytes)
    (hLexErr : (Parse.parseText pctx d.env (if pctx.flags.oneGroup then Parse.Lex.cString text else text)).error = none)
    (hLexCmds : (Parse.parseText pctx d.env (if pctx.flags.oneGroup then Parse.Lex.cString text else text)).commands =
      [(line, vals.map Parse.RawArg.text)])
    (hNe : vals ≠ []) (hLen : vals.length < 22)
    (hOk : (Parse.parseCmd Parse.table 0 0 (vals.map Parse.Value.text)).isOk = true) :
    let cmd0 := (Parse.parseCmd Parse.table 0 0 (vals.map Parse.Value.text)).toOption.getD default
    (Queue.parseInto witnessTermParams pctx d verbose text).2.1 =
      .ok [Queue.commandOf pctx.file verbose (cmdWithLG line d.nextGroup cmd0)] := by
  unfold Queue.parseInto Queue.parseText witnessTermParams
  rw [buildParsed_eq_fastBuilder 24]
  dsimp only
  rw [hLexErr, hLexCmds]
  unfold fastBuilder
  rw [fastCommands_cons_none]
  dsimp only
  rw [fastCommand_text pctx hAl pctx.flags.noAlias _ d.nextGroup vals 22 hNe hLen]
  dsimp only
  rw [parseCmd_ok_zero hOk line d.nextGroup]
  simp only [setGroup_cmdWithLG, Bind.bind, Except.bind]
  rw [fastCommands_nil]
  rfl

theorem parseInto_single_err (pctx : Parse.Ctx) (hAl : pctx.aliases = []) (d : Queue.QueueData)
    (verbose : Bool) (text : Bytes) (line : Nat) (vals : List Bytes)
    (hLexErr : (Parse.parseText pctx d.env (if pctx.flags.oneGroup then Parse.Lex.cString text else text)).error = none)
    (hLexCmds : (Parse.parseText pctx d.env (if pctx.flags.oneGroup then Parse.Lex.cString text else text)).commands =
      [(line, vals.map Parse.RawArg.text)])
    (hNe : vals ≠ []) (hLen : vals.length < 22)
    (hErr : (Parse.parseCmd Parse.table 0 0 (vals.map Parse.Value.text)).isOk = false) :
    (Queue.parseInto witnessTermParams pctx d verbose text).2.1.isOk = false := by
  obtain ⟨err, hCmd⟩ := parseCmd_err_zero hErr line d.nextGroup
  unfold Queue.parseInto Queue.parseText witnessTermParams
  rw [buildParsed_eq_fastBuilder 24]
  dsimp only
  rw [hLexErr, hLexCmds]
  unfold fastBuilder
  rw [fastCommands_cons_none]
  dsimp only
  rw [fastCommand_text pctx hAl pctx.flags.noAlias _ d.nextGroup vals 22 hNe hLen]
  dsimp only
  rw [hCmd]
  rfl

theorem parseInto_two_cmds (pctx : Parse.Ctx) (hAl : pctx.aliases = []) (hOG : pctx.flags.oneGroup = true)
    (d : Queue.QueueData) (verbose : Bool) (text : Bytes) (line1 line2 : Nat)
    (vals1 vals2 : List Bytes)
    (hLexErr : (Parse.parseText pctx d.env (Parse.Lex.cString text)).error = none)
    (hLexCmds : (Parse.parseText pctx d.env (Parse.Lex.cString text)).commands =
      [(line1, vals1.map Parse.RawArg.text), (line2, vals2.map Parse.RawArg.text)])
    (hNe1 : vals1 ≠ []) (hLen1 : vals1.length < 22)
    (hNe2 : vals2 ≠ []) (hLen2 : vals2.length < 21)
    (hOk1 : (Parse.parseCmd Parse.table 0 0 (vals1.map Parse.Value.text)).isOk = true)
    (hOk2 : (Parse.parseCmd Parse.table 0 0 (vals2.map Parse.Value.text)).isOk = true) :
    let cmd1 := (Parse.parseCmd Parse.table 0 0 (vals1.map Parse.Value.text)).toOption.getD default
    let cmd2 := (Parse.parseCmd Parse.table 0 0 (vals2.map Parse.Value.text)).toOption.getD default
    (Queue.parseInto witnessTermParams pctx d verbose text).2.1 =
      .ok [Queue.commandOf pctx.file verbose (cmdWithLG line1 d.nextGroup cmd1),
           Queue.commandOf pctx.file verbose (cmdWithLG line2 d.nextGroup cmd2)] := by
  unfold Queue.parseInto Queue.parseText witnessTermParams
  rw [buildParsed_eq_fastBuilder 24]
  dsimp only
  simp only [hOG, ↓reduceIte]
  rw [hLexErr, hLexCmds]
  unfold fastBuilder
  rw [fastCommands_cons_none]
  dsimp only
  rw [fastCommand_text pctx hAl pctx.flags.noAlias _ d.nextGroup vals1 22 hNe1 hLen1]
  dsimp only
  rw [parseCmd_ok_zero hOk1 line1 d.nextGroup]
  simp only [setGroup_cmdWithLG, Bind.bind, Except.bind]
  rw [fastCommands_cons_some_oneGroup _ _ _ _ _ _ _ _ 22 hOG]
  dsimp only
  rw [fastCommand_text pctx hAl pctx.flags.noAlias _ d.nextGroup vals2 21 hNe2 hLen2]
  dsimp only
  rw [parseCmd_ok_zero hOk2 line2 d.nextGroup]
  simp only [setGroup_cmdWithLG, Bind.bind, Except.bind]
  rw [fastCommands_nil]
  rfl

theorem commandOf_cmdNameStr (file : Option Bytes) (verbose : Bool) (line group : Nat) (cmd : Parse.Cmd) :
    Queue.cmdNameStr (Queue.commandOf file verbose (cmdWithLG line group cmd)) =
      Queue.cmdNameStr (Queue.commandOf none false cmd) := by
  cases cmd; rfl

theorem commandOf_has (file : Option Bytes) (verbose : Bool) (line group : Nat) (cmd : Parse.Cmd) (ch : Char) :
    (Queue.commandOf file verbose (cmdWithLG line group cmd)).has ch =
      (Queue.commandOf none false cmd).has ch := by
  cases cmd; rfl

theorem commandOf_args (file : Option Bytes) (verbose : Bool) (line group : Nat) (cmd : Parse.Cmd) :
    (Queue.commandOf file verbose (cmdWithLG line group cmd)).args =
      (Queue.commandOf none false cmd).args := by
  cases cmd; rfl

def plainByte (b : UInt8) : Bool :=
  b != 0 && b != 13 && b != 34 && b != 35 && b != 36 && b != 37 &&
  b != 39 && b != 61 && b != 92 && b != 123 && b != 125 && b != 126 && b != 255

def plainCursor (s : Parse.LexCursor) : Prop :=
  s.escapes = 0 ∧ s.unread.all plainByte = true ∧ s.past.all plainByte = true

def shiftCursor (d : Nat) (s : Parse.LexCursor) : Parse.LexCursor :=
  { s with currentLine := s.currentLine + d }

def shiftState (d : Nat) (s : Parse.LexState) : Parse.LexState :=
  { s with currentLine := s.currentLine + d }

theorem read_plain {s : Parse.LexCursor} (hp : plainCursor s) :
    match s.unread with
    | [] => Parse.Lex.read s = (none, s)
    | b :: tail => Parse.Lex.read s = (some b, { s with unread := tail, past := b :: s.past }) := by
  cases s with
  | mk unread currentLine past escapes firstError =>
    obtain ⟨hE, hU, _⟩ := hp
    dsimp only at hE hU
    subst hE
    cases unread with
    | nil => simp [Parse.Lex.read, Parse.Lex.rawRun]
    | cons b tail =>
      simp only [List.all_cons, Bool.and_eq_true, plainByte, bne_iff_ne] at hU
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, h92⟩, _⟩, _⟩, _⟩, h255⟩ := hU.1
      simp [Parse.Lex.read, Parse.Lex.rawRun, h92, h255]

theorem shiftCursor_read (d : Nat) {s : Parse.LexCursor} (hp : plainCursor s) :
    let r := Parse.Lex.read s
    Parse.Lex.read (shiftCursor d s) = (r.1, shiftCursor d r.2) ∧
    plainCursor r.2 ∧
    r.1.all plainByte = true := by
  have h1 := read_plain hp
  have h2 := read_plain (s := shiftCursor d s) hp
  obtain ⟨hE, hU, hP⟩ := hp
  cases hUn : s.unread with
  | nil =>
    rw [hUn] at h1
    have hUn2 : (shiftCursor d s).unread = [] := hUn
    rw [hUn2] at h2
    dsimp only
    rw [h1, h2]
    exact ⟨rfl, ⟨hE, by rw [hUn]; rfl, hP⟩, rfl⟩
  | cons b tail =>
    rw [hUn] at h1 hU
    have hUn2 : (shiftCursor d s).unread = b :: tail := hUn
    rw [hUn2] at h2
    simp only [List.all_cons, Bool.and_eq_true] at hU
    dsimp only
    rw [h1, h2]
    exact ⟨rfl, ⟨hE, hU.2, by simp [hU.1, hP]⟩, hU.1⟩

theorem unget_plain (d : Nat) (ch : Option UInt8) {s : Parse.LexCursor} (hp : plainCursor s) :
    Parse.Lex.unget ch (shiftCursor d s) = shiftCursor d (Parse.Lex.unget ch s) ∧
    plainCursor (Parse.Lex.unget ch s) := by
  obtain ⟨hE, hU, hP⟩ := hp
  cases ch with
  | none => exact ⟨rfl, ⟨hE, hU, hP⟩⟩
  | some b =>
    cases hPast : s.past with
    | nil =>
      refine ⟨?_, ⟨?_, ?_, ?_⟩⟩
      · simp [Parse.Lex.unget, shiftCursor, hPast]
      · simpa [Parse.Lex.unget, hPast] using hE
      · simpa [Parse.Lex.unget, hPast] using hU
      · simp [Parse.Lex.unget, hPast]
    | cons raw rest =>
      rw [hPast] at hP
      simp only [List.all_cons, Bool.and_eq_true] at hP
      refine ⟨?_, ⟨?_, ?_, ?_⟩⟩
      · simp [Parse.Lex.unget, shiftCursor, hPast]
      · simpa [Parse.Lex.unget, hPast] using hE
      · simp [Parse.Lex.unget, hPast, hP.1, hU]
      · simp [Parse.Lex.unget, hPast, hP.2]

theorem scanWord_plain (ctx : Parse.Ctx) (env : Parse.Env) (d : Nat) (fuel : Nat)
    (ch : Option UInt8) (last : Option Parse.Lex.Quote) (rev : Bytes) (s : Parse.LexCursor)
    (hp : plainCursor s) (hCh : ch.all plainByte = true) (hRev : rev.all plainByte = true) :
    let r := Parse.Lex.scanWord {} Parse.Env.empty fuel ch .bare last rev s
    Parse.Lex.scanWord ctx env fuel ch .bare last rev (shiftCursor d s) = (r.1, shiftCursor d r.2) ∧
    plainCursor r.2 ∧
    (∀ w, r.1 = some w → w.all plainByte = true) := by
  induction fuel generalizing ch last rev s with
  | zero => exact ⟨rfl, hp, fun _ h => by cases h⟩
  | succ n ih =>
    cases ch with
    | none =>
      refine ⟨rfl, hp, fun w hw => ?_⟩
      cases hw
      simpa [List.all_reverse] using hRev
    | some b =>
      simp only [Option.all_some] at hCh
      have hPl := hCh
      simp only [plainByte, Bool.and_eq_true, bne_iff_ne] at hPl
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, h13⟩, h34⟩, _⟩, h36⟩, _⟩, h39⟩, _⟩, h92⟩, _⟩, _⟩, h126⟩, _⟩ := hPl
      unfold Parse.Lex.scanWord
      dsimp only
      by_cases hEnd : Parse.Lex.wordEnd b = true
      · simp only [hEnd, decide_true, Bool.true_and, ↓reduceIte]
        have hUg := unget_plain d (some b) hp
        refine ⟨by rw [hUg.1], hUg.2, fun w hw => ?_⟩
        cases hw
        simpa [List.all_reverse] using hRev
      · have hNot10 : b ≠ 10 := fun h => hEnd (by subst h; decide)
        have hEndF : Parse.Lex.wordEnd b = false := Bool.eq_false_iff.mpr hEnd
        have hQuote : Parse.Lex.quote .bare b = none := by
          unfold Parse.Lex.quote; simp [h34, h39]
        have hb92 : (b == 92) = false := beq_eq_false_iff_ne.mpr h92
        have hb126 : (b == 126) = false := beq_eq_false_iff_ne.mpr h126
        have hb36 : (b == 36) = false := beq_eq_false_iff_ne.mpr h36
        simp only [hEndF, decide_true, Bool.and_false, Bool.false_and, Bool.true_and,
          Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq, h13, hNot10, hb92, hb126, hb36, hQuote]
        have hRd := shiftCursor_read d hp
        rw [hRd.1]
        exact ih (Parse.Lex.read s).1 (some .bare) (b :: rev) (Parse.Lex.read s).2
          hRd.2.1 hRd.2.2 (by simp [hCh, hRev])

theorem isAssignment_plain {w : Bytes} (hW : w.all plainByte = true) :
    Parse.Lex.isAssignment w = false := by
  cases w with
  | nil => rfl
  | cons b rest =>
    simp only [List.all_cons, Bool.and_eq_true] at hW
    have hNo61 : ∀ xs : Bytes, xs.all plainByte = true →
        (xs.dropWhile (fun c => Parse.Lex.isVar c false)).head? ≠ some 61 := by
      intro xs hXs
      induction xs with
      | nil => simp
      | cons x xs ih =>
        simp only [List.all_cons, Bool.and_eq_true] at hXs
        simp only [List.dropWhile_cons]
        split
        · exact ih hXs.2
        · intro hEq
          simp only [List.head?_cons, Option.some.injEq] at hEq
          subst hEq
          exact absurd hXs.1 (by decide)
    unfold Parse.Lex.isAssignment
    dsimp only
    cases Parse.Lex.isVar b true <;> simp [hNo61 rest hW.2]

theorem plainByte_ne_zero {w : Bytes} (hW : w.all plainByte = true) :
    Parse.Lex.cString w = w := by
  induction w with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hW
    have hNe : (b != 0) = true := by
      have h := hW.1; simp only [plainByte, Bool.and_eq_true] at h; exact h.1.1.1.1.1.1.1.1.1.1.1.1
    simp only [Parse.Lex.cString, List.takeWhile_cons, hNe, ↓reduceIte]
    exact congrArg (b :: ·) (ih hW.2)

def plainToken : Parse.Token → Prop
  | .eof | .newline | .semicolon | .word _ | .error => True
  | _ => False

def plainDispatch : Parse.Lex.Dispatch → Prop
  | .endOfInput => True
  | .emit tok _ _ => plainToken tok

theorem dispatch_plain (ctx : Parse.Ctx) (env : Parse.Env) (d : Nat) (cond : Bool) (fuel : Nat)
    (s : Parse.LexCursor) (hp : plainCursor s) :
    let r := Parse.Lex.dispatch {} Parse.Env.empty cond fuel s
    Parse.Lex.dispatch ctx env cond fuel (shiftCursor d s) = (r.1, shiftCursor d r.2) ∧
    plainCursor r.2 ∧
    plainDispatch r.1 := by
  induction fuel generalizing s with
  | zero => exact ⟨rfl, hp, trivial⟩
  | succ n ih =>
    have hRd := shiftCursor_read d hp
    unfold Parse.Lex.dispatch
    dsimp only
    rw [hRd.1]
    cases hR : Parse.Lex.read s with
    | mk opt next =>
      have hpNext : plainCursor next := by simpa [hR] using hRd.2.1
      have hOptPl : opt.all plainByte = true := by simpa [hR] using hRd.2.2
      cases opt with
      | none => exact ⟨rfl, hpNext, trivial⟩
      | some b =>
        simp only [Option.all_some] at hOptPl
        have hPl := hOptPl
        simp only [plainByte, Bool.and_eq_true, bne_iff_ne] at hPl
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, h13⟩, _⟩, h35⟩, _⟩, h37⟩, _⟩, _⟩, _⟩, h123⟩, h125⟩, _⟩, _⟩ := hPl
        by_cases hSp : Parse.Lex.space b = true
        · simp only [hSp, ↓reduceIte]
          exact ih next hpNext
        · have hSpF : Parse.Lex.space b = false := Bool.eq_false_iff.mpr hSp
          simp only [hSpF, Bool.false_eq_true, ↓reduceIte, h35]
          unfold Parse.Lex.dispatchByte Parse.Lex.cr
          simp only [h13, ↓reduceIte, h37, h123, h125]
          by_cases h10 : b = 10
          · simp only [h10, ↓reduceIte]; exact ⟨trivial, hpNext, trivial⟩
          · by_cases h59 : b = 59
            · subst h59
              have h5910 : ¬((59 : UInt8) = 10) := by decide
              simp only [h5910, ↓reduceIte]
              exact ⟨trivial, hpNext, trivial⟩
            · simp only [h10, h59, ↓reduceIte]
              have hW : (shiftCursor d next).weight = next.weight := rfl
              rw [hW]
              have hSW := scanWord_plain ctx env d (next.weight + 2) (some b) none [] next hpNext (by simp [hOptPl]) rfl
              rw [hSW.1]
              refine ⟨rfl, hSW.2.1, ?_⟩
              cases hOut : (Parse.Lex.scanWord {} Parse.Env.empty (next.weight + 2) (some b) .bare none [] next).1 with
              | none => simp [Parse.Lex.scanResult, hOut, plainDispatch, plainToken]
              | some w =>
                have hWp := hSW.2.2 w hOut
                simp [Parse.Lex.scanResult, hOut, Parse.Lex.classifyWord, plainByte_ne_zero hWp, isAssignment_plain hWp, plainDispatch, plainToken]

theorem lexNext_plain (ctx : Parse.Ctx) (env : Parse.Env) (d : Nat) (s : Parse.LexState)
    (hp : plainCursor s.toLexCursor) :
    let r := Parse.lexNext {} Parse.Env.empty s
    Parse.lexNext ctx env (shiftState d s) = (r.1, shiftState d r.2) ∧
    plainCursor r.2.toLexCursor ∧
    plainToken r.1 := by
  have hEnt : (shiftState d s).enter = shiftCursor d s.enter := by
    unfold Parse.LexState.enter shiftState shiftCursor
    cases s.eol <;> simp [Parse.LexState.line, Nat.add_right_comm]
  have hpEnt : plainCursor s.enter := by
    unfold Parse.LexState.enter; exact hp
  have hD := dispatch_plain ctx env d s.condition (s.weight + 1) s.enter hpEnt
  have hW : (shiftState d s).weight = s.weight := rfl
  have hCond : (shiftState d s).condition = s.condition := rfl
  have hEofEq : (shiftState d s).eof = s.eof := rfl
  unfold Parse.lexNext
  rw [hW, hEnt, hCond, hEofEq, hD.1]
  cases hDisp : Parse.Lex.dispatch {} Parse.Env.empty s.condition (s.weight + 1) s.enter with
  | mk disp next =>
    have hpN : plainCursor next := by simpa [hDisp] using hD.2.1
    have hPDisp : plainDispatch disp := by simpa [hDisp] using hD.2.2
    cases disp with
    | endOfInput =>
      cases hEof : s.eof <;> exact ⟨rfl, hpN, trivial⟩
    | emit tok eol cond =>
      exact ⟨rfl, hpN, hPDisp⟩

def shiftCmds (d : Nat) (cs : List Parse.RawCommand) : List Parse.RawCommand :=
  cs.map fun (l, a) => (l + d, a)

def shiftPhase (d : Nat) : Parse.Grammar.Phase → Parse.Grammar.Phase
  | .begin => .begin
  | .named before args => .named (shiftCmds d before) args
  | .afterSemi before => .afterSemi (shiftCmds d before)
  | p => p

def plainPhase : Parse.Grammar.Phase → Prop
  | .begin | .named _ _ | .afterSemi _ => True
  | _ => False

def shiftGState (d : Nat) (env : Parse.Env) (st : Parse.Grammar.State) : Parse.Grammar.State :=
  { st with env := env, lines := shiftCmds d st.lines, phase := shiftPhase d st.phase }

theorem step_plain (ctx : Parse.Ctx) (env : Parse.Env) (d : Nat)
    (st : Parse.Grammar.State) (line : Nat) (tok : Parse.Token)
    (hFrames : st.frames = []) (hPhase : plainPhase st.phase) (hTok : plainToken tok) :
    match Parse.Grammar.step {} st line tok with
    | .next st2 =>
      Parse.Grammar.step ctx (shiftGState d env st) (line + d) tok = .next (shiftGState d env st2) ∧
      st2.frames = [] ∧ plainPhase st2.phase ∧ st2.env = st.env
    | .done cmds =>
      Parse.Grammar.step ctx (shiftGState d env st) (line + d) tok = .done (shiftCmds d cmds)
    | .fail msg =>
      Parse.Grammar.step ctx (shiftGState d env st) (line + d) tok = .fail msg := by
  cases hPh : st.phase with
  | begin =>
    cases tok <;> try (exact hTok.elim)
    all_goals simp [Parse.Grammar.step, Parse.Grammar.beginStatement, Parse.Grammar.beginCommand,
      Parse.Grammar.finishStatement, Parse.Grammar.syntaxError,
      shiftGState, shiftPhase, shiftCmds, hPh, hFrames, plainPhase]
  | named before args =>
    cases tok <;> try (exact hTok.elim)
    · cases hSc : Parse.Grammar.currentScope st <;>
        simp [Parse.Grammar.step, Parse.Grammar.finishCommands, Parse.Grammar.finishStatement,
          Parse.Grammar.currentScope, shiftGState, shiftPhase, shiftCmds, hPh, hFrames, plainPhase] at hSc ⊢ <;>
        try simp [hSc]
    · cases hSc : Parse.Grammar.currentScope st <;>
        simp [Parse.Grammar.step, Parse.Grammar.finishCommands, Parse.Grammar.currentScope,
          shiftGState, shiftPhase, shiftCmds, hPh, hFrames, plainPhase] at hSc ⊢ <;>
        try simp [hSc]
    · simp [Parse.Grammar.step, shiftGState, shiftPhase, hPh, hFrames, plainPhase]
    · cases hSc : Parse.Grammar.currentScope st <;>
        simp [Parse.Grammar.step, Parse.Grammar.finishCommands, Parse.Grammar.finishStatement,
          Parse.Grammar.syntaxError, Parse.Grammar.currentScope, shiftGState, shiftPhase, shiftCmds,
          hPh, hFrames] at hSc ⊢ <;>
        try simp [hSc]
    · cases hSc : Parse.Grammar.currentScope st <;>
        simp [Parse.Grammar.step, Parse.Grammar.finishCommands, Parse.Grammar.finishStatement,
          Parse.Grammar.syntaxError, Parse.Grammar.currentScope, shiftGState, shiftPhase, shiftCmds,
          hPh, hFrames] at hSc ⊢ <;>
        try simp [hSc]
  | afterSemi before =>
    cases tok <;> try (exact hTok.elim)
    · cases hSc : Parse.Grammar.currentScope st <;>
        simp [Parse.Grammar.step, Parse.Grammar.finishCommands, Parse.Grammar.finishStatement,
          Parse.Grammar.currentScope, shiftGState, shiftPhase, shiftCmds, hPh, hFrames, plainPhase] at hSc ⊢ <;>
        try simp [hSc]
    · simp [Parse.Grammar.step, Parse.Grammar.finishCommands, shiftGState, shiftPhase, hPh, hFrames, plainPhase]
    · simp [Parse.Grammar.step, Parse.Grammar.beginCommand, shiftGState, shiftPhase, hPh, hFrames, plainPhase]
    · simp [Parse.Grammar.step, Parse.Grammar.finishCommands, Parse.Grammar.finishStatement,
        Parse.Grammar.syntaxError, shiftGState, shiftPhase, hPh, hFrames]
    · simp [Parse.Grammar.step, Parse.Grammar.finishCommands, Parse.Grammar.finishStatement,
        Parse.Grammar.syntaxError, shiftGState, shiftPhase, hPh, hFrames]
  | assigned _ | commands _ | statement _ | hidden | ifTest _ _ | ifBody _ _ | elifTest _ | branchNewline =>
    rw [hPh] at hPhase; cases hPhase

theorem readTokens_plain (ctx : Parse.Ctx) (env : Parse.Env) (d : Nat)
    (st : Parse.Grammar.State) (cursor : Parse.LexState) (fuel : Nat)
    (hp : plainCursor cursor.toLexCursor) (hFrames : st.frames = []) (hPhase : plainPhase st.phase) :
    let r := Parse.Grammar.readTokens (Parse.lexer { firstLine := 0 }) { firstLine := 0 } st cursor fuel
    let r2 := Parse.Grammar.readTokens (Parse.lexer ctx) ctx (shiftGState d env st) (shiftState d cursor) fuel
    r2.error = r.error.map (fun e => ⟨e.line + d, e.message⟩) ∧
    r2.commands = shiftCmds d r.commands := by
  induction fuel generalizing st cursor with
  | zero =>
    simp [Parse.Grammar.readTokens, Parse.lexer, Parse.LexState.line, shiftState, shiftCmds]
  | succ n ih =>
    have hLex := lexNext_plain ctx env d cursor hp
    have hLex0 := lexNext_plain { firstLine := 0 } st.env 0 cursor hp
    have hShift0 : shiftState 0 cursor = cursor := by cases cursor; simp [shiftState]
    have hLex0Eq : Parse.lexNext { firstLine := 0 } st.env cursor = Parse.lexNext {} Parse.Env.empty cursor := by
      have h := hLex0.1; rw [hShift0] at h
      cases hR : Parse.lexNext {} Parse.Env.empty cursor with
      | mk t c => rw [hR] at h; cases c; simpa [shiftState] using h
    have hSt := step_plain ctx env d st (Parse.lexNext {} Parse.Env.empty cursor).2.line
      (Parse.lexNext {} Parse.Env.empty cursor).1 hFrames hPhase hLex.2.2
    have hSt0 := step_plain { firstLine := 0 } st.env 0 st (Parse.lexNext {} Parse.Env.empty cursor).2.line
      (Parse.lexNext {} Parse.Env.empty cursor).1 hFrames hPhase hLex.2.2
    have hG0 : ∀ s : Parse.Grammar.State, plainPhase s.phase → shiftGState 0 s.env s = s := by
      intro s hP
      have hC0 : ∀ cs, shiftCmds 0 cs = cs := fun cs => by
        induction cs with
        | nil => rfl
        | cons x xs _ => simp [shiftCmds]
      cases s with
      | mk e sc fr ln hl ph =>
        cases ph <;> try (cases hP)
        all_goals simp [shiftGState, shiftPhase, hC0]
    unfold Parse.Grammar.readTokens
    simp only [Parse.lexer]
    rw [hLex0Eq]
    have hEnvEq : (shiftGState d env st).env = env := rfl
    rw [hEnvEq, hLex.1]
    dsimp only
    have hLine : (shiftState d (Parse.lexNext {} Parse.Env.empty cursor).2).line =
        (Parse.lexNext {} Parse.Env.empty cursor).2.line + d := rfl
    have hDiag : (shiftState d (Parse.lexNext {} Parse.Env.empty cursor).2).diagnostic =
        (Parse.lexNext {} Parse.Env.empty cursor).2.diagnostic := rfl
    rw [hLine]
    cases hStep : Parse.Grammar.step {} st (Parse.lexNext {} Parse.Env.empty cursor).2.line
        (Parse.lexNext {} Parse.Env.empty cursor).1 with
    | next st2 =>
      rw [hStep] at hSt hSt0
      dsimp only at hSt hSt0
      have hSt0Eq : Parse.Grammar.step { firstLine := 0 } st (Parse.lexNext {} Parse.Env.empty cursor).2.line
          (Parse.lexNext {} Parse.Env.empty cursor).1 = .next st2 := by
        have h := hSt0.1
        rw [hG0 st hPhase, Nat.add_zero, ← hSt0.2.2.2, hG0 st2 hSt0.2.2.1] at h
        exact h
      rw [hSt.1, hSt0Eq]
      exact ih st2 (Parse.lexNext {} Parse.Env.empty cursor).2 hLex.2.1 hSt.2.1 hSt.2.2.1
    | done cmds =>
      rw [hStep] at hSt hSt0
      dsimp only at hSt hSt0
      have hC0 : shiftCmds 0 cmds = cmds := by
        induction cmds with
        | nil => rfl
        | cons x xs _ => simp [shiftCmds]
      rw [hG0 st hPhase, Nat.add_zero, hC0] at hSt0
      rw [hSt, hSt0]
      exact ⟨rfl, rfl⟩
    | fail msg =>
      rw [hStep] at hSt hSt0
      dsimp only at hSt hSt0
      rw [hG0 st hPhase, Nat.add_zero] at hSt0
      rw [hSt, hSt0, hDiag]
      exact ⟨rfl, rfl⟩

theorem parseText_plain (ctx : Parse.Ctx) (env : Parse.Env) (inp : Bytes)
    (hPlain : inp.all plainByte = true) :
    (Parse.parseText ctx env inp).error =
      (Parse.parseText { firstLine := 0 } Parse.Env.empty inp).error.map (fun e => ⟨e.line + ctx.firstLine, e.message⟩) ∧
    (Parse.parseText ctx env inp).commands =
      shiftCmds ctx.firstLine (Parse.parseText { firstLine := 0 } Parse.Env.empty inp).commands := by
  have hStart : Parse.LexState.start inp ctx.firstLine = shiftState ctx.firstLine (Parse.LexState.start inp 0) := by
    simp [Parse.LexState.start, shiftState]
  have hG : ({ env := env } : Parse.Grammar.State) = shiftGState ctx.firstLine env { env := Parse.Env.empty } := rfl
  unfold Parse.parseText Parse.parseTokens
  rw [hStart, hG]
  exact readTokens_plain ctx env ctx.firstLine { env := Parse.Env.empty }
    (Parse.LexState.start inp 0) (Parse.tokenBudget inp) ⟨rfl, hPlain, rfl⟩ rfl trivial

def rawArgText : Parse.RawArg → Option Bytes
  | .text b => some b
  | .block _ => none

def rawCmdText (rc : Parse.RawCommand) : Option (Nat × List Bytes) :=
  (rc.2.mapM rawArgText).map (rc.1, ·)

theorem rawArgs_eq_of_mapM {xs : List Parse.RawArg} {bs : List Bytes}
    (h : xs.mapM rawArgText = some bs) :
    xs = bs.map Parse.RawArg.text := by
  induction xs generalizing bs with
  | nil => simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h; subst h; rfl
  | cons a as ih =>
    cases a with
    | block _ => simp [rawArgText] at h
    | text b =>
      simp only [List.mapM_cons, rawArgText, Option.pure_def, Option.bind_eq_bind, Option.bind_some] at h
      cases hM : as.mapM rawArgText with
      | none => rw [hM] at h; cases h
      | some rest =>
        rw [hM] at h
        simp only [Option.bind_some, Option.some.injEq] at h
        subst h
        exact congrArg (Parse.RawArg.text b :: ·) (ih hM)

theorem rawCmds_eq_of_mapM {cs : List Parse.RawCommand} {ts : List (Nat × List Bytes)}
    (h : cs.mapM rawCmdText = some ts) :
    cs = ts.map (fun p => (p.1, p.2.map Parse.RawArg.text)) := by
  induction cs generalizing ts with
  | nil => simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h; subst h; rfl
  | cons c rest ih =>
    obtain ⟨ln, args⟩ := c
    simp only [List.mapM_cons, rawCmdText, Option.pure_def, Option.bind_eq_bind] at h
    cases hA : args.mapM rawArgText with
    | none => rw [hA] at h; cases h
    | some bs =>
      rw [hA] at h
      simp only [Option.map_some, Option.bind_some] at h
      cases hR : rest.mapM rawCmdText with
      | none => rw [hR] at h; cases h
      | some tail =>
        rw [hR] at h
        simp only [Option.bind_some, Option.some.injEq] at h
        subst h
        simp only [List.map_cons, rawArgs_eq_of_mapM hA, ih hR]

theorem plain_lex_single (pctx : Parse.Ctx) (env : Parse.Env) (inp : Bytes) (vals : List Bytes)
    (hPlain : inp.all plainByte = true)
    (hErr0 : (Parse.parseText { firstLine := 0 } Parse.Env.empty inp).error = none)
    (hCmd0 : (Parse.parseText { firstLine := 0 } Parse.Env.empty inp).commands.mapM rawCmdText = some [(0, vals)]) :
    (Parse.parseText pctx env inp).error = none ∧
    (Parse.parseText pctx env inp).commands = [(0 + pctx.firstLine, vals.map Parse.RawArg.text)] := by
  obtain ⟨hLE, hLC⟩ := parseText_plain pctx env inp hPlain
  rw [hErr0] at hLE
  rw [rawCmds_eq_of_mapM hCmd0] at hLC
  exact ⟨hLE, hLC⟩

theorem plain_lex_two (pctx : Parse.Ctx) (env : Parse.Env) (inp : Bytes) (vals1 vals2 : List Bytes)
    (hPlain : inp.all plainByte = true)
    (hErr0 : (Parse.parseText { firstLine := 0 } Parse.Env.empty inp).error = none)
    (hCmd0 : (Parse.parseText { firstLine := 0 } Parse.Env.empty inp).commands.mapM rawCmdText =
      some [(0, vals1), (0, vals2)]) :
    (Parse.parseText pctx env inp).error = none ∧
    (Parse.parseText pctx env inp).commands =
      [(0 + pctx.firstLine, vals1.map Parse.RawArg.text),
       (0 + pctx.firstLine, vals2.map Parse.RawArg.text)] := by
  obtain ⟨hLE, hLC⟩ := parseText_plain pctx env inp hPlain
  rw [hErr0] at hLE
  rw [rawCmds_eq_of_mapM hCmd0] at hLC
  exact ⟨hLE, hLC⟩

def valText : Parse.Value → Option Bytes
  | .text b => some b
  | .block _ => none

theorem vals_eq_of_mapM {xs : List Parse.Value} {bs : List Bytes}
    (h : xs.mapM valText = some bs) :
    xs = bs.map Parse.Value.text := by
  induction xs generalizing bs with
  | nil => simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h; subst h; rfl
  | cons a as ih =>
    cases a with
    | block _ => simp [valText] at h
    | text b =>
      simp only [List.mapM_cons, valText, Option.pure_def, Option.bind_eq_bind, Option.bind_some] at h
      cases hM : as.mapM valText with
      | none => rw [hM] at h; cases h
      | some rest =>
        rw [hM] at h
        simp only [Option.bind_some, Option.some.injEq] at h
        subst h
        exact congrArg (Parse.Value.text b :: ·) (ih hM)

theorem parseInto_hookA (fl : Parse.ParseFlags) (hOG : fl.oneGroup = true) (d : Queue.QueueData) :
    let cmds := (Queue.parseInto witnessTermParams { flags := fl } d false (bytes "set-hook -R @hook-b")).2.1
    cmds.isOk = true ∧
      ∀ cs, cmds = .ok cs →
        ∀ c ∈ cs, Queue.cmdNameStr c = "set-hook" ∧ c.has 'E' = false ∧ c.has 'B' = false ∧
          c.has 'R' = true ∧ c.args = [.text (bytes "@hook-b")] := by
  let inp : Bytes := bytes "set-hook -R @hook-b"
  let vals : List Bytes := ["set-hook", "-R", "@hook-b"].map bytes
  have hIn : (if ({ flags := fl } : Parse.Ctx).flags.oneGroup then Parse.Lex.cString inp else inp) = inp := by
    simp only [hOG, ↓reduceIte]; decide +kernel
  obtain ⟨hLE, hLC⟩ := plain_lex_single { flags := fl } d.env inp vals
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hEq := parseInto_single_cmd { flags := fl } rfl d false inp (0 + ({ flags := fl } : Parse.Ctx).firstLine) vals
    (by rw [hIn]; exact hLE) (by rw [hIn]; exact hLC) (List.cons_ne_nil _ _) (by decide) (by decide +kernel)
  refine ⟨by rw [hEq]; rfl, fun cs hCs c hc => ?_⟩
  rw [hEq, Except.ok.injEq] at hCs
  subst hCs
  simp only [List.mem_singleton] at hc
  subst hc
  rw [commandOf_cmdNameStr, commandOf_has, commandOf_has, commandOf_has, commandOf_args]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    vals_eq_of_mapM (bs := [bytes "@hook-b"]) (by decide +kernel)⟩

theorem parseInto_hookB (fl : Parse.ParseFlags) (hOG : fl.oneGroup = true) (d : Queue.QueueData) :
    let cmds := (Queue.parseInto witnessTermParams { flags := fl } d false (bytes "source-file /rc")).2.1
    cmds.isOk = true ∧
      ∀ cs, cmds = .ok cs →
        ∀ c ∈ cs, Queue.cmdNameStr c = "source-file" ∧ c.args = [.text (bytes "/rc")] := by
  let inp : Bytes := bytes "source-file /rc"
  let vals : List Bytes := ["source-file", "/rc"].map bytes
  have hIn : (if ({ flags := fl } : Parse.Ctx).flags.oneGroup then Parse.Lex.cString inp else inp) = inp := by
    simp only [hOG, ↓reduceIte]; decide +kernel
  obtain ⟨hLE, hLC⟩ := plain_lex_single { flags := fl } d.env inp vals
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hEq := parseInto_single_cmd { flags := fl } rfl d false inp (0 + ({ flags := fl } : Parse.Ctx).firstLine) vals
    (by rw [hIn]; exact hLE) (by rw [hIn]; exact hLC) (List.cons_ne_nil _ _) (by decide) (by decide +kernel)
  refine ⟨by rw [hEq]; rfl, fun cs hCs c hc => ?_⟩
  rw [hEq, Except.ok.injEq] at hCs
  subst hCs
  simp only [List.mem_singleton] at hc
  subst hc
  rw [commandOf_cmdNameStr, commandOf_args]
  exact ⟨by decide +kernel, vals_eq_of_mapM (bs := [bytes "/rc"]) (by decide +kernel)⟩

theorem parseInto_splitHook (fl : Parse.ParseFlags) (hOG : fl.oneGroup = true) (d : Queue.QueueData) :
    let cmds := (Queue.parseInto witnessTermParams { flags := fl } d false (bytes "set-environment -g SPLIT_HOOK fired")).2.1
    cmds.isOk = true ∧
      ∀ cs, cmds = .ok cs →
        ∀ c ∈ cs, Queue.cmdNameStr c = "set-environment" ∧ c.args = [.text (bytes "SPLIT_HOOK"), .text (bytes "fired")] := by
  let inp : Bytes := bytes "set-environment -g SPLIT_HOOK fired"
  let vals : List Bytes := ["set-environment", "-g", "SPLIT_HOOK", "fired"].map bytes
  have hIn : (if ({ flags := fl } : Parse.Ctx).flags.oneGroup then Parse.Lex.cString inp else inp) = inp := by
    simp only [hOG, ↓reduceIte]; decide +kernel
  obtain ⟨hLE, hLC⟩ := plain_lex_single { flags := fl } d.env inp vals
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hEq := parseInto_single_cmd { flags := fl } rfl d false inp (0 + ({ flags := fl } : Parse.Ctx).firstLine) vals
    (by rw [hIn]; exact hLE) (by rw [hIn]; exact hLC) (List.cons_ne_nil _ _) (by decide) (by decide +kernel)
  refine ⟨by rw [hEq]; rfl, fun cs hCs c hc => ?_⟩
  rw [hEq, Except.ok.injEq] at hCs
  subst hCs
  simp only [List.mem_singleton] at hc
  subst hc
  rw [commandOf_cmdNameStr, commandOf_args]
  exact ⟨by decide +kernel, vals_eq_of_mapM (bs := [bytes "SPLIT_HOOK", bytes "fired"]) (by decide +kernel)⟩

theorem parseInto_alertBell (fl : Parse.ParseFlags) (hOG : fl.oneGroup = true) (d : Queue.QueueData) :
    let cmds := (Queue.parseInto witnessTermParams { flags := fl } d false (bytes "set-environment -g ALERT_BELL fired; source-file /rc")).2.1
    cmds.isOk = true ∧
      ∀ cs, cmds = .ok cs →
        ∀ c ∈ cs,
          (Queue.cmdNameStr c = "set-environment" ∧ c.args = [.text (bytes "ALERT_BELL"), .text (bytes "fired")]) ∨
          (Queue.cmdNameStr c = "source-file" ∧ c.args = [.text (bytes "/rc")]) := by
  let inp : Bytes := bytes "set-environment -g ALERT_BELL fired; source-file /rc"
  let vals1 : List Bytes := ["set-environment", "-g", "ALERT_BELL", "fired"].map bytes
  let vals2 : List Bytes := ["source-file", "/rc"].map bytes
  have hIn : Parse.Lex.cString inp = inp := by decide +kernel
  obtain ⟨hLE, hLC⟩ := plain_lex_two { flags := fl } d.env inp vals1 vals2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hEq := parseInto_two_cmds { flags := fl } rfl hOG d false inp
    (0 + ({ flags := fl } : Parse.Ctx).firstLine) (0 + ({ flags := fl } : Parse.Ctx).firstLine) vals1 vals2
    (by rw [hIn]; exact hLE) (by rw [hIn]; exact hLC)
    (List.cons_ne_nil _ _) (by decide) (List.cons_ne_nil _ _) (by decide)
    (by decide +kernel) (by decide +kernel)
  refine ⟨by rw [hEq]; rfl, fun cs hCs c hc => ?_⟩
  rw [hEq, Except.ok.injEq] at hCs
  subst hCs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · rw [commandOf_cmdNameStr, commandOf_args]
    exact Or.inl ⟨by decide +kernel, vals_eq_of_mapM (bs := [bytes "ALERT_BELL", bytes "fired"]) (by decide +kernel)⟩
  · rw [commandOf_cmdNameStr, commandOf_args]
    exact Or.inr ⟨by decide +kernel, vals_eq_of_mapM (bs := [bytes "/rc"]) (by decide +kernel)⟩

theorem parseInto_api_error (fl : Parse.ParseFlags) (hOG : fl.oneGroup = true) (d : Queue.QueueData) :
    (Queue.parseInto witnessTermParams { flags := fl } d false (bytes "api")).2.1.isOk = false := by
  let inp : Bytes := bytes "api"
  have hIn : (if ({ flags := fl } : Parse.Ctx).flags.oneGroup then Parse.Lex.cString inp else inp) = inp := by
    simp only [hOG, ↓reduceIte]; decide +kernel
  obtain ⟨hLE, hLC⟩ := plain_lex_single { flags := fl } d.env inp [inp]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact parseInto_single_err { flags := fl } rfl d false inp (0 + ({ flags := fl } : Parse.Ctx).firstLine) [inp]
    (by rw [hIn]; exact hLE) (by rw [hIn]; exact hLC) (List.cons_ne_nil _ _) (by decide) (by decide +kernel)

theorem parseInto_binSh_error (fl : Parse.ParseFlags) (hOG : fl.oneGroup = true) (d : Queue.QueueData) :
    (Queue.parseInto witnessTermParams { flags := fl } d false (bytes "/bin/sh")).2.1.isOk = false := by
  let inp : Bytes := bytes "/bin/sh"
  have hIn : (if ({ flags := fl } : Parse.Ctx).flags.oneGroup then Parse.Lex.cString inp else inp) = inp := by
    simp only [hOG, ↓reduceIte]; decide +kernel
  obtain ⟨hLE, hLC⟩ := plain_lex_single { flags := fl } d.env inp [inp]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact parseInto_single_err { flags := fl } rfl d false inp (0 + ({ flags := fl } : Parse.Ctx).firstLine) [inp]
    (by rw [hIn]; exact hLE) (by rw [hIn]; exact hLC) (List.cons_ne_nil _ _) (by decide) (by decide +kernel)

theorem parseInto_size_error (fl : Parse.ParseFlags) (hOG : fl.oneGroup = true) (d : Queue.QueueData) :
    (Queue.parseInto witnessTermParams { flags := fl } d false (bytes "80x24")).2.1.isOk = false := by
  let inp : Bytes := bytes "80x24"
  have hIn : (if ({ flags := fl } : Parse.Ctx).flags.oneGroup then Parse.Lex.cString inp else inp) = inp := by
    simp only [hOG, ↓reduceIte]; decide +kernel
  obtain ⟨hLE, hLC⟩ := plain_lex_single { flags := fl } d.env inp [inp]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact parseInto_single_err { flags := fl } rfl d false inp (0 + ({ flags := fl } : Parse.Ctx).firstLine) [inp]
    (by rw [hIn]; exact hLE) (by rw [hIn]; exact hLC) (List.cons_ne_nil _ _) (by decide) (by decide +kernel)

theorem parseInto_sourceRc (pctx : Parse.Ctx) (hAl : pctx.aliases = []) (hOG : pctx.flags.oneGroup = false)
    (d : Queue.QueueData) (verbose : Bool) (d' : Queue.QueueData) (cmds : List Queue.Command) (v : List Bytes)
    (hP : Queue.parseInto witnessTermParams pctx d verbose sourceFileBody = (d', .ok cmds, v)) :
    ∀ c ∈ cmds, Queue.cmdNameStr c = "set-environment" ∧ c.args = [.text (bytes "SOURCED"), .text (bytes "yes")] := by
  let vals : List Bytes := ["set-environment", "-g", "SOURCED", "yes"].map bytes
  have hIn : (if pctx.flags.oneGroup then Parse.Lex.cString sourceFileBody else sourceFileBody) = sourceFileBody := by
    simp only [hOG, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨hLE, hLC⟩ := plain_lex_single pctx d.env sourceFileBody vals
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hEq := parseInto_single_cmd pctx hAl d verbose sourceFileBody (0 + pctx.firstLine) vals
    (by rw [hIn]; exact hLE) (by rw [hIn]; exact hLC) (List.cons_ne_nil _ _) (by decide) (by decide +kernel)
  have hRes : (Queue.parseInto witnessTermParams pctx d verbose sourceFileBody).2.1 = .ok cmds := by
    rw [hP]
  rw [hEq, Except.ok.injEq] at hRes
  subst hRes
  intro c hc
  simp only [List.mem_singleton] at hc
  subst hc
  rw [commandOf_cmdNameStr, commandOf_args]
  exact ⟨by decide +kernel, vals_eq_of_mapM (bs := [bytes "SOURCED", bytes "yes"]) (by decide +kernel)⟩

theorem parseInto_empty (pctx : Parse.Ctx) (_hAl : pctx.aliases = []) (hOG : pctx.flags.oneGroup = false)
    (d : Queue.QueueData) (verbose : Bool) (d' : Queue.QueueData) (cmds : List Queue.Command) (v : List Bytes)
    (hP : Queue.parseInto witnessTermParams pctx d verbose [] = (d', .ok cmds, v)) :
    cmds = [] := by
  have hRes : (Queue.parseInto witnessTermParams pctx d verbose []).2.1 = .ok cmds := by
    rw [hP]
  have hErr0 : (Parse.parseText { firstLine := 0 } Parse.Env.empty []).error = none := by decide +kernel
  have hCmd0 : (Parse.parseText { firstLine := 0 } Parse.Env.empty []).commands.mapM rawCmdText = some [] := by
    decide +kernel
  obtain ⟨hLE, hLC⟩ := parseText_plain pctx d.env [] rfl
  rw [hErr0] at hLE
  rw [rawCmds_eq_of_mapM hCmd0] at hLC
  have hLE' : (Parse.parseText pctx d.env []).error = none := hLE
  have hLC' : (Parse.parseText pctx d.env []).commands = [] := hLC
  unfold Queue.parseInto Queue.parseText witnessTermParams at hRes
  rw [buildParsed_eq_fastBuilder 24] at hRes
  dsimp only at hRes
  simp only [hOG, Bool.false_eq_true, ↓reduceIte] at hRes
  rw [hLE', hLC'] at hRes
  unfold fastBuilder at hRes
  rw [fastCommands_nil] at hRes
  simp only [List.map_nil, Except.ok.injEq] at hRes
  exact hRes.symm

theorem cmdInGraph_simple (ctx : Queue.Context) (c : Queue.Command)
    (hName : Queue.cmdNameStr c = "set-environment" ∨ Queue.cmdNameStr c = "source-file")
    (hTextArgs : ∀ v ∈ c.args, ∃ t, v = .text t) :
    Queue.CmdInGraph witnessTermParams witnessTermHooks witnessTermCalls ctx c := by
  have hFlat : Queue.CmdInGraphFlat witnessTermParams witnessTermHooks witnessTermCalls ctx c := by
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · intro h; rcases hName with h1 | h1 <;> (rw [h1] at h; exact absurd h (by decide))
    · intro h; rcases hName with h1 | h1 <;> (rw [h1] at h; exact absurd h (by decide))
    · intro h; rcases h with h | h <;> rcases hName with h1 | h1 <;> (rw [h1] at h; exact absurd h (by decide))
    · intro _ _ _ _ h; rcases hName with h1 | h1 <;> (rw [h1] at h; exact absurd h (by decide))
  refine ⟨hFlat, ?_⟩
  have hVal : ∀ (vs : List Parse.Value), (∀ v ∈ vs, ∃ t, v = .text t) →
      Queue.ValListOk (Queue.CmdInGraphFlat witnessTermParams witnessTermHooks witnessTermCalls ctx) c.file false vs := by
    intro vs
    induction vs with
    | nil => intro _; exact trivial
    | cons a as ih =>
      intro hAll
      obtain ⟨t, rfl⟩ := hAll a (List.mem_cons_self ..)
      exact ⟨trivial, ih (fun v hv => hAll v (List.mem_cons_of_mem _ hv))⟩
  exact hVal c.args hTextArgs

theorem witnessTerm_hooksWellTyped :
    Queue.HooksWellTyped (· = witnessTermState) witnessTermParams witnessTermHooks := by
  intro st hSt target name owner entry hOpt
  subst hSt
  obtain ⟨hNm, hCases⟩ := witnessTerm_hookOption_cases target name owner entry hOpt
  refine ⟨?_, ?_⟩
  · intro pair hMem
    rcases hCases with hGS | hGW | hS0 | hAB
    · simp only [witnessTermOptions, witnessOptions, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hGS
      rcases hGS with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl)
      · cases hMem
      · cases hMem
      · cases hMem
      · cases hMem
      · cases hMem
      · cases hMem
      · cases hMem
      · cases hMem
      · simp only [splitHookEntry, Options.options_array_items, List.mem_singleton] at hMem
        exact ⟨0, bytes "set-environment -g SPLIT_HOOK fired", hMem, Or.inr (fun _ _ d => (parseInto_splitHook _ rfl d).1)⟩
      · simp only [termHookAEntry, Options.options_array_items, List.mem_singleton] at hMem
        exact ⟨0, bytes "set-hook -R @hook-b", hMem, Or.inr (fun _ _ d => (parseInto_hookA _ rfl d).1)⟩
      · simp only [termHookBEntry, Options.options_array_items, List.mem_singleton] at hMem
        exact ⟨0, bytes "source-file /rc", hMem, Or.inr (fun _ _ d => (parseInto_hookB _ rfl d).1)⟩
    · simp only [witnessTermOptions, witnessOptions, List.mem_cons, List.not_mem_nil, or_false] at hGW
      rcases hGW with rfl | rfl | rfl | rfl | rfl | rfl <;> cases hMem
    · subst hS0; cases hMem
    · subst hAB
      simp only [alertBellHookEntry, Options.options_array_items, List.mem_singleton] at hMem
      exact ⟨0, bytes "set-environment -g ALERT_BELL fired; source-file /rc", hMem,
        Or.inr (fun _ _ d => (parseInto_alertBell _ rfl d).1)⟩
  · intro hTarget pair hMem
    rcases hCases with hGS | hGW | hS0 | hAB
    · simp only [witnessTermOptions, witnessOptions, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hGS
      rcases hGS with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl)
      · cases hMem
      · cases hMem
      · dsimp only at hNm; subst hNm; exact (defaultShell_not_hookTarget hTarget).elim
      · dsimp only at hNm; subst hNm; exact (defaultSize_not_hookTarget hTarget).elim
      · cases hMem
      · cases hMem
      · cases hMem
      · exact Or.inl (by rw [← hNm]; decide +kernel)
      · simp only [splitHookEntry, Queue.hookEntryValues, List.filterMap, List.mergeSort, List.mem_singleton] at hMem
        subst hMem
        exact Or.inr (Or.inr (fun _ _ d => (parseInto_splitHook _ rfl d).1))
      · exact Or.inl (by rw [← hNm]; decide +kernel)
      · exact Or.inl (by rw [← hNm]; decide +kernel)
    · simp only [witnessTermOptions, witnessOptions, List.mem_cons, List.not_mem_nil, or_false] at hGW
      rcases hGW with rfl | rfl | rfl | rfl | rfl | rfl <;> cases hMem
    · subst hS0; cases hMem
    · subst hAB
      simp only [alertBellHookEntry, Queue.hookEntryValues, List.filterMap, List.mergeSort, List.mem_singleton] at hMem
      subst hMem
      exact Or.inr (Or.inr (fun _ _ d => (parseInto_alertBell _ rfl d).1))

theorem witnessTerm_hookBodies :
    Queue.HookBodiesOk (· = witnessTermState) witnessTermParams witnessTermHooks witnessTermCalls := by
  intro st hSt target name owner entry hOpt idx text hPair cmds hCmds ctx c hFmt hc
  subst hSt
  obtain ⟨hNm, hCases⟩ := witnessTerm_hookOption_cases target name owner entry hOpt
  rcases hCmds with hHC | ⟨inv, t, fl, d, d', v, hOG, hParse⟩
  · cases hHC
  · have hOkEq : (Queue.parseInto witnessTermParams { flags := fl } d false text).2.1 = .ok cmds := by
      change (Queue.parseInto witnessTermParams { witnessTermParams.parseContext witnessTermState inv t with flags := fl } d false text).2.1 = .ok cmds
      rw [hParse]
    have hMemBoth : text = bytes "set-environment -g SPLIT_HOOK fired" ∨
        text = bytes "set-environment -g ALERT_BELL fired; source-file /rc" ∨
        (entry = termHookAEntry ∧ text = bytes "set-hook -R @hook-b") ∨
        text = bytes "source-file /rc" ∨
        text = bytes "api" ∨
        text = bytes "/bin/sh" ∨
        text = bytes "80x24" := by
      rcases hCases with hGS | hGW | hS0 | hAB
      · simp only [witnessTermOptions, witnessOptions, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hGS
        rcases hGS with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl)
        · rcases hPair with h | h <;> cases h
        · rcases hPair with h | h <;> cases h
        · rcases hPair with h1 | h2
          · cases h1
          · simp only [Queue.hookEntryValues, List.mem_singleton, Prod.mk.injEq] at h2
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h2.2)))))
        · rcases hPair with h1 | h2
          · cases h1
          · simp only [Queue.hookEntryValues, List.mem_singleton, Prod.mk.injEq] at h2
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h2.2)))))
        · rcases hPair with h | h <;> cases h
        · rcases hPair with h | h <;> cases h
        · rcases hPair with h | h <;> cases h
        · rcases hPair with h1 | h2
          · cases h1
          · simp only [Queue.hookEntryValues, List.mem_singleton, Prod.mk.injEq] at h2
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h2.2))))
        · rcases hPair with h1 | h2
          · simp only [splitHookEntry, Options.options_array_items, List.mem_singleton, Prod.mk.injEq,
              Options.Scalar.command.injEq] at h1
            exact Or.inl h1.2
          · simp only [splitHookEntry, Queue.hookEntryValues, List.filterMap, List.mergeSort,
              List.mem_singleton, Prod.mk.injEq] at h2
            exact Or.inl h2.2
        · rcases hPair with h1 | h2
          · simp only [termHookAEntry, Options.options_array_items, List.mem_singleton, Prod.mk.injEq,
              Options.Scalar.command.injEq] at h1
            exact Or.inr (Or.inr (Or.inl ⟨rfl, h1.2⟩))
          · simp only [termHookAEntry, Queue.hookEntryValues, List.filterMap, List.mergeSort,
              List.mem_singleton, Prod.mk.injEq] at h2
            exact Or.inr (Or.inr (Or.inl ⟨rfl, h2.2⟩))
        · rcases hPair with h1 | h2
          · simp only [termHookBEntry, Options.options_array_items, List.mem_singleton, Prod.mk.injEq,
              Options.Scalar.command.injEq] at h1
            exact Or.inr (Or.inr (Or.inr (Or.inl h1.2)))
          · simp only [termHookBEntry, Queue.hookEntryValues, List.filterMap, List.mergeSort,
              List.mem_singleton, Prod.mk.injEq] at h2
            exact Or.inr (Or.inr (Or.inr (Or.inl h2.2)))
      · simp only [witnessTermOptions, witnessOptions, List.mem_cons, List.not_mem_nil, or_false] at hGW
        rcases hGW with rfl | rfl | rfl | rfl | rfl | rfl <;> (rcases hPair with h | h <;> cases h)
      · subst hS0; rcases hPair with h | h <;> cases h
      · subst hAB
        rcases hPair with h1 | h2
        · simp only [alertBellHookEntry, Options.options_array_items, List.mem_singleton, Prod.mk.injEq,
            Options.Scalar.command.injEq] at h1
          exact Or.inr (Or.inl h1.2)
        · simp only [alertBellHookEntry, Queue.hookEntryValues, List.filterMap, List.mergeSort,
            List.mem_singleton, Prod.mk.injEq] at h2
          exact Or.inr (Or.inl h2.2)
    rcases hMemBoth with rfl | rfl | ⟨rfl, rfl⟩ | rfl | rfl | rfl | rfl
    · obtain ⟨hN, hArgs⟩ := (parseInto_splitHook fl hOG d).2 cmds hOkEq c hc
      exact cmdInGraph_simple ctx c (Or.inl hN) (fun v hv => by rw [hArgs] at hv; simp at hv; rcases hv with rfl | rfl <;> exact ⟨_, rfl⟩)
    · rcases (parseInto_alertBell fl hOG d).2 cmds hOkEq c hc with ⟨hN, hArgs⟩ | ⟨hN, hArgs⟩
      · exact cmdInGraph_simple ctx c (Or.inl hN) (fun v hv => by rw [hArgs] at hv; simp at hv; rcases hv with rfl | rfl <;> exact ⟨_, rfl⟩)
      · exact cmdInGraph_simple ctx c (Or.inr hN) (fun v hv => by rw [hArgs] at hv; simp at hv; subst hv; exact ⟨_, rfl⟩)
    · obtain ⟨hN, _, _, _, hArgs⟩ := (parseInto_hookA fl hOG d).2 cmds hOkEq c hc
      refine ⟨⟨⟨fun h => by rw [hN] at h; exact absurd h (by decide),
        fun h => by rw [hN] at h; exact absurd h (by decide),
        fun h => by rcases h with h | h <;> (rw [hN] at h; exact absurd h (by decide))⟩, ?_⟩, ?_⟩
      · intro st0 q0 prep0 evName _ _ _ _ hPrep hExp _
        rw [hArgs] at hExp
        simp only [Queue.expand, witnessTermParams, List.headD_cons, Queue.valueText, Except.ok.injEq] at hExp
        subst hExp
        have hCS : Parse.Lex.cString (bytes "@hook-b") = bytes "@hook-b" := by decide +kernel
        rw [hCS]
        refine ⟨by simp [witnessTermHooks], fun a hA _ => ?_⟩
        rw [hFmt, Option.some.injEq] at hA
        subst hA
        exact ⟨hNm.symm, rfl⟩
      · rw [hArgs]; exact ⟨trivial, trivial⟩
    · obtain ⟨hN, hArgs⟩ := (parseInto_hookB fl hOG d).2 cmds hOkEq c hc
      exact cmdInGraph_simple ctx c (Or.inr hN) (fun v hv => by rw [hArgs] at hv; simp at hv; subst hv; exact ⟨_, rfl⟩)
    · have hErr := parseInto_api_error fl hOG d
      rw [hOkEq] at hErr; cases hErr
    · have hErr := parseInto_binSh_error fl hOG d
      rw [hOkEq] at hErr; cases hErr
    · have hErr := parseInto_size_error fl hOG d
      rw [hOkEq] at hErr; cases hErr

theorem witnessTerm_sourceBodies :
    Queue.SourceBodiesOk (· = witnessTermState) witnessTermParams witnessTermHooks witnessTermCalls witnessTermSourceTree := by
  intro text hText st hSt pctx d d' verbose cmds v hAl hOG hParse ctx c _ hc
  subst hSt
  obtain ⟨_, _, hAliases⟩ := hAl
  have hAlNil : pctx.aliases = [] := hAliases
  rcases hText with ⟨path, hMem⟩ | hStdin
  · simp only [witnessTermSourceTree, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
      Except.ok.injEq] at hMem
    rcases hMem with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · obtain ⟨hN, hArgs⟩ := parseInto_sourceRc pctx hAlNil hOG d verbose d' cmds v hParse c hc
      exact cmdInGraph_simple ctx c (Or.inl hN) (fun val hv => by rw [hArgs] at hv; simp at hv; rcases hv with rfl | rfl <;> exact ⟨_, rfl⟩)
    · have hEmpty := parseInto_empty pctx hAlNil hOG d verbose d' cmds v hParse
      subst hEmpty; cases hc
  · cases hStdin

theorem witnessTermInputs :
    Queue.TermInputs (· = witnessTermState) witnessTermParams witnessTermSourceTree
      witnessTermHooks witnessTermCalls := {
  acyclic := witnessTerm_acyclic
  sourceTreeEq := rfl
  treeGlobTotal := Or.inr (by decide +kernel)
  stdinAvailable := Or.inl (by decide +kernel)
  safe := by
    intro exec hExec st q prep inv step data hRun
    have hEq : exec = witnessTermExecQueued := Option.some.inj hExec.symm
    subst hEq
    unfold witnessTermExecQueued at hRun
    split at hRun
    · split at hRun <;> (cases Option.some.inj hRun; exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩)
    · cases Option.some.inj hRun; exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
  delegateTotal := by
    intro st hSt q prep inv _
    unfold Queue.delegated witnessTermParams witnessTermExecQueued
    dsimp only
    split
    · split
      · exact ⟨_, _, rfl, Or.inl rfl, Nat.le_refl _, rfl, hSt, (fun _ h => by cases h), by simp [Queue.splitWaitPane]⟩
      · exact ⟨_, _, rfl, Or.inr rfl, Nat.le_refl _, rfl, hSt, (fun _ h => by cases h), by simp [Queue.splitWaitPane]⟩
    · exact ⟨_, _, rfl, Or.inr rfl, Nat.le_refl _, rfl, hSt, (fun _ h => by cases h), by simp [Queue.splitWaitPane]⟩
  lifecycleStateOk := by
    intro _ st _ q prep inv step data _ hDel hNone
    unfold Queue.delegated witnessTermParams witnessTermExecQueued at hDel
    dsimp only at hDel
    split at hDel
    · split at hDel <;> (cases Option.some.inj hDel; cases hNone)
    · cases Option.some.inj hDel; cases hNone
  chooseJobTotal := fun ids hNe => by
    cases ids with
    | nil => exact (hNe rfl).elim
    | cons a _ => exact ⟨a, List.mem_cons_self .., rfl⟩
  resolveTotal := fun _ hSt _ _ _ _ => hSt ▸ Find.resolve_not_fatal witnessTermState_toFind_wf
  expandTotal := fun _ _ _ _ _ _ => rfl
  cwdTotal := fun _ _ => rfl
  shellTotal := fun _ => Bool.false_ne_true
  eventFilterTotal := fun _ h => by cases h
  hooksWellTyped := witnessTerm_hooksWellTyped
  hookBodies := witnessTerm_hookBodies
  sourceBodies := witnessTerm_sourceBodies
  waitNoAfterHook := fun name hMem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
    unfold witnessTermParams Queue.pinnedMetadata
    dsimp only
    rcases hMem with h | h | h | h <;> (rw [h]; rfl)
}

theorem witnessTermQState_wf : witnessTermQState.queue.WellFormed := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [witnessTermQState, Queue.QueueData.allItems]
  · intro it hit cmd _
    simp only [witnessTermQState, Queue.QueueData.allItems, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.mem_singleton] at hit
    subst hit; rfl
  · intro _ _ hCh; cases hCh
  · intro _ hJ; cases hJ
  · intro key
    cases key <;> simp [witnessTermQState, Exec.queued, Queue.get, Queue.QueueData.openSources,
      Queue.QueueData.allItems, Queue.sourceCallbackFor, witnessTermItem]
  · intro _ hW; cases hW
  · simp [witnessTermQState]
  · simp [witnessTermQState, Exec.queued]
  · intro it hit
    simp only [witnessTermQState, Queue.QueueData.allItems, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.mem_singleton] at hit
    subst hit; decide +kernel
  · simp [witnessTermQState, Exec.queued]
  · intro _ hJ; cases hJ
  · intro _ hJ; cases hJ
  · intro e he it hit
    simp only [witnessTermQState, List.mem_singleton] at he
    subst he; cases hit
  · intro it hit _
    simp only [witnessTermQState, Queue.QueueData.allItems, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.mem_singleton] at hit
    subst hit; exact ⟨_, rfl⟩
  · simp [witnessTermQState, Exec.queued, Queue.QueueData.waitRefs]
  · intro _ hJ; cases hJ

theorem witnessTermQState_cmds :
    ∀ it ∈ witnessTermQState.queue.allItems, ∀ cmd, it.body = .command cmd →
      Queue.CmdInGraph witnessTermParams witnessTermHooks witnessTermCalls
        (Queue.contextAt witnessTermQState.queue it.context) cmd := by
  intro it hit cmd hB
  simp only [witnessTermQState, Queue.QueueData.allItems, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.mem_singleton] at hit
  subst hit
  cases hB
  have hName : Queue.cmdNameStr (Queue.setHookRCmd (bytes "@hook-a")) = "set-hook" :=
    Queue.setHookRCmd_nameStr (bytes "@hook-a")
  refine ⟨⟨⟨fun h => by rw [hName] at h; exact absurd h (by decide),
    fun h => by rw [hName] at h; exact absurd h (by decide),
    fun h => by rcases h with h | h <;> (rw [hName] at h; exact absurd h (by decide))⟩, ?_⟩, ⟨trivial, trivial⟩⟩
  intro _ _ _ evName _ _ _ _ _ hExp _
  simp only [Queue.expand, witnessTermParams, Queue.setHookRCmd, List.headD_cons, Queue.valueText, Except.ok.injEq] at hExp
  subst hExp
  have hCS : Parse.Lex.cString (bytes "@hook-a") = bytes "@hook-a" := by decide +kernel
  rw [hCS]
  exact ⟨by simp [witnessTermHooks], fun a hA _ => by simp [Queue.contextAt, witnessTermQState, witnessTermItem, Queue.get] at hA⟩

theorem witnessTerm_drain_terminates :
    ∃ f final,
      (Queue.drain witnessTermParams f witnessTermQState (Queue.startScan witnessTermQState.state) = .done final ∨
       Queue.drain witnessTermParams f witnessTermQState (Queue.startScan witnessTermQState.state) = .blocked final) ∧
      final.queue.WellFormed ∧
      final.queue.cfgFinished = true ∧
      final.queue.jobs = [] ∧
      (∀ k ∈ (Queue.startScan final.state).keys,
        (Queue.items final.queue k).head?.all (·.phase == .waiting) = true) ∧
      (Queue.drain witnessTermParams f witnessTermQState (Queue.startScan witnessTermQState.state) = .done final →
        ∀ e ∈ final.queue.queues, e.2 = []) ∧
      (Queue.drain witnessTermParams f witnessTermQState (Queue.startScan witnessTermQState.state) = .blocked final →
        ∃ e ∈ final.queue.queues, e.2 ≠ []) :=
  Queue.drain_terminates witnessTermInputs witnessTermQState witnessTermQState_wf rfl
    ⟨fun e he => by simp [witnessTermQState] at he; subst he; decide,
     fun it hit => by simp [witnessTermQState, Queue.QueueData.allItems] at hit; subst hit; decide⟩
    rfl (fun _ h => by cases h)
    (fun cid hPos => by
      simp [witnessTermQState, Exec.queued, Queue.QueueData.openSources, Queue.QueueData.allItems,
        Queue.sourceCallbackFor, witnessTermItem] at hPos)
    (fun k => by
      simp [witnessTermQState, Exec.queued, Queue.QueueData.openSources, Queue.QueueData.allItems,
        Queue.sourceCallbackFor, witnessTermItem])
    (fun it hit _ hB => by
      simp [witnessTermQState, Queue.QueueData.allItems] at hit; subst hit; cases hB)
    witnessTermQState_cmds
    (fun _ hJ => by cases hJ)

theorem witnessTerm_hooks_terminate :
    witnessTermHooks ≠ [] ∧
    ∃ f final,
      (Queue.drain witnessTermParams f witnessTermQState (Queue.startScan witnessTermQState.state) = .done final ∨
       Queue.drain witnessTermParams f witnessTermQState (Queue.startScan witnessTermQState.state) = .blocked final) ∧
      final.queue.WellFormed ∧
      final.queue.cfgFinished = true ∧
      final.queue.jobs = [] := by
  obtain ⟨f, final, hRes, hWf, hCfg, hJobs, _, _, _⟩ :=
    Queue.hooks_terminate witnessTermInputs witnessTermQState witnessTermQState_wf rfl
      ⟨fun e he => by simp [witnessTermQState] at he; subst he; decide,
       fun it hit => by simp [witnessTermQState, Queue.QueueData.allItems] at hit; subst hit; decide⟩
      rfl (fun _ h => by cases h)
      (fun cid hPos => by
        simp [witnessTermQState, Exec.queued, Queue.QueueData.openSources, Queue.QueueData.allItems,
          Queue.sourceCallbackFor, witnessTermItem] at hPos)
      (fun k => by
        simp [witnessTermQState, Exec.queued, Queue.QueueData.openSources, Queue.QueueData.allItems,
          Queue.sourceCallbackFor, witnessTermItem])
      (fun it hit _ hB => by
        simp [witnessTermQState, Queue.QueueData.allItems] at hit; subst hit; cases hB)
      witnessTermQState_cmds
      (fun _ hJ => by cases hJ)
  exact ⟨List.cons_ne_nil _ _, f, final, hRes, hWf, hCfg, hJobs⟩

theorem drain_eq_stopped (p : Queue.Params) (f : Nat) (q : Queue.QState) (scan : Queue.Scan)
    (hStop : Queue.action p q.queue scan = .stop) :
    Queue.drain p f q scan = Queue.stopped q := by
  cases f with
  | zero => simp [Queue.drain, hStop]
  | succ m => simp [Queue.drain, hStop, Queue.advance]

theorem drain_stopped_unique (p : Queue.Params) (f1 f2 : Nat) (q : Queue.QState) (scan : Queue.Scan)
    (a b : Queue.QState)
    (h1 : Queue.drain p f1 q scan = .done a)
    (h2 : Queue.drain p f2 q scan = .done b ∨ Queue.drain p f2 q scan = .blocked b) :
    a = b := by
  induction f1 generalizing f2 q scan with
  | zero =>
    unfold Queue.drain at h1
    cases hAct : Queue.action p q.queue scan with
    | stop =>
      rw [hAct] at h1
      rw [drain_eq_stopped p f2 q scan hAct] at h2
      rcases h2 with h2' | h2'
      · exact Option.some.inj (congrArg (fun | .done x => some x | _ => none) (h1.symm.trans h2'))
      · cases h1.symm.trans h2'
    | fire _ _ _ | rescan | complete _ | outside _ => rw [hAct] at h1; cases h1
  | succ m1 ih =>
    cases f2 with
    | zero =>
      unfold Queue.drain at h2
      cases hAct : Queue.action p q.queue scan with
      | stop =>
        rw [hAct] at h2
        rw [drain_eq_stopped p (m1 + 1) q scan hAct] at h1
        rcases h2 with h2' | h2'
        · exact Option.some.inj (congrArg (fun | .done x => some x | _ => none) (h1.symm.trans h2'))
        · cases h1.symm.trans h2'
      | fire _ _ _ | rescan | complete _ | outside _ =>
        rw [hAct] at h2; rcases h2 with h | h <;> cases h
    | succ m2 =>
      simp only [Queue.drain] at h1 h2
      cases hAdv : Queue.advance p q (Queue.action p q.queue scan) scan with
      | error r =>
        rw [hAdv] at h1 h2
        rcases h2 with h2' | h2'
        · exact Option.some.inj (congrArg (fun | .done x => some x | _ => none) (h1.symm.trans h2'))
        · cases h1.symm.trans h2'
      | ok next =>
        rw [hAdv] at h1 h2
        exact ih m2 next.1 next.2 h1 h2

theorem witnessTerm_hooks_terminate_concrete :
    witnessTermHooks = [bytes "@hook-a", bytes "@hook-b"] ∧
    ∃ final,
      Queue.drain witnessTermParams 20 witnessTermQState (Queue.startScan witnessTermQState.state) = .done final ∧
      final.queue.WellFormed ∧
      final.queue.cfgFinished = true ∧
      final.queue.jobs = [] ∧
      (Queue.get final.queue.hookCounts (.globalSession, bytes "@hook-a")).map Hooks.Count.fires = some 1 ∧
      (Queue.get final.queue.hookCounts (.globalSession, bytes "@hook-b")).map Hooks.Count.fires = some 1 ∧
      envValue final.queue.environment.global "SOURCED" = some (bytes "yes") := by
  have hCheck :
      (match Queue.drain witnessTermParams 20 witnessTermQState (Queue.startScan witnessTermQState.state) with
      | .done final =>
          (Queue.get final.queue.hookCounts (.globalSession, bytes "@hook-a")).map Hooks.Count.fires == some 1 &&
          (Queue.get final.queue.hookCounts (.globalSession, bytes "@hook-b")).map Hooks.Count.fires == some 1 &&
          envValue final.queue.environment.global "SOURCED" == some (bytes "yes")
      | _ => false) = true := by
    unfold witnessTermParams
    rw [buildParsed_eq_fastBuilder 24]
    decide +kernel
  obtain ⟨_, f, final0, hRes0, hWf0, hCfg0, hJobs0⟩ := witnessTerm_hooks_terminate
  cases hRun : Queue.drain witnessTermParams 20 witnessTermQState (Queue.startScan witnessTermQState.state) with
  | blocked _ | outside _ | exhausted => simp [hRun] at hCheck
  | done final =>
    have hEq := drain_stopped_unique witnessTermParams 20 f witnessTermQState
      (Queue.startScan witnessTermQState.state) final final0 hRun hRes0
    subst hEq
    simp only [hRun, Bool.and_eq_true, beq_iff_eq, and_assoc] at hCheck
    obtain ⟨hA, hB, hSrc⟩ := hCheck
    exact ⟨rfl, final, rfl, hWf0, hCfg0, hJobs0, hA, hB, hSrc⟩

theorem prepare_empty_eq (p : Queue.Params) (st : State) (q : Queue.QueueData)
    (item : Queue.Item) (cmd : Queue.Command)
    (cl tc : Option Nat) (tgt : Find.FindState)
    (hCl : (Queue.invocationFor p st q item).client = cl)
    (hTc : Find.findClient (toFind p.given st) ⟨cl, (Queue.invocationFor p st q item).current⟩ none = tc)
    (hTgt : (Find.fromClient (toFind p.given st) tc {}).getD {} = tgt) :
    Queue.prepare p st q item cmd {} =
      .ok (q, ⟨cl, tc, tgt, item, cmd⟩, Queue.invocationFor p st q item, false) := by
  unfold Queue.prepare
  dsimp only
  simp only [Option.bind_none, Option.isSome_none, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  rw [hCl, hTc]
  simp only [Queue.targetFor, hTgt, Bind.bind, Except.bind, Option.elim_none, Pure.pure, Except.pure,
    Bool.false_eq_true, ↓reduceIte]

def sigCyclicTarget : Find.FindState :=
  { session := some 0, link := some ⟨0, 0⟩, window := some 0, pane := some 0, index := -1 }

theorem sigCyclic_findClient_target :
    Find.findClient (toFind sigCyclicParams.given sigCyclicState) ⟨some 1, {}⟩ none = some 0 ∧
    Find.findClient (toFind sigCyclicParams.given sigCyclicState) ⟨some 2, {}⟩ none = some 0 ∧
    Find.findClient (toFind sigCyclicParams.given sigCyclicState) ⟨some 0, {}⟩ none = some 0 ∧
    (Find.fromClient (toFind sigCyclicParams.given sigCyclicState) (some 0) {}).getD {} = sigCyclicTarget := by
  decide +kernel

def sigCyclicCh : Queue.Channel := { waiters := [1, 4] }

def sigCyclicRes : Queue.ChannelResult :=
  ⟨Queue.removeWoken { sigCyclicCh with waiters := [] }, sigCyclicCh.waiters, .normal, none⟩

def sigCyclicSigPrep : Queue.Prepared :=
  { client := some 1, targetClient := some 0, target := sigCyclicTarget, parent := sigItem, command := sigSignalCmd }

def sigCyclicAfterSig : Queue.QState :=
  ⟨sigCyclicQState.state,
    Queue.queueAfter sigCyclicParams sigCyclicQState.state
      (Queue.waitData (Queue.begun sigCyclicParams sigCyclicQState sigItem) (bytes "gate") sigCyclicRes)
      (some 1) sigCyclicSigPrep .normal⟩

def sigCyclicForF2 : Queue.QState :=
  ⟨sigCyclicAfterSig.state, Queue.setItems sigCyclicAfterSig.queue (some 2) [sigF2]⟩

def sigCyclicPrep2 : Queue.Prepared :=
  { client := some 2, targetClient := some 0, target := sigCyclicTarget, parent := sigF2, command := sigFollow2Cmd }

def sigCyclicStep2 : Step :=
  { state := sigCyclicState, status := .ok, lines := [bytes "c2"] }

def sigCyclicMid : Queue.QState :=
  Queue.ordinaryNext sigCyclicParams sigCyclicForF2 (some 2) sigCyclicPrep2 sigCyclicStep2
    (Queue.begun sigCyclicParams sigCyclicForF2 sigF2)

def sigCyclicForF0 : Queue.QState :=
  ⟨sigCyclicMid.state, Queue.setItems sigCyclicMid.queue (some 0) [sigF0]⟩

def sigCyclicPrep0 : Queue.Prepared :=
  { client := some 0, targetClient := some 0, target := sigCyclicTarget, parent := sigF0, command := sigFollow0Cmd }

def sigCyclicStep0 : Step :=
  { state := sigCyclicState, status := .ok, lines := [bytes "c0"] }

def sigCyclicFinal : Queue.QState :=
  Queue.ordinaryNext sigCyclicParams sigCyclicForF0 (some 0) sigCyclicPrep0 sigCyclicStep0
    (Queue.begun sigCyclicParams sigCyclicForF0 sigF0)

theorem witnessWaitFor_signal_cyclic_order :
    ∃ qFinal,
      Queue.run sigCyclicParams sigCyclicQState = .done qFinal ∧
      Queue.signalDrainOrder sigCyclicQState.state.clients.length (some 1) = [2, 0] ∧
      qFinal.queue.output =
        [⟨some 2, .stdout, bytes "c2"⟩,
         ⟨some 0, .control, bytes "%begin 3 3 1"⟩,
         ⟨some 0, .control, bytes "c0"⟩,
         ⟨some 0, .control, bytes "%end 3 3 1"⟩] := by
  obtain ⟨hFc1, hFc2, hFc0, hFrom0⟩ := sigCyclic_findClient_target
  have hInvSig : (Queue.invocationFor sigCyclicParams sigCyclicQState.state
      (Queue.begun sigCyclicParams sigCyclicQState sigItem) sigItem).client = some 1 ∧
      (Queue.invocationFor sigCyclicParams sigCyclicQState.state
      (Queue.begun sigCyclicParams sigCyclicQState sigItem) sigItem).current = {} := by
    decide +kernel
  have hInv2 : (Queue.invocationFor sigCyclicParams sigCyclicForF2.state
      (Queue.begun sigCyclicParams sigCyclicForF2 sigF2) sigF2).client = some 2 ∧
      (Queue.invocationFor sigCyclicParams sigCyclicForF2.state
      (Queue.begun sigCyclicParams sigCyclicForF2 sigF2) sigF2).current = {} := by
    decide +kernel
  have hInv0 : (Queue.invocationFor sigCyclicParams sigCyclicForF0.state
      (Queue.begun sigCyclicParams sigCyclicForF0 sigF0) sigF0).client = some 0 ∧
      (Queue.invocationFor sigCyclicParams sigCyclicForF0.state
      (Queue.begun sigCyclicParams sigCyclicForF0 sigF0) sigF0).current = {} := by
    decide +kernel
  have hSigReady : Queue.ReadyCommand sigCyclicParams sigCyclicQState (some 1) sigItem sigSignalCmd sigCyclicSigPrep := {
    fresh := rfl
    body := rfl
    alive := rfl
    parent := rfl
    command := rfl
    prepared := prepare_empty_eq sigCyclicParams sigCyclicQState.state
      (Queue.begun sigCyclicParams sigCyclicQState sigItem) sigItem sigSignalCmd
      (some 1) (some 0) sigCyclicTarget hInvSig.1 (hInvSig.2 ▸ hFc1) hFrom0
  }
  have hWaitCmd : Queue.ChannelCommand sigCyclicSigPrep.command (bytes "gate") := {
    command := by decide +kernel
    ordinary := by decide +kernel
    noList := by decide +kernel
    noNamed := by decide +kernel
    channel := by decide +kernel
  }
  have hOrd2 : Queue.OrdinaryStep sigCyclicParams sigCyclicForF2 (some 2) sigF2 sigFollow2Cmd sigCyclicPrep2 sigCyclicStep2
      (Queue.begun sigCyclicParams sigCyclicForF2 sigF2) := {
    fresh := rfl
    body := rfl
    alive := rfl
    parent := rfl
    command := rfl
    prepared := prepare_empty_eq sigCyclicParams sigCyclicForF2.state
      (Queue.begun sigCyclicParams sigCyclicForF2 sigF2) sigF2 sigFollow2Cmd
      (some 2) (some 0) sigCyclicTarget hInv2.1 (hInv2.2 ▸ hFc2) hFrom0
    choice := by
      unfold Queue.plan
      have hNm : String.fromUTF8! ⟨sigCyclicPrep2.command.name.toArray⟩ = "display-message" := by decide +kernel
      rw [hNm]; rfl
    noDone := rfl
    exec := rfl
    same := Queue.DelegateSame.refl _
    events := rfl
    completed := Or.inl rfl
    noSplitWait := by decide +kernel
    noWaiters := rfl
    ctxFresh := by decide +kernel
    noLifecycle := fun h => by cases h
    hooks := fun _ _ _ _ hAct _ => by cases hAct
  }
  have hOut2 : Queue.ClientOutputStep 2 sigCyclicForF2 sigCyclicPrep2 sigClient2 := {
    recipient := rfl
    parentClient := rfl
    client := rfl
    visible := Or.inr rfl
  }
  have hOrd0 : Queue.OrdinaryStep sigCyclicParams sigCyclicForF0 (some 0) sigF0 sigFollow0Cmd sigCyclicPrep0 sigCyclicStep0
      (Queue.begun sigCyclicParams sigCyclicForF0 sigF0) := {
    fresh := rfl
    body := rfl
    alive := rfl
    parent := rfl
    command := rfl
    prepared := prepare_empty_eq sigCyclicParams sigCyclicForF0.state
      (Queue.begun sigCyclicParams sigCyclicForF0 sigF0) sigF0 sigFollow0Cmd
      (some 0) (some 0) sigCyclicTarget hInv0.1 (hInv0.2 ▸ hFc0) hFrom0
    choice := by
      unfold Queue.plan
      have hNm : String.fromUTF8! ⟨sigCyclicPrep0.command.name.toArray⟩ = "display-message" := by decide +kernel
      rw [hNm]; rfl
    noDone := rfl
    exec := rfl
    same := Queue.DelegateSame.refl _
    events := rfl
    completed := Or.inl rfl
    noSplitWait := by decide +kernel
    noWaiters := rfl
    ctxFresh := by decide +kernel
    noLifecycle := fun h => by cases h
    hooks := fun _ _ _ _ hAct _ => by cases hAct
  }
  have hOut0 : Queue.ClientOutputStep 0 sigCyclicForF0 sigCyclicPrep0 ctlClient := {
    recipient := rfl
    parentClient := rfl
    client := rfl
    visible := Or.inl rfl
  }
  let outsAfter : List Queue.Output :=
    Queue.stepOutputFor sigCyclicParams 2 (sigCyclicAfterSig.queue.number + 1) sigClient2.control
      (Queue.endGuardControl sigCyclicParams sigCyclicAfterSig.state sigCyclicStep2.state
        (Queue.setItems sigCyclicAfterSig.queue (some 2) [sigF2]) (some 2))
      (Queue.contextAt (Queue.setItems sigCyclicAfterSig.queue (some 2) [sigF2]) sigCyclicPrep2.parent.context).control sigCyclicStep2 ++ []
  let outsBefore : List Queue.Output :=
    Queue.stepOutputFor sigCyclicParams 0 (sigCyclicMid.queue.number + 1) ctlClient.control
      (Queue.endGuardControl sigCyclicParams sigCyclicMid.state sigCyclicStep0.state
        (Queue.setItems sigCyclicMid.queue (some 0) [sigF0]) (some 0))
      (Queue.contextAt (Queue.setItems sigCyclicMid.queue (some 0) [sigF0]) sigCyclicPrep0.parent.context).control sigCyclicStep0 ++ []
  have hChainAfter : Queue.WaiterChain sigCyclicParams [some 2] sigCyclicAfterSig sigCyclicMid 2 outsAfter [2] :=
    Queue.WaiterChain.wake (w := sigW2) rfl hOrd2 hOut2 (Queue.WaiterChain.nil sigCyclicMid)
  have hChainBefore : Queue.WaiterChain sigCyclicParams [none, some 0] sigCyclicMid sigCyclicFinal 2 outsBefore [0] :=
    Queue.WaiterChain.skip (by decide +kernel)
      (Queue.WaiterChain.wake (w := sigW0) rfl hOrd0 hOut0 (Queue.WaiterChain.nil sigCyclicFinal))
  have hSplit : Queue.scanSplitAfter sigCyclicQState.state.clients.length (some 1) = ([none, some 0], [some 2]) := by
    decide +kernel
  have hAfterC : Queue.WaiterChain sigCyclicParams
      (Queue.scanSplitAfter sigCyclicQState.state.clients.length (some 1)).2 sigCyclicAfterSig sigCyclicMid 2 outsAfter [2] := by
    rw [hSplit]; exact hChainAfter
  have hBeforeC : Queue.WaiterChain sigCyclicParams
      (Queue.scanSplitAfter sigCyclicQState.state.clients.length (some 1)).1 sigCyclicMid sigCyclicFinal 2 outsBefore [0] := by
    rw [hSplit]; exact hChainBefore
  have hIdleO : ∀ k, k ≠ some 1 → (Queue.items sigCyclicQState.queue k).head?.all (·.phase == .waiting) = true := by
    intro k hNe
    cases k with
    | none => decide +kernel
    | some cid =>
      match cid with
      | 0 => decide +kernel
      | 1 => exact (hNe rfl).elim
      | 2 => decide +kernel
      | cid' + 3 => simp [Queue.items, sigCyclicQState, Queue.get]
  have hOutOfScan : ∀ k, k ∉ (Queue.startScan sigCyclicQState.state).keys → Queue.items sigCyclicQState.queue k = [] := by
    intro k hNot
    have hStart : (Queue.startScan sigCyclicQState.state).keys = [none, some 0, some 1, some 2] := by decide +kernel
    rw [hStart] at hNot
    cases k with
    | none => exact (hNot (by simp)).elim
    | some cid =>
      match cid with
      | 0 => exact (hNot (by simp)).elim
      | 1 => exact (hNot (by simp)).elim
      | 2 => exact (hNot (by simp)).elim
      | cid' + 3 => simp [Queue.items, sigCyclicQState, Queue.get]
  have hSigU : ∀ e ∈ sigCyclicQState.queue.queues, e.1 ≠ some 1 → ∀ it ∈ e.2, it.id ≠ sigItem.id := by
    intro e he hNe it hit
    simp only [sigCyclicQState, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
      rcases hit with rfl | rfl <;> decide +kernel
    · exact (hNe rfl).elim
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
      rcases hit with rfl | rfl <;> decide +kernel
  obtain ⟨hRun, hOut, _, _⟩ := Queue.wait_for_signal_order sigCyclicParams sigCyclicQState (some 1)
    sigItem sigSignalCmd sigCyclicSigPrep (bytes "gate") sigCyclicCh sigCyclicMid sigCyclicFinal 2 2 3 outsAfter outsBefore [2] [0]
    (Or.inr ⟨1, by decide +kernel, rfl⟩)
    rfl (by decide +kernel) hSigU hIdleO hOutOfScan rfl (by decide +kernel)
    (by decide +kernel) hSigReady rfl hWaitCmd (by decide +kernel) rfl (by decide +kernel)
    hAfterC rfl hBeforeC
  have hNoAny : (sigCyclicFinal.queue.queues.any fun entry => !entry.2.isEmpty) = false := by decide +kernel
  have hStop : Queue.stopped sigCyclicFinal = .done sigCyclicFinal := by
    unfold Queue.stopped; simp only [hNoAny, Bool.false_eq_true, ↓reduceIte]
  refine ⟨sigCyclicFinal, hRun.trans hStop, by decide +kernel, ?_⟩
  rw [hOut]
  decide +kernel

end Tmuxspec.Server.Witness
