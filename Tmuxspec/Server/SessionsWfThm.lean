import Tmuxspec.Server.SessionsWfRead
import Tmuxspec.Server.SessionsWfNewWindow
import Tmuxspec.Server.SessionsWfRelocation
import Tmuxspec.Server.SessionsWfSwap
import Tmuxspec.Server.SessionsWfRare
import Tmuxspec.Server.SessionsWfPlainKill
import Tmuxspec.Server.SessionsWfPlainRelocation

namespace Tmuxspec.Server.Sessions

open Parse (bytes)

abbrev Executor := Given → State → Invocation → Parse.Cmd → Step

def raw (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd) : Step :=
  ((command (entryName cmd)).map fun execute => execute g st inv cmd).getD
    (outside st "unrecognized session or window command")

def explicitRenumberCollision (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd) : Bool :=
  let path : CommandM Bool := do
    if !has cmd 'r' then return false
    let _ ← resolve g st inv (flag cmd 's') .window
    let target ← resolve g st inv (flag cmd 't') .session { quiet := true }
    let s ← resolvedSession st target
    return renumberCollision g st s
  path.toOption.getD false

def exceptionInput (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd) : Bool :=
  (entryName cmd == bytes "new-window" && currentReplacementForkInput g st inv cmd) ||
  (entryName cmd == bytes "move-window" &&
    (explicitRenumberCollision g st inv cmd || implicitRelocationCollisionInput g st inv cmd true)) ||
  (entryName cmd == bytes "link-window" && implicitRelocationCollisionInput g st inv cmd false) ||
  (entryName cmd == bytes "kill-window" && killCommandCollisionInput g st inv cmd)

theorem exceptionInput_eq_previous (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd) :
    exceptionInput g st inv cmd =
      ((entryName cmd == bytes "new-window" && currentReplacementFork g st inv cmd) ||
      (entryName cmd == bytes "move-window" &&
        (explicitRenumberCollision g st inv cmd || implicitRelocationCollision g st inv cmd true)) ||
      (entryName cmd == bytes "link-window" && implicitRelocationCollision g st inv cmd false) ||
      (entryName cmd == bytes "kill-window" && killCommandCollision g st inv cmd)) := by
  simp only [exceptionInput, currentReplacementFork_eq_input, implicitRelocationCollision_eq_input,
    killCommandCollision_eq_input]

def Exceptional (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd) : Prop :=
  exceptionInput g st inv cmd = true

def explicitRenumberCandidates (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd) :
    CommandM (List Session) := do
  if !has cmd 'r' then return []
  let _ ← resolve g st inv (flag cmd 's') .window
  let target ← resolve g st inv (flag cmd 't') .session { quiet := true }
  let s ← resolvedSession st target
  return [s]

def implicitRenumberCandidates (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (move : Bool) : CommandM (List Session) := do
  if has cmd 's' || (move && has cmd 'r') then return []
  let source ← resolve g st inv (flag cmd 's') .window
  let src ← resolvedSession st source
  let link ← resolvedLink st src source
  let target ← resolve g st inv (flag cmd 't') .window { windowIndex := true }
  let dst ← resolvedSession st target
  let (state, _) ← relocationBody g st cmd move src dst link target
  return (sessionById state src.id).toList

theorem explicitRenumberCollision_repeated (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (hit : explicitRenumberCollision g st inv cmd = true) :
    RepeatedHistory ((explicitRenumberCandidates g st inv cmd).toOption.getD []) := by
  unfold explicitRenumberCollision at hit
  unfold explicitRenumberCandidates
  by_cases skip : (!has cmd 'r') = true
  · simp [skip, pure, Except.pure, Except.toOption] at hit
  · simp only [skip] at hit ⊢
    cases source : resolve g st inv (flag cmd 's') .window with
    | error e => simp [source, bind, Except.bind, Except.toOption] at hit
    | ok resolved =>
      simp only [source, bind, Except.bind] at hit ⊢
      cases target : resolve g st inv (flag cmd 't') .session { quiet := true } with
      | error e => simp [target, Except.toOption] at hit
      | ok resolvedTarget =>
        simp only [target] at hit ⊢
        cases found : resolvedSession st resolvedTarget with
        | error e => simp [found, Except.toOption] at hit
        | ok s =>
          simp only [found, pure, Except.pure, Except.toOption] at hit ⊢
          exact renumberCollision_repeated hit

theorem implicitRelocationCollision_repeated (g : Given) (st : State) (inv : Invocation)
    (cmd : Parse.Cmd) (move : Bool) (hit : implicitRelocationCollision g st inv cmd move = true) :
    RepeatedHistory ((implicitRenumberCandidates g st inv cmd move).toOption.getD []) := by
  unfold implicitRelocationCollision at hit
  unfold implicitRenumberCandidates
  by_cases skip : (has cmd 's' || (move && has cmd 'r')) = true
  · simp [skip, pure, Except.pure, Except.toOption] at hit
  · simp only [skip] at hit ⊢
    cases found : resolve g st inv (flag cmd 's') .window with
    | error e => simp [found, bind, Except.bind, Except.toOption] at hit
    | ok source =>
      simp only [found, bind, Except.bind] at hit ⊢
      cases found : resolvedSession st source with
      | error e => simp [found, Except.toOption] at hit
      | ok src =>
        simp only [found] at hit ⊢
        cases found : resolvedLink st src source with
        | error e => simp [found, Except.toOption] at hit
        | ok l =>
          simp only [found] at hit ⊢
          cases found : resolve g st inv (flag cmd 't') .window { windowIndex := true } with
          | error e => simp [found, Except.toOption] at hit
          | ok target =>
            simp only [found] at hit ⊢
            cases found : resolvedSession st target with
            | error e => simp [found, Except.toOption] at hit
            | ok dst =>
              simp only [found] at hit ⊢
              cases result : relocationBody g st cmd move src dst l target with
              | error e => simp [result, Except.toOption] at hit
              | ok out =>
                rcases out with ⟨state, events⟩
                simp only [result, pure, Except.pure, Except.toOption] at hit ⊢
                exact renumberIfCollision_repeated hit

theorem exceptional_rare {g : Given} {st : State} {inv : Invocation} {cmd : Parse.Cmd}
    (hit : Exceptional g st inv cmd) :
    (entryName cmd = bytes "new-window" ∧ has cmd 'k' = true ∧ g.panePid st.nextPane = 0) ∨
    (entryName cmd = bytes "move-window" ∧
      (RepeatedHistory ((explicitRenumberCandidates g st inv cmd).toOption.getD []) ∨
       RepeatedHistory ((implicitRenumberCandidates g st inv cmd true).toOption.getD []))) ∨
    (entryName cmd = bytes "link-window" ∧
      RepeatedHistory ((implicitRenumberCandidates g st inv cmd false).toOption.getD [])) ∨
    (entryName cmd = bytes "kill-window" ∧
      RepeatedHistory ((killRenumberCandidates g st inv cmd).toOption.getD [])) := by
  unfold Exceptional at hit
  rw [exceptionInput_eq_previous] at hit
  rcases Bool.or_eq_true_iff.mp hit with three | killed
  · rcases Bool.or_eq_true_iff.mp three with two | linked
    · rcases Bool.or_eq_true_iff.mp two with fork | moved
      · obtain ⟨cmdName, failed⟩ := Bool.and_eq_true_iff.mp fork
        exact Or.inl ⟨beq_iff_eq.mp cmdName, currentReplacementFork_required failed⟩
      · obtain ⟨cmdName, collision⟩ := Bool.and_eq_true_iff.mp moved
        refine Or.inr (Or.inl ⟨beq_iff_eq.mp cmdName, ?_⟩)
        exact (Bool.or_eq_true_iff.mp collision).imp (explicitRenumberCollision_repeated g st inv cmd)
          (implicitRelocationCollision_repeated g st inv cmd true)
    · obtain ⟨cmdName, collision⟩ := Bool.and_eq_true_iff.mp linked
      exact Or.inr (Or.inr (Or.inl ⟨beq_iff_eq.mp cmdName, implicitRelocationCollision_repeated g st inv cmd false collision⟩))
  · obtain ⟨cmdName, collision⟩ := Bool.and_eq_true_iff.mp killed
    exact Or.inr (Or.inr (Or.inr ⟨beq_iff_eq.mp cmdName, killCommandCollision_repeated g st inv cmd collision⟩))

theorem moveRenumber_preserved (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (wf : WellFormed st) (explicit : has cmd 'r' = true)
    (safe : explicitRenumberCollision g st inv cmd = false) :
    Preserved st cmd (moveWindow g st inv cmd) := by
  unfold moveWindow relocate
  apply recalculateSizes_preserved
  unfold relocateRaw
  apply finish_atomic wf
  refine ((resolve_outcomes ..).mono (fun _ h => h) (fun _ h => Or.inl h)).bind_eq fun source hs _ => ?_
  simp only [explicit, Bool.true_and, ite_true]
  refine ((resolve_outcomes g st inv (flag cmd 't') .session { quiet := true }).mono
    (fun _ h => h) (fun _ h => Or.inl h)).bind_eq fun target ht _ => ?_
  refine ((resolvedSession_outcomes st target).mono (fun _ h => h) (fun _ h => Or.inl h)).bind_eq
    fun dst hd member => ?_
  have safeDst : renumberCollision g st dst = false := by
    simpa [explicitRenumberCollision, explicit, hs, ht, hd, bind, Except.bind, pure,
      Except.pure, Except.toOption] using safe
  exact ⟨rfl, (renumber_open_if_safe (OpenWF.of_wellFormed wf []) member safeDst).close⟩

def commandNameOf (row : String × Executor) : Bytes := bytes row.1

theorem command_preserved {g : Given} {st : State} {inv : Invocation} {cmd : Parse.Cmd}
    {exec : Executor} (chosen : command (entryName cmd) = some exec)
    (wf : WellFormed st) (safe : ¬ Exceptional g st inv cmd) : Preserved st cmd (exec g st inv cmd) := by
  have quiet : exceptionInput g st inv cmd = false := Bool.eq_false_iff.mpr safe
  have newSafe (name : entryName cmd = bytes "new-window") :
      currentReplacementFork g st inv cmd = false := by
    cases hit : currentReplacementFork g st inv cmd
    · rfl
    · simp [exceptionInput_eq_previous, name, hit] at quiet
  have killSafe (name : entryName cmd = bytes "kill-window") :
      killCommandCollision g st inv cmd = false := by
    cases hit : killCommandCollision g st inv cmd
    · rfl
    · simp [exceptionInput_eq_previous, name, hit] at quiet
  have implicitSafe (move : Bool)
      (name : entryName cmd = bytes (if move then "move-window" else "link-window")) :
      implicitRelocationCollision g st inv cmd move = false := by
    cases move
    · have key : entryName cmd = bytes "link-window" := name
      cases hit : implicitRelocationCollision g st inv cmd false
      · rfl
      · simp [exceptionInput_eq_previous, key, hit] at quiet
    · have key : entryName cmd = bytes "move-window" := name
      cases hit : implicitRelocationCollision g st inv cmd true
      · rfl
      · simp [exceptionInput_eq_previous, key, hit] at quiet
  have explicitSafe (name : entryName cmd = bytes "move-window") :
      explicitRenumberCollision g st inv cmd = false := by
    cases hit : explicitRenumberCollision g st inv cmd
    · rfl
    · simp [exceptionInput_eq_previous, name, hit] at quiet
  unfold command at chosen
  dsimp only at chosen
  obtain ⟨row, picked, rfl⟩ := Option.map_eq_some_iff.mp chosen
  have spec := find_some_key (key := commandNameOf) picked
  have name : entryName cmd = bytes row.1 := spec.2.symm
  have mem := spec.1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact newSession_preserved g st inv cmd wf
  · exact killSession_preserved g st inv cmd wf
  · exact renameSession_preserved g st inv cmd wf
  · exact hasSession_preserved g st inv cmd wf
  · exact newWindow_preserved g st inv cmd wf (newSafe name)
  · exact killWindow_preserved g st inv cmd wf (killSafe name)
  · exact renameWindow_preserved g st inv cmd wf
  · exact selectWindow_preserved g st inv cmd wf
  · exact nextWindow_preserved g st inv cmd wf
  · exact previousWindow_preserved g st inv cmd wf
  · exact lastWindow_preserved g st inv cmd wf
  · cases flag : has cmd 'r' with
    | true => exact moveRenumber_preserved g st inv cmd wf flag (explicitSafe name)
    | false => exact relocation_implicit_preserved g st inv cmd true wf (by simp [flag]) (implicitSafe true name)
  · exact relocation_implicit_preserved g st inv cmd false wf rfl (implicitSafe false name)
  · exact unlinkWindow_preserved g st inv cmd wf
  · exact swapWindow_preserved g st inv cmd wf
  · exact listSessions_preserved g st inv cmd wf
  · exact listWindows_preserved g st inv cmd wf
  · exact ⟨wf, rfl⟩
  · exact ⟨wf, rfl⟩

theorem raw_wellFormed {g : Given} {st : State} {inv : Invocation} {cmd : Parse.Cmd}
    (wf : WellFormed st) (safe : ¬ Exceptional g st inv cmd) :
    WellFormed (raw g st inv cmd).state := by
  cases ran : command (entryName cmd) with
  | none => simpa [raw, ran, outside] using wf
  | some exec => simpa [raw, ran] using (command_preserved ran wf safe).1

theorem run_never_faults {g : Given} {st : State} {inv : Invocation} {cmd : Parse.Cmd} {step : Step}
    (wf : WellFormed st) (safe : ¬ Exceptional g st inv cmd)
    (ran : run g st inv cmd = some step) : step = raw g st inv cmd ∧ boundaryFault step = false := by
  cases chosen : command (entryName cmd) with
  | none => simp [run, chosen] at ran
  | some exec =>
    have checked := preserved_checkedStep (command_preserved chosen wf safe)
    have same : step = raw g st inv cmd := by
      simpa [run, chosen, checked, raw, eq_comm] using ran
    exact ⟨same, wellFormed_no_fault (same ▸ raw_wellFormed wf safe)⟩

theorem run_wellFormed_unconditional {g : Given} {st : State} {inv : Invocation}
    {cmd : Parse.Cmd} {step : Step} (wf : WellFormed st)
    (ran : run g st inv cmd = some step) (safe : ¬ Exceptional g st inv cmd) :
    WellFormed step.state := by
  rw [(run_never_faults wf safe ran).1]
  exact raw_wellFormed wf safe

theorem run_wellFormed_or_exceptional {g : Given} {st : State} {inv : Invocation}
    {cmd : Parse.Cmd} {step : Step} (wf : WellFormed st) (ran : run g st inv cmd = some step) :
    (WellFormed step.state ∨ (Exceptional g st inv cmd ∧ boundaryFault step = true)) ∧
      ((WellFormed (raw g st inv cmd).state ∧ step = raw g st inv cmd) ∨ Exceptional g st inv cmd) := by
  by_cases safe : Exceptional g st inv cmd
  · refine ⟨?_, Or.inr safe⟩
    cases fault : boundaryFault step with
    | false => exact Or.inl (run_wellFormed wf ran fault)
    | true => exact Or.inr ⟨safe, rfl⟩
  · have rawGood := raw_wellFormed wf safe
    have same := (run_never_faults wf safe ran).1
    exact ⟨Or.inl (same ▸ rawGood), Or.inl ⟨rawGood, same⟩⟩

def Plain (g : Given) (st : State) (cmd : Parse.Cmd) : Prop :=
  (entryName cmd = bytes "new-window" → has cmd 'k' = true → g.panePid st.nextPane ≠ 0) ∧
  (entryName cmd = bytes "move-window" → has cmd 'r' = true → DistinctSessionWindows st) ∧
  ((entryName cmd = bytes "move-window" ∧ has cmd 'r' = false) ∨ entryName cmd = bytes "link-window" →
    has cmd 's' = false → AutomaticRenumberOff g st) ∧
  (entryName cmd = bytes "kill-window" → SafeAutomaticRenumber g st)

instance (g : Given) (st : State) (cmd : Parse.Cmd) : Decidable (Plain g st cmd) := by
  unfold Plain
  infer_instance

theorem explicitRenumberCollision_plain (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (wf : WellFormed st) (plain : has cmd 'r' = true → DistinctSessionWindows st) :
    explicitRenumberCollision g st inv cmd = false := by
  unfold explicitRenumberCollision
  cases explicit : has cmd 'r'
  · simp [pure, Except.pure, Except.toOption]
  · simp only [Bool.not_true, Bool.false_eq_true, ite_false]
    cases found : resolve g st inv (flag cmd 's') .window with
    | error e => simp [bind, Except.bind, Except.toOption]
    | ok source =>
      simp only [bind, Except.bind]
      cases found : resolve g st inv (flag cmd 't') .session { quiet := true } with
      | error e => simp [Except.toOption]
      | ok target =>
        simp only
        cases found : resolvedSession st target with
        | error e => simp [Except.toOption]
        | ok s =>
          have member := resolvedSession_outcomes st target
          rw [found] at member
          simp only [pure, Except.pure, Except.toOption]
          exact renumberCollision_distinct wf.toRegistryWF member (plain explicit)

theorem not_exceptional_of {g : Given} {st : State} {inv : Invocation} {cmd : Parse.Cmd}
    (wf : WellFormed st) (plain : Plain g st cmd) : ¬ Exceptional g st inv cmd := by
  intro hit
  obtain ⟨forkOk, explicit, implicit, kill⟩ := plain
  unfold Exceptional at hit
  rw [exceptionInput_eq_previous] at hit
  rcases Bool.or_eq_true_iff.mp hit with three | killed
  · rcases Bool.or_eq_true_iff.mp three with two | linked
    · rcases Bool.or_eq_true_iff.mp two with fork | moved
      · obtain ⟨name, failed⟩ := Bool.and_eq_true_iff.mp fork
        obtain ⟨k, pid⟩ := currentReplacementFork_required failed
        exact forkOk (beq_iff_eq.mp name) k pid
      · obtain ⟨name, collision⟩ := Bool.and_eq_true_iff.mp moved
        have key := beq_iff_eq.mp name
        rcases Bool.or_eq_true_iff.mp collision with direct | auto
        · rw [explicitRenumberCollision_plain g st inv cmd wf (explicit key)] at direct
          cases direct
        · have no := implicitRelocationCollision_plain g st inv cmd true wf (fun flag =>
            let flags := Bool.or_eq_false_iff.mp flag
            implicit (Or.inl ⟨key, by simpa using flags.2⟩) flags.1)
          rw [no] at auto
          cases auto
    · obtain ⟨name, collision⟩ := Bool.and_eq_true_iff.mp linked
      have no := implicitRelocationCollision_plain g st inv cmd false wf (fun flag =>
        implicit (Or.inr (beq_iff_eq.mp name)) (Bool.or_eq_false_iff.mp flag).1)
      rw [no] at collision
      cases collision
  · obtain ⟨name, collision⟩ := Bool.and_eq_true_iff.mp killed
    rw [killCommandCollision_noCollision g st inv cmd wf (kill (beq_iff_eq.mp name))] at collision
    cases collision

theorem raw_wellFormed_of_plain {g : Given} {st : State} {inv : Invocation} {cmd : Parse.Cmd}
    (wf : WellFormed st) (plain : Plain g st cmd) : WellFormed (raw g st inv cmd).state :=
  raw_wellFormed wf (not_exceptional_of wf plain)

theorem run_never_faults_of_plain {g : Given} {st : State} {inv : Invocation} {cmd : Parse.Cmd}
    {step : Step} (wf : WellFormed st) (plain : Plain g st cmd) (ran : run g st inv cmd = some step) :
    step = raw g st inv cmd ∧ boundaryFault step = false :=
  run_never_faults wf (not_exceptional_of wf plain) ran

theorem run_wellFormed_of_plain {g : Given} {st : State} {inv : Invocation} {cmd : Parse.Cmd}
    {step : Step} (wf : WellFormed st) (ran : run g st inv cmd = some step) (plain : Plain g st cmd) :
    WellFormed step.state :=
  run_wellFormed_unconditional wf ran (not_exceptional_of wf plain)

def argvCommand (argv : List String) : Parse.Cmd :=
  ((Parse.parseArguments {} Parse.Env.empty (argv.map bytes)).result.toOption.getD []).headD default

theorem argvCommand_flat (key : String) (args : List String)
    (plain : flatWords ((key :: args).map bytes) = true) :
    argvCommand (key :: args) = ((flatArgv ((key :: args).map bytes)).toOption.getD []).headD default := by
  have split := splitFlatWords 0 [] ((key :: args).map bytes) plain
  have split : Parse.splitArguments 0 ((key :: args).map bytes) =
      [(0, ((key :: args).map bytes).map Parse.RawArg.text)] := by
    simpa [Parse.splitArguments] using split
  unfold argvCommand
  rw [parseArguments_flat _ (bytes key) (args.map bytes) split]
  rfl

local instance (st : State) : Decidable (WellFormed st) := decideState st

instance exceptional_decidable (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd) :
    Decidable (Exceptional g st inv cmd) := inferInstanceAs (Decidable (exceptionInput g st inv cmd = true))

set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

example :
    let cmd := argvCommand ["move-window", "-r", "-t", "a"]
    WellFormed fixtureD ∧ Exceptional standIn fixtureD {} cmd ∧
      ¬ WellFormed (raw standIn fixtureD {} cmd).state := by
  simp (discharger := decide +kernel) only [argvCommand_flat, fixtureD, fixtureReplay, setupA,
    List.cons_append, List.nil_append, List.foldl_cons, List.foldl_nil, argvStep_flat]
  decide +kernel

example :
    let cmd := argvCommand ["new-window", "-k", "-t", "a:2", "-n", "N"]
    WellFormed fixtureH ∧ Exceptional (forkFailure 3) fixtureH {} cmd ∧
      ¬ WellFormed (raw (forkFailure 3) fixtureH {} cmd).state := by
  simp (discharger := decide +kernel) only [argvCommand_flat, fixtureH, fixtureReplay, setupA, setupH,
    List.cons_append, List.nil_append, List.foldl_cons, List.foldl_nil, argvStep_flat]
  decide +kernel

def PlainScene (st : State) : List (List String) → Prop
  | [] => WellFormed st
  | argv :: rest =>
    let step := argvStep st argv
    WellFormed st ∧ Plain standIn st (argvCommand argv) ∧ step.status = .ok ∧ PlainScene step.state rest

theorem initial_not_exceptional_example_creation :
    PlainScene (initial standIn workedStartup)
      [["new-session", "-d", "-s", "a"], ["new-window", "-t", "a:1"],
        ["new-window", "-t", "a:3"], ["new-window", "-k", "-t", "a:6"]] := by
  simp (discharger := decide +kernel) only [PlainScene, argvCommand_flat, argvStep_flat]
  decide +kernel

theorem initial_not_exceptional_example_move_kill_swap :
    PlainScene (initial standIn workedStartup)
      [["new-session", "-d", "-s", "a"], ["new-window", "-t", "a:2"],
        ["new-window", "-t", "a:5"], ["move-window", "-t", "a:4"],
        ["swap-window", "-s", "a:0", "-t", "a:2"], ["kill-window", "-t", "a:4"]] := by
  simp (discharger := decide +kernel) only [PlainScene, argvCommand_flat, argvStep_flat]
  decide +kernel

theorem initial_not_exceptional_example_link_renumber :
    PlainScene (initial standIn workedStartup)
      [["new-session", "-d", "-s", "a"], ["new-session", "-d", "-s", "b"],
        ["link-window", "-d", "-s", "a:0", "-t", "b:4"], ["move-window", "-r", "-t", "b"]] := by
  simp (discharger := decide +kernel) only [PlainScene, argvCommand_flat, argvStep_flat]
  decide +kernel

end Tmuxspec.Server.Sessions
