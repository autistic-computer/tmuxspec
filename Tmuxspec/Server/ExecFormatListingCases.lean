import Tmuxspec.Format.ExpandThm
import Tmuxspec.Server.ExecFormatListingCases.Fixtures
import Tmuxspec.Server.ExecFormatListingCases.Sessions
import Tmuxspec.Server.ExecFormatListingCases.SessionScratch
import Tmuxspec.Server.ExecFormatListingCases.Windows
import Tmuxspec.Server.ExecFormatListingCases.WindowFormats
import Tmuxspec.Server.ExecFormatListingCases.PaneTies
import Tmuxspec.Server.ExecFormatListingCases.PaneFormatTies
import Tmuxspec.Server.ExecFormatListingCases.PaneFormatTitles
import Tmuxspec.Server.ExecFormatListingCases.Panes
import Tmuxspec.Server.ExecFormatListingCases.ClientSelection
import Tmuxspec.Server.ExecFormatListingCases.Clients

namespace Tmuxspec.Server.Exec.FormatListingCases

open Parse (bytes)

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

private def independentSpec : ListFormat where
  scratch := some .sessions
  rows := [{ session := some 0 }, { session := some 1 }]
  filter := some (bytes "#{line}")
  template := bytes "row #{line}"
  line := id

private theorem lineExpansionAgrees (engine : Format.Given σ) (scope : σ)
    (ancestors : List Format.LoopKind) (scratch : Format.Scratch σ) (input : Bytes)
    (known : input = bytes "#{line}" ∨ input = bytes "row #{line}") :
    (Format.expandScratchAt engine Format.depthLimit scope [] {} ancestors input).run scratch =
      Format.liftResult (Format.expand engine scope {} input) scratch := by
  let key := bytes "line"
  have plain : Format.plainName key = true := by decide +kernel
  have classify : Format.scanStep {} none 35 [123, 108, 105, 110, 101, 125] =
      .ok (.key key 6 none) := by decide +kernel
  have scratchStep (parents : List Format.LoopKind) := Format.replaceScratch_lookup engine
    (Format.expandScratchAt engine 99) scope [] {} parents key plain
  have ordinaryStep := Format.replace_lookup engine (Format.expandAt engine 99)
    scope [] {} [] key plain
  let value := Format.renderedValue (engine.lookup scope .ordinary [] key)
  have lit (b : UInt8) (rest : Bytes) (h : (b == 35) = false) :
      Format.scanStep {} none b rest = .ok (.next [b] 0 none) := by simp [Format.scanStep, h]
  have scanAgree (state : Format.Scratch σ) (parents : List Format.LoopKind) (pre : Bytes)
      (simple : ∀ c ∈ pre, (c == 35) = false) :
      (Format.scanScratch (Format.replaceScratch engine (Format.expandScratchAt engine 99) scope [] {} parents) {}
        (pre ++ [35, 123, 108, 105, 110, 101, 125])).run state =
      Format.liftResult (Format.scan (Format.replace engine (Format.expandAt engine 99) scope [] {} []) {}
        (pre ++ [35, 123, 108, 105, 110, 101, 125])) state := by
    induction pre with
    | nil =>
      rw [List.nil_append, Format.scanScratch.eq_def, Format.scan.eq_def]
      simp only [classify, Format.liftResult, StateT.run, bind, Except.bind, Except.map, StateT.bind]
      rw [scratchStep]
      simp only [ordinaryStep, ← show value = Format.renderedValue _ from rfl]
      cases value <;> simp [Except.map, Format.scanScratch.eq_def, Format.scan.eq_def, Format.liftResult,
        bind, pure, Except.pure, Except.bind, StateT.bind, StateT.pure]
    | cons c pre ih =>
      rw [List.cons_append, Format.scanScratch.eq_def, Format.scan.eq_def]
      simp only [StateT.run] at ih
      simp only [lit c _ (simple c (by simp)), List.drop_zero, StateT.run, Format.liftResult, bind, pure,
        StateT.bind, StateT.pure, Except.pure, Except.bind, Except.map]
      rw [ih (fun b hb => simple b (List.mem_cons_of_mem _ hb))]
      cases Format.scan (Format.replace engine (Format.expandAt engine 99) scope [] {} []) {}
        (pre ++ [35, 123, 108, 105, 110, 101, 125]) <;> rfl
  obtain ⟨pre, hashFree, inputEq⟩ : ∃ pre, (∀ b ∈ pre, (b == 35) = false) ∧
      Format.cString input = pre ++ [35, 123, 108, 105, 110, 101, 125] := by
    rcases known with rfl | rfl
    · exact ⟨[], by simp, by decide +kernel⟩
    · exact ⟨bytes "row ", by decide +kernel, by decide +kernel⟩
  have expandState (state : Format.Scratch σ) (parents : List Format.LoopKind) :
      (Format.expandScratchAt engine Format.depthLimit scope [] {} parents input).run state =
        Format.liftResult (Format.expandWithoutScratch engine scope {} input) state := by
    rw [Format.expandWithoutScratch, Format.depthLimit, Format.expandScratchAt, Format.expandAt]
    simp only [Format.timePass, Bool.not_false, Bool.true_or, ite_true, pure, Except.pure,
      Format.liftResult, StateT.run, bind, Except.map, Except.bind, StateT.bind, inputEq]
    exact scanAgree state parents pre hashFree
  rw [expandState scratch ancestors, Format.expand, Format.expandWithScratch]
  cases h : Format.expandWithoutScratch engine scope {} input with
  | ok out => rfl
  | error reason =>
    cases reason <;> try rfl
    simp only [Format.resumeScratch]
    split
    · have replay := expandState [] []
      rw [h] at replay
      simp only [StateT.run] at replay
      simp [Format.liftResult, StateT.run', replay, Functor.map, Except.map]
    · rfl

theorem listSessions_independent_case :
    let st := canFailBaseExe.queue.state
    let ctx := formatContext params {}
    ListFormatScratchFree params ctx st {} independentSpec false ∧
      renderListFormat params ctx st {} independentSpec false = .ok [bytes "row 1"] := by
  dsimp only
  have scratchFree : ListFormatScratchFree params (formatContext params {}) canFailBaseExe.queue.state
      {} independentSpec false := by
    intro i _
    split
    · trivial
    · intro text h
      apply lineExpansionAgrees
      rcases h with rfl | filter
      · exact .inr rfl
      · exact .inl (Option.some.inj filter).symm
  refine ⟨scratchFree, ?_⟩
  rw [renderListFormat_independent _ _ _ _ _ _ scratchFree]
  decide +kernel

private def renderOverflow : Outcome → Bool
  | .outside reason => reason == bytes "unspecified time render"
  | .rejected _ | .step _ => false

private def timeOverflowParams : Params :=
  { params with globalEnvironment := Env.environ_set ∅ (Env.cstr "TZ") (Env.cstr "UTC") }

theorem list_sessions_default_filter_case :
    let full := noteState canFailBaseExe.queue
    let fixed := { full with state := { full.state with
      sessions := full.state.sessions.map fun s => { s with created := 1700000000 } } }
    let lines := fun
      | Outcome.step result => some result.lines
      | _ => none
    lines (dispatch params fixed {} (["list-sessions", "-f", "0"].map bytes)) = some [] ∧
    lines (dispatch timeOverflowParams fixed {}
      (["list-sessions", "-f", "#{==:#{session_name},s1}"].map bytes)) =
      some [bytes "s1: 1 windows (created Tue Nov 14 22:13:20 2023)"] := by
  refine ⟨by decide +kernel, by decide +kernel⟩

private def timeOverflowState : Full :=
  let full := noteState canFailClientsExe.queue
  let options := Options.options_replace full.state.options .globalSession
    ⟨bytes "@ts", .scalar (.string (bytes "1700000000"))⟩
  { full with state := { full.state with options } }

theorem custom_time_overflow_server_case :
    let template := "#{t/f/" ++ String.ofList (List.replicate 512 'x') ++ "/:@ts}"
    renderOverflow (dispatch timeOverflowParams timeOverflowState {} (["display-message", "-p", template].map bytes)) = true ∧
    renderOverflow (dispatch timeOverflowParams timeOverflowState {} (["list-sessions", "-F", template].map bytes)) = true ∧
    renderOverflow (dispatch timeOverflowParams timeOverflowState {} (["list-panes", "-f", template].map bytes)) = true ∧
    renderOverflow (dispatch timeOverflowParams timeOverflowState { client := some 0 }
      (["list-clients", "-F", template].map bytes)) = true := by
  have input : bytes ("#{t/f/" ++ String.ofList (List.replicate 512 'x') ++ "/:@ts}") =
      bytes "#{t/f/" ++ List.replicate 512 120 ++ bytes "/:@ts}" := by decide +kernel
  simp only [List.map_cons, List.map_nil, input]
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

end Tmuxspec.Server.Exec.FormatListingCases
