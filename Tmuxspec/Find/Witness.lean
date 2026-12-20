import Tmuxspec.Find.FnmatchThm
import Tmuxspec.Find.LayoutBridge
import Tmuxspec.Find.NamesThm
import Tmuxspec.Find.TargetThm
import Tmuxspec.Find.ValidThm

namespace Tmuxspec.Find.Witness

open Resolution

set_option maxRecDepth 4096

def shellPane : Pane :=
  let rect : Rect := ⟨0, 0, 59, 24⟩
  ⟨1, ascii "/dev/pts/11", true, 2, rect, rect, true, false, false⟩

def logPane : Pane :=
  let rect : Rect := ⟨60, 0, 20, 24⟩
  ⟨2, ascii "/dev/pts/12", true, 1, rect, rect, true, false, false⟩

def sharedWindow : Window :=
  ⟨4, ascii "editor", 80, 24, [shellPane, logPane], some 1, [2], [1, 2], none, 0, .off⟩

def devLink : Winlink := ⟨0, 4⟩
def duplicateLink : Winlink := ⟨3, 4⟩
def reviewLink : Winlink := ⟨5, 4⟩

def dev : Session :=
  ⟨1, ascii "dev", ⟨10, 0⟩, 1, [devLink, duplicateLink], some 0, [3]⟩

def review : Session :=
  ⟨2, ascii "dev-review", ⟨20, 0⟩, 0, [reviewLink], some 5, []⟩

def attachedClient : Client :=
  ⟨ascii "terminal", ascii "/dev/pts/10", some 1, ⟨10, 0⟩, none⟩

def server : Server := ⟨[dev, review], [sharedWindow], [attachedClient], {}⟩

def current : FindState := ⟨some 1, some ⟨1, 0⟩, some 4, some 1, -1⟩

def context : Context := { client := some 0, current }

def given : Given := ⟨fnmatch, position, neighbor⟩

def query (target : String) (kind : FindType) (flags : Flags := {}) : Outcome :=
  resolve given server context (some (ascii target)) kind flags

theorem resolve_not_fatal_hypotheses_hold : WellFormed server := by
  constructor
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact .cons (fun _ h => by
      have eq := List.mem_singleton.mp h
      subst eq
      rw [show dev.name = [100, 101, 118] by decide +kernel,
        show review.name = [100, 101, 118, 45, 114, 101, 118, 105, 101, 119] by decide +kernel]
      exact .cons (.cons (.cons .nil))) (by simp)
  · simp [server, dev, review, devLink, duplicateLink]
  · simp [server, dev, review, devLink, duplicateLink, reviewLink, sharedWindow]
  · simp [server, dev, review, devLink, duplicateLink, reviewLink]
  · simp [server, dev, review, devLink, duplicateLink]
  · simp [server, sharedWindow, shellPane]
  · simp [server, sharedWindow, shellPane, logPane]
  · simp [server, sharedWindow]
  · exact fun _ h => by
      have eq := List.mem_singleton.mp h
      subst eq
      exact List.Perm.refl _
  · simp [server, attachedClient, dev]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · unfold rectInRange
    decide +kernel
  · simp [server, attachedClient, dev, review, sharedWindow, ownedPanes, shellPane, logPane]
    all_goals decide +kernel

theorem pane_target_not_fatal : query "%2" .pane ≠ .fatal :=
  resolve_not_fatal resolve_not_fatal_hypotheses_hold

example : query "%2" .pane ≠ .fatal := by decide +kernel

theorem selected_current : selectCurrent server context {} = some current := by decide +kernel

theorem decimal_digit_holds (digit : UInt8) (lower : 48 ≤ digit) (upper : digit ≤ 57) :
    DecimalDigits [digit] (digit.toNat - 48) :=
  ⟨by simp, by simp [lower, upper], by simp⟩

theorem resolve_session_id_hypotheses_hold :
    WellFormed server ∧ selectCurrent server context {} = some current ∧ DecimalDigits [50] 2 :=
  ⟨resolve_not_fatal_hypotheses_hold, selected_current, decimal_digit_holds 50 (by decide +kernel) (by decide +kernel)⟩

theorem resolve_window_id_hypotheses_hold :
    WellFormed server ∧ selectCurrent server context {} = some current ∧ DecimalDigits [52] 4 :=
  ⟨resolve_not_fatal_hypotheses_hold, selected_current, decimal_digit_holds 52 (by decide +kernel) (by decide +kernel)⟩

theorem resolve_pane_id_hypotheses_hold :
    WellFormed server ∧ selectCurrent server context {} = some current ∧ DecimalDigits [50] 2 :=
  resolve_session_id_hypotheses_hold

def reviewActive : FindState := ⟨some 2, some ⟨2, 5⟩, some 4, some 1, -1⟩

def reviewWindow : FindState := { reviewActive with index := 5 }

def reviewLog : FindState := { reviewWindow with pane := some 2 }

theorem session_id_selects_review : query "$2" .session = .found reviewActive := by
  obtain ⟨wf, cur, digit⟩ := resolve_session_id_hypotheses_hold
  unfold query
  rw [show ascii "$2" = [36, 50] by decide +kernel]
  exact (resolve_session_id (g := given) (type := .session) wf cur digit).trans (by decide +kernel)

example : query "$2" .session = .found reviewActive := by decide +kernel

theorem window_id_selects_review_link : query "@4" .window = .found reviewWindow := by
  obtain ⟨wf, cur, digit⟩ := resolve_window_id_hypotheses_hold
  unfold query
  rw [show ascii "@4" = [64, 52] by decide +kernel]
  exact (resolve_window_id (g := given) (type := .window) wf cur digit).trans (by decide +kernel)

example : query "@4" .window = .found reviewWindow := by decide +kernel

theorem pane_id_selects_log : query "%2" .pane = .found reviewLog := by
  obtain ⟨wf, cur, digit⟩ := resolve_pane_id_hypotheses_hold
  unfold query
  rw [show ascii "%2" = [37, 50] by decide +kernel]
  exact (resolve_pane_id (g := given) (type := .pane) wf cur digit).trans (by decide +kernel)

example : query "%2" .pane = .found reviewLog := by decide +kernel

theorem resolve_found_consistent_hypotheses_hold :
    WellFormed server ∧ GivenSound given server ∧ query "%2" .pane = .found reviewLog :=
  ⟨resolve_not_fatal_hypotheses_hold, geometry_given_sound fnmatch server, by decide +kernel⟩

theorem log_target_consistent : ConsistentState server reviewLog := by
  obtain ⟨wf, sound, resolved⟩ := resolve_found_consistent_hypotheses_hold
  exact resolve_found_consistent wf sound resolved

theorem resolve_found_valid_hypotheses_hold :
    WellFormed server ∧ GivenSound given server ∧ query "%2" .pane = .found reviewLog ∧
    ({} : Flags).windowIndex = false ∧ isClientTarget (some (ascii "%2")) = false :=
  ⟨resolve_found_consistent_hypotheses_hold.1, resolve_found_consistent_hypotheses_hold.2.1,
    resolve_found_consistent_hypotheses_hold.2.2, rfl, by decide +kernel⟩

theorem log_target_valid : validState server reviewLog = true := by
  obtain ⟨wf, sound, resolved, noIndex, ordinary⟩ := resolve_found_valid_hypotheses_hold
  exact resolve_found_valid wf sound resolved noIndex ordinary

example : validState server reviewLog = true := by decide +kernel

theorem session_exact_wins_hypotheses_hold :
    WellFormed server ∧ selectCurrent server context {} = some current ∧
    PlainName dev.name ∧ dev ∈ server.sessions := by
  refine ⟨resolve_not_fatal_hypotheses_hold, selected_current, ?_, by decide +kernel⟩
  constructor <;> first | unfold WholeTarget; decide +kernel | decide +kernel

theorem exact_session_selects_dev : query "dev" .session = .found current := by
  obtain ⟨wf, cur, plain, member⟩ := session_exact_wins_hypotheses_hold
  exact session_exact_wins (g := given) wf cur plain member

example : query "dev" .session = .found current := by decide +kernel

def sessionPrefix : Bytes := ascii "dev-r"

theorem session_prefix_hypotheses_hold :
    WellFormed server ∧ selectCurrent server context {} = some current ∧
    PlainName sessionPrefix ∧ sessionByName server sessionPrefix = none ∧
    findClient server {} (some sessionPrefix) = none ∧
    sessionPrefixes server sessionPrefix = [review] := by
  refine ⟨resolve_not_fatal_hypotheses_hold, selected_current, ?_, by decide +kernel, by decide +kernel, by decide +kernel⟩
  constructor <;> first | unfold WholeTarget; decide +kernel | decide +kernel

theorem prefix_selects_review : query "dev-r" .session = .found reviewActive := by
  obtain ⟨wf, cur, plain, noName, noClient, hits⟩ := session_prefix_hypotheses_hold
  exact session_prefix (g := given) wf cur plain noName noClient hits

example : query "dev-r" .session = .found reviewActive := by decide +kernel

def sessionGlob : Bytes := ascii "dev-*"

theorem session_pattern_hypotheses_hold :
    WellFormed server ∧ selectCurrent server context {} = some current ∧
    PlainName sessionGlob ∧ sessionByName server sessionGlob = none ∧
    findClient server {} (some sessionGlob) = none ∧ sessionPrefixes server sessionGlob = [] := by
  refine ⟨resolve_not_fatal_hypotheses_hold, selected_current, ?_, by decide +kernel, by decide +kernel, by decide +kernel⟩
  constructor <;> first | unfold WholeTarget; decide +kernel | decide +kernel

theorem glob_selects_review : query "dev-*" .session = .found reviewActive := by
  obtain ⟨wf, cur, plain, noName, noClient, noPrefix⟩ := session_pattern_hypotheses_hold
  exact (session_pattern (g := given) wf cur plain noName noClient noPrefix).trans
    (by decide +kernel)

example : query "dev-*" .session = .found reviewActive := by decide +kernel

theorem window_ambiguous_hypotheses_hold :
    WellFormed server ∧ selectCurrent server context {} = some current ∧
    SessionNamePart dev.name ∧ dev ∈ server.sessions ∧ PlainWindowName sharedWindow.name ∧
    applyAliases windowAliases sharedWindow.name = sharedWindow.name ∧
    windowNameLinks server dev sharedWindow.name = [devLink, duplicateLink] := by
  refine ⟨resolve_not_fatal_hypotheses_hold, selected_current, ?_, by decide +kernel, ?_, by decide +kernel, by decide +kernel⟩
  · constructor <;> decide +kernel
  · constructor
    · constructor <;> first | unfold WholeTarget; decide +kernel | decide +kernel
    all_goals decide +kernel

def ambiguousWindow : FindState := { current with pane := none }

theorem duplicate_links_make_name_ambiguous :
    query "dev:editor" .window = .failed (ascii "can't find window: editor") true ambiguousWindow := by
  obtain ⟨wf, cur, sessionPart, member, plain, unaliased, links⟩ := window_ambiguous_hypotheses_hold
  unfold query
  rw [show ascii "dev:editor" = dev.name ++ 58 :: sharedWindow.name by decide +kernel]
  exact (window_ambiguous (g := given) (type := .window) wf cur sessionPart member plain unaliased
    links).trans (by decide +kernel)

example :
    query "dev:editor" .window = .failed (ascii "can't find window: editor") true ambiguousWindow := by
  decide +kernel

theorem resolve_failed_message_hypotheses_hold :
    query "%9" .pane = .failed (ascii "can't find pane: %9") true {} := by decide +kernel

theorem missing_pane_diagnostic : FailureMessage (ascii "can't find pane: %9") :=
  resolve_failed_message resolve_failed_message_hypotheses_hold

example : FailureMessage (ascii "can't find pane: %9") :=
  by
  rw [show ascii "can't find pane: %9" = ascii "can't find pane: " ++ ascii "%9" by decide +kernel]
  exact Or.inl (.pane (ascii "%9"))

theorem fnmatch_literal_hypotheses_hold : FnmatchLiteral dev.name := by
  unfold FnmatchLiteral
  decide +kernel

theorem literal_matches_exact_session :
    fnmatch dev.name dev.name = true ↔ dev.name = dev.name :=
  fnmatch_literal (fun _ _ => false) _ _ fnmatch_literal_hypotheses_hold

example : fnmatch dev.name dev.name = true ↔ dev.name = dev.name := by decide +kernel

theorem fnmatch_prefix_star_hypotheses_hold : FnmatchLiteral dev.name ∧ FnmatchAscii dev.name := by
  exact ⟨fnmatch_literal_hypotheses_hold, by unfold FnmatchAscii; decide +kernel⟩

theorem star_matches_session_prefix :
    fnmatch (ascii "dev*") review.name = true ↔ dev.name <+: review.name :=
  by
    rw [show ascii "dev*" = dev.name ++ [0x2a] by decide +kernel]
    exact fnmatch_prefix_star (fun _ _ => false) _ _ fnmatch_prefix_star_hypotheses_hold.1
      fnmatch_prefix_star_hypotheses_hold.2

example : fnmatch (ascii "dev*") review.name = true ↔ dev.name <+: review.name := by decide +kernel

end Tmuxspec.Find.Witness
