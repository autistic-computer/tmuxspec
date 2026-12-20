import Tmuxspec.Server.ExecDispositionCases
import Tmuxspec.Server.FixtureCatalogThm

namespace Tmuxspec.Server.Exec.DispositionCases

open Parse (bytes)
open ExclusionFixtures

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def exclParamsWith (extra : Array Options.Row) : Params :=
  { catalog := { rows := exclRows ++ extra, renames := [] }
    keyDefaults := {}
    readBufferFile := fun _ => some (.ok (bytes "data"))
    writeBufferFile := fun _ => some (.ok ()) }

def renumberParams : Params := exclParamsWith #[Options.catalog.rows[60]!, Options.catalog.rows[61]!]

theorem exclParams_rows : exclParams = renumberParams :=
  (rfl : exclParams = exclParamsWith (Options.catalog.rows.filter fun row =>
      row.name == bytes "destroy-unattached" || row.name == bytes "detach-on-destroy")).trans
    (congrArg exclParamsWith (catalog_filter_indices Options.catalog.rows _ [60, 61] (by decide +kernel)))

def renumberRootOptions : Options.World :=
  ⟨⟨[⟨bytes "buffer-limit", .scalar (.number 50)⟩,
      ⟨bytes "extended-keys", .scalar (.number 0)⟩]⟩,
    ⟨[⟨bytes "after-rename-session", .array []⟩,
      ⟨bytes "base-index", .scalar (.number 0)⟩,
      ⟨bytes "default-shell", .scalar (.string (bytes "/bin/sh"))⟩,
      ⟨bytes "default-size", .scalar (.string (bytes "80x24"))⟩,
      ⟨bytes "destroy-unattached", .scalar (.number 0)⟩,
      ⟨bytes "detach-on-destroy", .scalar (.number 1)⟩,
      ⟨bytes "key-table", .scalar (.string (bytes "root"))⟩,
      ⟨bytes "lock-command", .scalar (.string (bytes "lock -np"))⟩,
      ⟨bytes "renumber-windows", .scalar (.number 0)⟩]⟩,
    ⟨[⟨bytes "automatic-rename", .scalar (.number 1)⟩,
      ⟨bytes "monitor-activity", .scalar (.number 0)⟩,
      ⟨bytes "pane-border-lines", .scalar (.number 0)⟩,
      ⟨bytes "pane-focus-in", .array []⟩,
      ⟨bytes "synchronize-panes", .scalar (.number 0)⟩,
      ⟨bytes "window-size", .scalar (.number 3)⟩]⟩, [], [], []⟩

private theorem renumberRootOptions_checked :
    Options.initial (conversion renumberParams { global := renumberParams.globalEnvironment })
      renumberParams.catalog renumberParams.startup = renumberRootOptions := by
  decide +kernel

private def seedWith (p : Params) (options : Options.World) : Full :=
  let environment : Env.Store := { global := p.globalEnvironment }
  ⟨Access.initializeAcl
      { Server.initial (givenWith p (fun _ => environment) environment) p.startup with
        promptHistory := p.initialPromptHistory
        options := { options with sessions := [], windows := [], panes := [] } } p.serverUid,
    environment, {}, p.keyDefaults⟩

def renumberBoot : Full := seedWith renumberParams renumberRootOptions

theorem renumberBoot_checked : initial renumberParams = renumberBoot := by
  have seeded : initial renumberParams = seedWith renumberParams
      (Options.initial (conversion renumberParams { global := renumberParams.globalEnvironment })
        renumberParams.catalog renumberParams.startup) := rfl
  rw [seeded, renumberRootOptions_checked]
  rfl

def clientOnOtherFrom (p : Params) (boot : Full) : Full :=
  let single := stepWith p boot ["new-session", "-d", "-s", "main", "-n", "first"]
  addClientWith (stepWith p single ["new-session", "-d", "-s", "other"]) "client-40001" (some 1)

def victimsFrom (p : Params) (boot : Full) : Full :=
  addClientWith (clientOnOtherFrom p boot) "keeper" (some 0)

def aliasHistoryFrom (p : Params) (boot : Full) : Full :=
  [["new-session", "-d", "-s", "alias"],
    ["link-window", "-d", "-s", "alias:0", "-t", "alias:3"],
    ["select-window", "-t", "alias:3"],
    ["new-window", "-t", "alias:5"],
    ["set-option", "-t", "alias", "renumber-windows", "on"]].foldl (stepWith p) (victimsFrom p boot)

def transferAliasesFrom (p : Params) (boot : Full) : Full :=
  [["new-window", "-d", "-t", "alias:6"],
    ["link-window", "-dk", "-s", "alias:5", "-t", "other:0"]].foldl (stepWith p) (aliasHistoryFrom p boot)

def mixedAliasesFrom (p : Params) (boot : Full) : Full :=
  stepWith p (transferAliasesFrom p boot) ["new-pane", "-d", "-t", "alias:6.0", "-x", "20", "-y", "5"]

def zoomAliasesFrom (p : Params) (boot : Full) : Full :=
  [["split-window", "-hd", "-t", "alias:6.0"],
    ["resize-pane", "-Z", "-t", "alias:6.0"]].foldl (stepWith p) (transferAliasesFrom p boot)

def withEarlierTransferVisit (p : Params) (full : Full) : Full :=
  [["new-session", "-d", "-s", "aaa"], ["link-window", "-d", "-s", "other:0", "-t", "aaa:1"]].foldl
    (stepWith p) full

theorem aliasHistory_checked : aliasHistory = aliasHistoryFrom renumberParams renumberBoot := by
  have unfolded : aliasHistory = aliasHistoryFrom exclParams (initial exclParams) := rfl
  rw [unfolded, exclParams_rows, renumberBoot_checked]

theorem mixedAliases_checked : mixedAliases = mixedAliasesFrom renumberParams renumberBoot := by
  have unfolded : mixedAliases = mixedAliasesFrom exclParams (initial exclParams) := rfl
  rw [unfolded, exclParams_rows, renumberBoot_checked]

theorem zoomAliases_checked : zoomAliases = zoomAliasesFrom renumberParams renumberBoot := by
  have unfolded : zoomAliases = zoomAliasesFrom exclParams (initial exclParams) := rfl
  rw [unfolded, exclParams_rows, renumberBoot_checked]

def outcomeFound : Find.Outcome → Bool
  | .found _ => true
  | _ => false

theorem outcomeFound_value {result : Find.Outcome} (ok : outcomeFound result = true) :
    result = .found (resolvedValue result) := by
  cases result with
  | found _ => rfl
  | failed _ _ _ | fatal => simp [outcomeFound] at ok

theorem windowSessionDispose_catalog {g engine : Given} (same : g.catalog = engine.catalog) (deferExit : Bool) :
    windowSessionDispose g deferExit = windowSessionDispose engine deferExit := by
  unfold windowSessionDispose Events.windowDispositionSwept Events.groupsSweep Clients.destroysUnattached
    Clients.sessionDisposer Clients.sessionDisposition Clients.eligibleUnattached Sessions.optionNumber
  rw [same]

theorem firstBlockedAt (g : Given) (visits : RenumberVisits) (index : Nat)
    (found : visits.findIdx? (fun (st, sid) => Groups.blockedRenumber g st sid) = some index) :
    ∃ state sid, FirstBlockedRekey g visits index state sid := by
  obtain ⟨bound, hit, clear⟩ := List.findIdx?_eq_some_iff_getElem.mp found
  exact ⟨visits[index].1, visits[index].2, bound, (Prod.eta _).symm, hit,
    fun earlier before => Bool.eq_false_iff.mpr (clear earlier before)⟩

end Tmuxspec.Server.Exec.DispositionCases
