import Tmuxspec.Format.LoopOrderThm
import Tmuxspec.Format.TotalRichThm
import Tmuxspec.Format.WidthThm
import Tmuxspec.Server.FormatsLoopThm
import Tmuxspec.Server.FormatsThm

namespace Tmuxspec.Format.Witness

open Tmuxspec.Parse (bytes)
open Tmuxspec.Find (CharacterInfo CharacterTable asciiClass asciiLower asciiUpper)
open Tmuxspec.Server (State Session Window Winlink Pane Client WellFormed
  workedGiven workedSplit paneWithProcess)
open Tmuxspec.Server.Formats (Context Scope given scopeOf expandIn expandFor
  CatalogDisjoint OptionNamesValid BuiltinObservations ModelledBuiltin)

def sceneWidth : Widths :=
  fun cp => some (if cp = 0x754c then 2 else 1)

def sceneAsciiBits (cp : Nat) : Nat :=
  (Tmuxspec.Find.characterClasses.zipIdx).foldl
    (fun acc pair => if asciiClass pair.1 cp then acc ||| (1 <<< pair.2) else acc) 0

def sceneCharacters : CharacterTable :=
  fun cp =>
    if cp < 128 then some ⟨Tmuxspec.Find.asciiLower cp, Tmuxspec.Find.asciiUpper cp, sceneAsciiBits cp⟩
    else some ⟨cp, cp, 0⟩

def clockEpoch : Int := 1735689600

def clockNow : Int := 1735689690

def clockZone : TimeZone := TimeZone.utc

def clockCustom : Bytes := bytes "%Y-%m-%d %H:%M %Z"

def overflowEpoch : Int := 253402300800

inductive SceneScope where
  | root | dev | ops | code | logs | editor | shell | zoe | ann
deriving DecidableEq, Repr

def richMaxObs : Nat := 32

def richMaxLoop : Nat := 2

def capBytes (b : Bytes) : Bytes := b.take richMaxObs

def sceneEntries (pairs : List (String × String)) : Locals :=
  pairs.map fun (k, v) => (bytes k, bytes v)

def sceneScopeTexts : SceneScope → Locals
  | .root => sceneEntries
      [("session_name", "dev"), ("session_id", "$1"), ("session_attached", "1"),
       ("window_name", "zeta"), ("window_index", "0"), ("window_width", "80"),
       ("pane_id", "%2"), ("pane_index", "1"), ("pane_title", "vim a b"),
       ("pane_width", "39"), ("pane_active", "1"), ("pane_dead", "0"),
       ("pane_current_path", "/home/dev/proj/app.c"), ("@role", "api"),
       ("banner", "#{session_name}:#{window_name}"),
       ("clock_fmt", "%H:%M #{session_name}"),
       ("wide_name", "A界éZ"), ("ascii_label", "work-pane"),
       ("hash_label", "#1-dev"), ("colour_fg", "colour196"),
       ("tag_pair", "dev-01 ops-02")]
  | .dev => sceneEntries [("session_name", "dev"), ("session_id", "$1")]
  | .ops => sceneEntries [("session_name", "ops"), ("session_id", "$0")]
  | .code => sceneEntries [("window_name", "zeta"), ("window_index", "0")]
  | .logs => sceneEntries [("window_name", "alpha"), ("window_index", "2")]
  | .editor => sceneEntries [("pane_id", "%0"), ("pane_index", "0"), ("pane_title", "editor")]
  | .shell => sceneEntries [("pane_id", "%2"), ("pane_index", "1"), ("pane_title", "shell")]
  | .zoe => sceneEntries [("client_name", "zoe")]
  | .ann => sceneEntries [("client_name", "ann")]

def sceneLookup (scope : SceneScope) (mode : LookupMode) (locals : Locals) (key : Bytes) : Value :=
  if let some v := (sceneScopeTexts scope).lookup key then .text v
  else if let some v := locals.lookup key then .text (capBytes v)
  else if scope == .root && key == bytes "stamp" then .time clockEpoch
  else if mode == .ordinary && scope == .root && key == bytes "EDITOR" then .text (bytes "nvim")
  else .missing

def sceneLoopRows (_scope : SceneScope) (kind : LoopKind) (sort : SortCriteria) : List (LoopItem SceneScope) :=
  let rows : List (LoopItem SceneScope) := match kind with
    | .sessions =>
      let ops : LoopItem SceneScope := { scope := .ops }
      let dev : LoopItem SceneScope := { scope := .dev, current := true }
      if sort.order == .name then [dev, ops] else [ops, dev]
    | .windows =>
      let code : LoopItem SceneScope :=
        { scope := .code, current := true, index := 0, userOptions := sceneEntries [("@env", "prod")] }
      let logs : LoopItem SceneScope :=
        { scope := .logs, index := 2, userOptions := sceneEntries [("@env", "stage")] }
      if sort.order == .name then [logs, code] else [code, logs]
    | .panes =>
      let editor : LoopItem SceneScope := { scope := .editor, index := 0 }
      let shell : LoopItem SceneScope := { scope := .shell, current := true, index := 1 }
      if sort.order == .index then [editor, shell] else [shell, editor]
    | .clients =>
      let zoe : LoopItem SceneScope := { scope := .zoe, current := true }
      let ann : LoopItem SceneScope := { scope := .ann }
      if sort.order == .name then [ann, zoe] else [zoe, ann]
    | .options .session =>
      [{ scope := .dev, entries := sceneEntries [("option_name", "@role"), ("option_value", "api")] }]
    | .options _ =>
      [{ scope := .root, entries := sceneEntries [("option_name", "status"), ("option_value", "on")] }]
    | .environment .session =>
      [{ scope := .dev, entries := sceneEntries [("environ_name", "ENV"), ("environ_value", "staging")] }]
    | .environment _ =>
      [{ scope := .root, entries := sceneEntries [("environ_name", "EDITOR"), ("environ_value", "nvim")] }]
  if sort.reversed then rows.reverse else rows

def richSource : Given SceneScope where
  lookup := sceneLookup
  loopRows := sceneLoopRows
  hasObject _ _ := true
  nameExists _ kind name :=
    match kind with
    | .session => name == bytes "dev" || name == bytes "ops"
    | .window => name == bytes "zeta" || name == bytes "alpha"
    | .pane => false
  clientQuery _ query name :=
    match query with
    | .capability => boolean (name == bytes "cup")
    | .feature => boolean (name == bytes "utf8")
    | .environment => if name == bytes "TERM" then bytes "xterm" else []
  now := clockNow
  originMs := 300
  wallClock := true
  loopError _ _ _ := none
  width := sceneWidth
  zone := some clockZone
  characters := sceneCharacters
  sortScratchEnabled := false

def noZoneSource : Given SceneScope :=
  { richSource with zone := none }

def rescanLookup (_scope : SceneScope) (_mode : LookupMode) (_locals : Locals) (key : Bytes) : Value :=
  if key == bytes "banner" then .text (bytes "#{session_name}")
  else if key == bytes "session_name" then .text (bytes "dev")
  else .missing

def rescanSource : Given SceneScope :=
  { richSource with
    lookup := rescanLookup
    clientQuery := fun _ _ _ => [] }

def sceneNames (key : Bytes) : Prop :=
  key ∈ [bytes "session_name", bytes "session_id", bytes "session_attached",
    bytes "window_name", bytes "window_index", bytes "window_width",
    bytes "pane_id", bytes "pane_index", bytes "pane_title",
    bytes "pane_width", bytes "pane_active", bytes "pane_dead",
    bytes "pane_current_path", bytes "@role", bytes "stamp",
    bytes "wide_name", bytes "ascii_label", bytes "hash_label",
    bytes "colour_fg", bytes "tag_pair", bytes "loop_index", bytes "loop_last_flag",
    bytes "banner", bytes "missing_flag"]

def flatInput : Bytes :=
  bytes "[#{session_name}] #{l:a#,b} #{window_name}"

def conditionalInput : Bytes :=
  bytes "#{?session_attached,#{?pane_active,#{pane_id},#{l:bg}},#{l:detached}}"

def richCaps : Caps :=
  { time := true
    timeDiff := true
    widths := true
    characters := true
    paneSearch := false
    loops := true
    rescan := false
    regex := true
    timeFormats := some [] }

def richInput : Bytes :=
  bytes "#{S:#{session_name}=}|#{?pane_active,#{s/([a-z]+)-([0-9]+)/\\2@\\1/:tag_pair},#{l:off}}|#{m/r:^dev$,#{session_name}}|#{e|+|:#{window_width},#{pane_width}}|#{=|4|..|:ascii_label}|#{p6:session_name}|#{t/r:stamp}|#{w:wide_name}"

def richRescanInput : Bytes :=
  bytes "#{E:banner}"

def regexLeftmostPat : Bytes := bytes "a|ab"

def regexLeftmostText : Bytes := bytes "xab"

def regexSubPat : Bytes := bytes "([a-z]+)-([0-9]+)"

def regexSubRep : Bytes := bytes "\\2:\\1"

def regexSubText : Bytes := bytes "dev-01 ops-02"

def regexNullPat : Bytes := bytes "a*"

def regexNullText : Bytes := bytes "b"

def wideLabel : Bytes := bytes "A界éZ"

def asciiLabel : Bytes := bytes "work-pane"

def hashLabel : Bytes := bytes "#1-dev"

def floatNormal : Binary64 := .finite false 1023 7318349394477056

def floatSubnormalMin : Binary64 := .finite false 0 1

def floatUnnormOne : Binary64 := .finite false 1074 1

def floatFiveHalf : Binary64 := .finite false 1024 6192449487634432

def floatTwo : Binary64 := .finite false 1023 4503599627370496

def topTieNum : Nat := (2 ^ 54 - 1) * 2 ^ 970

def bottomTieDen : Nat := 2 ^ 1075

def tieNum : Nat := 2 ^ 53 + 3

def strtodSample : Bytes := bytes "  -3.25px"

def serverEnvironment : Tmuxspec.Server.Env.Store :=
  let global : Tmuxspec.Server.Env.Environment :=
    Tmuxspec.Server.Env.environ_set
      (Tmuxspec.Server.Env.environ_set ∅ (Tmuxspec.Server.Env.cstr "EDITOR") (Tmuxspec.Server.Env.cstr "nvim"))
      (Tmuxspec.Server.Env.cstr "TERM") (Tmuxspec.Server.Env.cstr "tmux-256color")
  let devEnv : Tmuxspec.Server.Env.Environment :=
    Tmuxspec.Server.Env.environ_set
      (Tmuxspec.Server.Env.environ_clear ∅ (Tmuxspec.Server.Env.cstr "TERM"))
      (Tmuxspec.Server.Env.cstr "ENV") (Tmuxspec.Server.Env.cstr "staging")
  { global, sessions := (∅ : Std.TreeMap Nat Tmuxspec.Server.Env.Environment).insert 1 devEnv }

def serverCatalog : Options.Catalog :=
  ⟨#[
    { (default : Options.Row) with name := bytes "allow-rename", type := .flag },
    { (default : Options.Row) with name := bytes "pane-base-index", type := .number },
    { (default : Options.Row) with
      name := bytes "pane-scrollbars", type := .choice
      choices := ["off", "modal", "on"].map bytes },
    { (default : Options.Row) with
      name := bytes "window-size", type := .choice
      choices := ["largest", "smallest", "manual", "latest"].map bytes }],
    [(bytes "old-rename", bytes "allow-rename")]⟩

def serverContext : Context :=
  { convert := workedGiven.convert
    catalog := serverCatalog
    environment := serverEnvironment }

def codeLayoutAndFocus : Layout × Focus :=
  let root : Layout := { Layout.init 80 24 with root := .pane 0 80 24 }
  let (l1, f1) := workedSplit root (Focus.init root) 1 0 .lr false
  workedSplit l1 f1 2 1 .tb true

def opsLayoutAndFocus : Layout × Focus :=
  let root : Layout := { Layout.init 80 24 with root := .pane 4 80 24 }
  workedSplit root (Focus.init root) 5 4 .lr false

def codePane0 : Pane :=
  { paneWithProcess workedGiven 0 with
    title := bytes "editor", startPath := bytes "/home/dev/proj", activePoint := 1 }

def codePane1 : Pane :=
  { paneWithProcess workedGiven 1 with
    title := bytes "build", startPath := bytes "/home/dev/proj", activePoint := 2 }

def codePane2 : Pane :=
  { paneWithProcess workedGiven 2 with
    title := bytes "shell", startPath := bytes "/home/dev/proj", activePoint := 3 }

def codeWindow : Window :=
  { id := 0, name := bytes "zeta"
    layout := codeLayoutAndFocus.1, focus := codeLayoutAndFocus.2
    panes := [codePane0, codePane2, codePane1] }

def logsPane3 : Pane :=
  { paneWithProcess workedGiven 3 with
    title := bytes "tail", startPath := bytes "/home/dev/proj", activePoint := 4 }

def logsWindow : Window :=
  { id := 1, name := bytes "alpha"
    layout := { Layout.init 80 24 with root := .pane 3 80 24 }
    focus := ⟨3, []⟩
    panes := [logsPane3] }

def opsPane4 : Pane :=
  { paneWithProcess workedGiven 4 with
    title := bytes "top", startPath := bytes "/srv/ops", activePoint := 5 }

def opsPane5 : Pane :=
  { paneWithProcess workedGiven 5 with
    title := [], startPath := bytes "/srv/ops", activePoint := 6 }

def opsWindow : Window :=
  { id := 2, name := bytes "monitor"
    layout := opsLayoutAndFocus.1, focus := opsLayoutAndFocus.2
    panes := [opsPane4, opsPane5] }

def alphaDupPane6 : Pane :=
  { paneWithProcess workedGiven 6 with
    title := bytes "watch", startPath := bytes "/home/dev/proj", activePoint := 7 }

def alphaDupWindow : Window :=
  { id := 3, name := bytes "alpha"
    layout := { Layout.init 80 24 with root := .pane 6 80 24 }
    focus := ⟨6, []⟩
    panes := [alphaDupPane6] }

def devSession : Session :=
  { id := 1, name := bytes "dev"
    links := [⟨0, 0⟩, ⟨2, 1⟩, ⟨4, 3⟩], current := 0, lastWindows := [2]
    attached := 1, created := 10, activity := 30, cwd := bytes "/home/dev/proj" }

def opsSession : Session :=
  { id := 0, name := bytes "ops"
    links := [⟨1, 2⟩], current := 1, lastWindows := []
    attached := 2, created := 20, activity := 15, cwd := bytes "/srv/ops" }

def midClient : Client :=
  { name := bytes "mid", session := some 0, activity := 70, control := true }

def zoeClient : Client :=
  { name := bytes "zoe", session := some 1, activity := 90, control := true }

def annClient : Client :=
  { name := bytes "ann", session := some 0, activity := 40, control := true }

def idleClient : Client :=
  { name := bytes "detached", session := none, activity := 10, control := true }

def serverOptions : Options.World :=
  let base : Options.World :=
    { server := ⟨[]⟩, globalSession := ⟨[]⟩, globalWindow := ⟨[]⟩, sessions := [], windows := [], panes := [] }
  let w := Options.addSession (Options.addSession base 1) 0
  let w := Options.addWindow (Options.addWindow (Options.addWindow (Options.addWindow w 0) 1) 2) 3
  let w := Options.addPane (Options.addPane (Options.addPane w 0 0) 2 0) 1 0
  let w := Options.addPane w 3 1
  let w := Options.addPane (Options.addPane w 4 2) 5 2
  let w := Options.addPane w 6 3
  let w := Options.options_replace w (.session 1) ⟨bytes "@role", .scalar (.string (bytes "api"))⟩
  let w := Options.options_replace w (.window 0) ⟨bytes "@env", .scalar (.string (bytes "prod"))⟩
  let w := Options.options_replace w (.window 0) ⟨bytes "pane-base-index", .scalar (.number 1)⟩
  w

def serverState : State :=
  { sessions := [devSession, opsSession]
    windows := [codeWindow, logsWindow, opsWindow, alphaDupWindow]
    clients := [midClient, zoeClient, annClient, idleClient]
    marked := some ⟨1, 0, 2⟩
    nextSession := 2
    nextWindow := 4
    nextPane := 7
    nextActivePoint := 8
    clock := 100
    options := serverOptions }

def serverInv : Tmuxspec.Server.Invocation := { client := some 1 }

def serverTarget : Find.FindState :=
  { session := some 1, link := some ⟨1, 0⟩, window := some 0, pane := some 2 }

def serverScope : Scope :=
  scopeOf serverState serverInv serverTarget

def opsScope : Scope :=
  scopeOf serverState { client := some 0 }
    { session := some 0, link := some ⟨0, 1⟩, window := some 2, pane := some 4 }

end Tmuxspec.Format.Witness
