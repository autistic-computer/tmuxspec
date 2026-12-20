import Tmuxspec.Pin
import Tmuxspec.Server.Env
import Tmuxspec.Parse.AliasEnvThm

namespace Tmuxspec.Server.Env

open Tmuxspec.Parse (Bytes bytes)

theorem compare_ne_eq {left right : CStringBytes} (different : left ≠ right) :
    compare left right ≠ .eq :=
  fun equal => different (Std.LawfulEqCmp.eq_of_compare equal)

@[simp] theorem set_find (env : Environment) (name value : CStringBytes) (hidden : Bool) :
    environ_find (environ_set env name value hidden) name = some ⟨some value, hidden⟩ := by
  simp [environ_find, environ_set]

theorem set_find_other (env : Environment) (name other value : CStringBytes) (hidden : Bool)
    (different : name ≠ other) :
    environ_find (environ_set env name value hidden) other = environ_find env other := by
  simp [environ_find, environ_set, Std.TreeMap.getElem?_insert, compare_ne_eq different]

@[simp] theorem clear_find (env : Environment) (name : CStringBytes) :
    environ_find (environ_clear env name) name =
      some ⟨none, (environ_find env name).any (·.hidden)⟩ := by
  simp [environ_find, environ_clear, clearEntry]

theorem clear_find_other (env : Environment) (name other : CStringBytes)
    (different : name ≠ other) :
    environ_find (environ_clear env name) other = environ_find env other := by
  simp [environ_find, environ_clear, Std.TreeMap.getElem?_alter, compare_ne_eq different]

theorem unset_find (env : Environment) (name other : CStringBytes) :
    environ_find (environ_unset env name) other =
      if name = other then none else environ_find env other := by
  by_cases same : name = other
  · subst other
    simp [environ_find, environ_unset]
  · simp [environ_find, environ_unset, Std.TreeMap.getElem?_erase, same, compare_ne_eq same]

@[simp] theorem getScope_writeScope (store : Store) (scope : Scope) (env : Environment) :
    getScope (writeScope store scope env) scope = env := by
  cases scope <;> simp [getScope, writeScope]

theorem copyEntry_find_other (dst : Environment) (entry : CStringBytes × EnvEntry)
    (name : CStringBytes) (different : entry.1 ≠ name) :
    environ_find (copyEntry dst entry) name = environ_find dst name := by
  cases value : entry.2.value <;>
    simp [copyEntry, value, clear_find_other, set_find_other, different]

theorem copyEntries_find_absent (rows : List (CStringBytes × EnvEntry))
    (dst : Environment) (name : CStringBytes) (absent : ∀ entry ∈ rows, entry.1 ≠ name) :
    environ_find (rows.foldl copyEntry dst) name = environ_find dst name := by
  induction rows generalizing dst with
  | nil => rfl
  | cons entry tail ih =>
    rw [List.foldl_cons, ih _ (fun row mem => absent row (List.mem_cons_of_mem _ mem))]
    exact copyEntry_find_other dst entry name (absent entry (List.mem_cons_self ..))

theorem copy_find_absent (src dst : Environment) (name : CStringBytes)
    (absent : environ_find src name = none) :
    environ_find (environ_copy src dst) name = environ_find dst name := by
  apply copyEntries_find_absent
  rintro ⟨key, entry⟩ mem same
  change key = name at same
  subst key
  have found := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp mem
  change environ_find src name = some entry at found
  simp [absent] at found

theorem copyEntries_find_clear (rows : List (CStringBytes × EnvEntry))
    (dst : Environment) (name : CStringBytes) (hidden : Bool)
    (unique : (rows.map Prod.fst).Nodup) (present : (name, ⟨none, hidden⟩) ∈ rows) :
    environ_find (rows.foldl copyEntry dst) name = some (clearEntry (environ_find dst name)) := by
  induction rows generalizing dst with
  | nil => simp at present
  | cons entry tail ih =>
    rw [List.foldl_cons]
    simp only [List.map_cons, List.nodup_cons] at unique
    rcases List.mem_cons.mp present with same | mem
    · subst entry
      rw [copyEntries_find_absent]
      · simp [copyEntry, clearEntry]
      · intro row inTail sameName
        apply unique.1
        exact List.mem_map.mpr ⟨row, inTail, sameName⟩
    · have different : entry.1 ≠ name := by
        intro same
        apply unique.1
        exact List.mem_map.mpr ⟨(name, ⟨none, hidden⟩), mem, same.symm⟩
      rw [ih _ unique.2 mem, copyEntry_find_other dst entry name different]

theorem copy_find_clear (src dst : Environment) (name : CStringBytes) (hidden : Bool)
    (present : environ_find src name = some ⟨none, hidden⟩) :
    environ_find (environ_copy src dst) name = some (clearEntry (environ_find dst name)) := by
  apply copyEntries_find_clear _ _ _ hidden (by simpa using src.nodup_keys)
  exact Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr present

theorem setValues_find_other (env : Environment) (values : List (CStringBytes × CStringBytes))
    (name : CStringBytes) (different : ∀ row ∈ values, row.1 ≠ name) :
    environ_find (setValues env values) name = environ_find env name := by
  induction values generalizing env with
  | nil => rfl
  | cons row tail ih =>
    change environ_find (setValues (environ_set env row.1 row.2) tail) name = _
    rw [ih _ (fun next mem => different next (List.mem_cons_of_mem _ mem))]
    exact set_find_other env row.1 name row.2 false (different row (List.mem_cons_self ..))

def RemovedAt (env : Environment) (name : CStringBytes) : Prop :=
  ∃ hidden, environ_find env name = some ⟨none, hidden⟩

theorem clears_keep_removed (env : Environment) (names : List CStringBytes)
    (name : CStringBytes) (removed : RemovedAt env name) :
    RemovedAt (names.foldl environ_clear env) name := by
  induction names generalizing env with
  | nil => exact removed
  | cons head tail ih =>
    apply ih
    by_cases same : head = name
    · subst head
      exact ⟨_, clear_find env name⟩
    · obtain ⟨hidden, found⟩ := removed
      exact ⟨hidden, (clear_find_other env head name same).trans found⟩

theorem session_removed (store : Store) (session : Nat) (args : SessionEnvArgs)
    (name : CStringBytes) (removed : RemovedAt (getScope store (.session session)) name)
    (terminal : ∀ row ∈ terminalValues args, row.1 ≠ name) (tmux : cstr "TMUX" ≠ name) :
    RemovedAt (environ_for_session store (some session) args) name := by
  obtain ⟨hidden, found⟩ := removed
  unfold environ_for_session
  rw [show ((some session).bind (store.sessions[·]?)).getD ∅ =
    getScope store (.session session) from rfl]
  obtain ⟨flag, kept⟩ := clears_keep_removed _ (systemdClears args) name
    ⟨_, (setValues_find_other _ _ _ terminal).trans (copy_find_clear _ _ _ hidden found)⟩
  exact ⟨flag, (set_find_other _ _ _ _ false tmux).trans kept⟩

theorem ensurePath_keeps_removed (env : Environment) (defaultPath name : CStringBytes)
    (removed : RemovedAt env name) : RemovedAt (ensurePath env defaultPath) name := by
  obtain ⟨hidden, found⟩ := removed
  refine ⟨hidden, ?_⟩
  by_cases same : cstr "PATH" = name
  · simp [ensurePath, same, found]
  · unfold ensurePath
    split
    · exact (set_find_other _ _ _ _ false same).trans found
    · exact found

theorem push_excludes_removed (env : Environment) (name value : CStringBytes)
    (removed : RemovedAt env name) : (name, value) ∉ environ_push env := by
  obtain ⟨hidden, found⟩ := removed
  intro member
  obtain ⟨⟨key, entry⟩, inEnv, emitted⟩ := List.mem_filterMap.mp member
  change (processValue key entry).map (key, ·) = some (name, value) at emitted
  cases output : processValue key entry with
  | none => simp [output] at emitted
  | some outputValue =>
    have same : key = name :=
      (show key = name ∧ outputValue = value by simpa [output] using emitted).1
    subst key
    have entryIsRemoved : entry = ⟨none, hidden⟩ := by
      have actual : environ_find env name = some entry :=
        Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp inEnv
      exact Option.some.inj (actual.symm.trans found)
    subst entry
    simp [processValue] at output

theorem session_removal_masks_global (store : Store) (session : Nat) (pane : UInt32)
    (args : PaneEnvArgs) (name value : CStringBytes)
    (removed : RemovedAt (getScope store (.session session)) name)
    (terminal : ∀ row ∈ terminalValues { args.server with noTerm := false }, row.1 ≠ name)
    (tmux : cstr "TMUX" ≠ name) (overrideAbsent : environ_find args.overrides name = none)
    (paneVars : ∀ row ∈ paneValues pane args, row.1 ≠ name)
    (shell : cstr "SHELL" ≠ name)
    (cwd : ∀ row ∈ args.actualCwd.toList.map (cstr "PWD", ·), row.1 ≠ name) :
    (name, value) ∉ paneProcessEnvironment store (some session) pane args := by
  apply push_excludes_removed
  obtain ⟨hidden, found⟩ := session_removed store session { args.server with noTerm := false }
    name removed terminal tmux
  have beforePath : RemovedAt
      (setValues (environ_copy args.overrides
        (environ_for_session store (some session) { args.server with noTerm := false }))
        (paneValues pane args)) name := by
    exact ⟨hidden, (setValues_find_other _ _ _ paneVars).trans
      ((copy_find_absent _ _ _ overrideAbsent).trans found)⟩
  obtain ⟨flag, kept⟩ := ensurePath_keeps_removed _ args.defaultPath name beforePath
  exact ⟨flag, (setValues_find_other _ _ _ cwd).trans
    ((set_find_other _ _ _ _ false shell).trans kept)⟩

theorem updatePattern_keeps_other (matchName : Bytes → Bytes → Bool)
    (src : ClientEnvironment) (dst : Environment) (pattern name : CStringBytes)
    (absent : src[name]? = none)
    (matched : pattern = name → ∃ row ∈ src.toList, matchName pattern.data row.1.data = true) :
    environ_find (updatePattern matchName src.toList dst pattern) name = environ_find dst name := by
  unfold updatePattern
  generalize filteredEq :
    (src.toList.filter fun entry => matchName pattern.data entry.1.data) = filtered
  cases filtered with
  | nil =>
    apply clear_find_other
    intro same
    obtain ⟨row, inSrc, matchesName⟩ := matched same
    have inFiltered : row ∈ src.toList.filter (fun entry => matchName pattern.data entry.1.data) :=
      List.mem_filter.mpr ⟨inSrc, matchesName⟩
    simp [filteredEq] at inFiltered
  | cons first rest =>
    apply setValues_find_other
    intro row inRows same
    have inSrc : row ∈ src.toList := by
      have : row ∈ src.toList.filter (fun entry => matchName pattern.data entry.1.data) := by
        rw [filteredEq]
        exact inRows
      exact (List.mem_filter.mp this).1
    have present := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp inSrc
    simp [same, absent] at present

theorem update_keeps_destination_only (patterns : List CStringBytes)
    (matchName : Bytes → Bytes → Bool) (src : ClientEnvironment) (dst : Environment)
    (name : CStringBytes) (absent : src[name]? = none)
    (matched : ∀ pattern ∈ patterns, pattern = name →
      ∃ row ∈ src.toList, matchName pattern.data row.1.data = true) :
    environ_find (environ_update patterns matchName src dst) name = environ_find dst name := by
  induction patterns generalizing dst with
  | nil => rfl
  | cons pattern tail ih =>
    change environ_find (environ_update tail matchName src
      (updatePattern matchName src.toList dst pattern)) name = _
    rw [ih _ (fun next mem => matched next (List.mem_cons_of_mem _ mem))]
    exact updatePattern_keeps_other matchName src dst pattern name absent
      (matched pattern (List.mem_cons_self ..))

theorem show_environment_ordered (store : Store) (target : Target) (scope : Scope)
    (global hidden shell : Bool) (selected : selectScope global target = .ok scope)
    (targetOK : (target.text.isSome && target.session.isNone) = false) :
    ∃ rows : List (CStringBytes × EnvEntry),
      (rows.map Prod.fst).Pairwise (fun a b => compare a b = .lt) ∧
      (showEnvironment store { global, hidden, shell } target).lines =
        rows.map (fun (name, entry) => renderEntry shell name entry) ∧
      rows = (getScope store scope).toList.filter (fun row => row.2.hidden == hidden) := by
  let env := getScope store scope
  let visible := fun (row : CStringBytes × EnvEntry) => row.2.hidden == hidden
  refine ⟨env.toList.filter visible, ?_, ?_, rfl⟩
  · have ordered : (env.toList.map Prod.fst).Pairwise (fun a b => compare a b = .lt) := by
      simpa using env.ordered_keys
    exact ordered.sublist (List.filter_sublist.map _)
  · simp only [showEnvironment, targetOK, Bool.false_eq_true, ite_false, selected]
    change env.toList.filterMap _ = (env.toList.filter visible).map _
    induction env.toList with
    | nil => rfl
    | cons row rest ih =>
      rcases row with ⟨name, entry⟩
      have step : visibleEntry { global, hidden, shell } name entry =
          (if visible (name, entry) then some (renderEntry shell name entry) else none) := rfl
      rw [List.filterMap_cons, step]
      cases same : visible (name, entry) <;> simp [same, ih]

theorem environ_push_keys_distinct (env : Environment) :
    ((environ_push env).map Prod.fst).Nodup := by
  have retained : ((environ_push env).map Prod.fst).Sublist (env.toList.map Prod.fst) := by
    unfold environ_push
    induction env.toList with
    | nil => exact .slnil
    | cons row rest ih =>
      rcases row with ⟨name, entry⟩
      cases output : processValue name entry with
      | none => simpa [output] using ih.cons name
      | some value => simpa [output] using ih.cons_cons name
  have distinct : (env.toList.map Prod.fst).Nodup := by simpa using env.nodup_keys
  exact distinct.sublist retained

theorem pane_process_keys_distinct (store : Store) (session : Option Nat) (pane : UInt32)
    (args : PaneEnvArgs) :
    ((paneProcessEnvironment store session pane args).map Prod.fst).Nodup :=
  environ_push_keys_distinct _

theorem environ_push_mem (env : Environment) (name value : CStringBytes) :
    (name, value) ∈ environ_push env ↔
      name.data.isEmpty = false ∧ name.data.contains 61 = false ∧
        environ_find env name = some ⟨some value, false⟩ := by
  constructor
  · intro present
    obtain ⟨⟨key, entry⟩, member, emitted⟩ := List.mem_filterMap.mp present
    change (processValue key entry).map (key, ·) = some (name, value) at emitted
    cases output : processValue key entry with
    | none => simp [output] at emitted
    | some result =>
      obtain ⟨rfl, rfl⟩ : key = name ∧ result = value := by simpa [output] using emitted
      have found : environ_find env key = some entry :=
        Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp member
      rcases entry with ⟨stored, hidden⟩
      cases hidden <;> cases empty : key.data.isEmpty <;>
        cases equals : key.data.contains 61 <;>
        simp_all [processValue, List.contains_eq_mem]
  · rintro ⟨nonempty, noEquals, found⟩
    refine List.mem_filterMap.mpr ⟨(name, ⟨some value, false⟩),
      Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr found, ?_⟩
    change (processValue name ⟨some value, false⟩).map (name, ·) = _
    have absent : 61 ∉ name.data := by simpa using noEquals
    simp [processValue, nonempty, absent]

theorem process_environment_spec (store : Store) (session : Option Nat) (pane : UInt32)
    (args : PaneEnvArgs) (name value : CStringBytes) :
    (name, value) ∈ paneProcessEnvironment store session pane args ↔
      name.data.isEmpty = false ∧ name.data.contains 61 = false ∧
        environ_find (paneEnvironment store session pane args) name = some ⟨some value, false⟩ :=
  environ_push_mem _ _ _

theorem copyEntries_find_value (rows : List (CStringBytes × EnvEntry)) (dst : Environment)
    (name value : CStringBytes) (hidden : Bool) (unique : (rows.map Prod.fst).Nodup)
    (present : (name, ⟨some value, hidden⟩) ∈ rows) :
    environ_find (rows.foldl copyEntry dst) name = some ⟨some value, hidden⟩ := by
  induction rows generalizing dst with
  | nil => simp at present
  | cons row rest ih =>
    rw [List.foldl_cons]
    obtain ⟨fresh, unique⟩ := List.nodup_cons.mp unique
    rcases List.mem_cons.mp present with rfl | member
    · rw [copyEntries_find_absent]
      · simp [copyEntry]
      · intro other member same
        exact fresh (List.mem_map.mpr ⟨other, member, same⟩)
    · exact ih _ unique member

theorem copy_find_value (src dst : Environment) (name value : CStringBytes) (hidden : Bool)
    (present : environ_find src name = some ⟨some value, hidden⟩) :
    environ_find (environ_copy src dst) name = some ⟨some value, hidden⟩ :=
  copyEntries_find_value _ _ _ _ _ (by simpa using src.nodup_keys)
    (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr present)

def localEntry (store : Store) (session : Option Nat) (name : CStringBytes) : Option EnvEntry :=
  session.bind (fun id => environ_find (getScope store (.session id)) name)

theorem localEntry_eq (store : Store) (session : Option Nat) (name : CStringBytes) :
    environ_find ((session.bind (store.sessions[·]?)).getD ∅) name =
      localEntry store session name := by
  cases session with
  | none => simp [localEntry, environ_find]
  | some id => rfl

theorem format_lookup_spec (store : Store) (session : Option Nat) (name : CStringBytes) :
    formatLookup store session name =
      match localEntry store session name with
      | some entry => entry.value
      | none => (environ_find store.global name).bind (·.value) := by
  cases session with
  | none => rfl
  | some id =>
    cases found : store.sessions[id]? with
    | none => simp [formatLookup, localEntry, getScope, found, environ_find]
    | some env =>
      cases entry : environ_find env name <;>
        simp [formatLookup, localEntry, getScope, found, entry]

def overlayEntry (new previous : Option EnvEntry) : Option EnvEntry :=
  match new with
  | none => previous
  | some ⟨none, _⟩ => some (clearEntry previous)
  | some ⟨some value, hidden⟩ => some ⟨some value, hidden⟩

theorem copy_lookup (src dst : Environment) (name : CStringBytes) :
    environ_find (environ_copy src dst) name =
      overlayEntry (environ_find src name) (environ_find dst name) := by
  cases result : environ_find src name with
  | none => exact copy_find_absent _ _ _ result
  | some entry =>
    rcases entry with ⟨value, hidden⟩
    cases value with
    | none => exact copy_find_clear _ _ _ _ result
    | some value => exact copy_find_value _ _ _ _ _ result

def assignEntry (name : CStringBytes) (previous : Option EnvEntry)
    (row : CStringBytes × CStringBytes) : Option EnvEntry :=
  if row.1 = name then some ⟨some row.2, false⟩ else previous

theorem set_lookup_at (env : Environment) (name key value : CStringBytes) :
    environ_find (environ_set env key value) name =
      assignEntry name (environ_find env name) (key, value) := by
  by_cases same : key = name
  · subst key
    simp [assignEntry]
  · simpa [assignEntry, same] using set_find_other env key name value false same

theorem setValues_lookup_at (env : Environment) (name : CStringBytes)
    (rows : List (CStringBytes × CStringBytes)) :
    environ_find (setValues env rows) name =
      rows.foldl (assignEntry name) (environ_find env name) := by
  induction rows generalizing env with
  | nil => rfl
  | cons head tail ih =>
    change environ_find (setValues (environ_set env head.1 head.2) tail) name = _
    rw [ih, List.foldl_cons, set_lookup_at]

theorem clearValues_lookup_at (env : Environment) (name : CStringBytes) (keys : List CStringBytes) :
    environ_find (keys.foldl environ_clear env) name =
      if name ∈ keys then some (clearEntry (environ_find env name)) else environ_find env name := by
  induction keys generalizing env with
  | nil => simp
  | cons key rest ih =>
    rw [List.foldl_cons, ih]
    by_cases same : key = name
    · subst key
      rw [clear_find]
      by_cases member : name ∈ rest <;> simp [member, clearEntry]
    · rw [clear_find_other _ _ _ same]
      simp [Ne.symm same]

theorem ensurePath_lookup_at (env : Environment) (name path : CStringBytes) :
    environ_find (ensurePath env path) name =
      if name = cstr "PATH" ∧ (environ_find env name).isNone then some ⟨some path, false⟩
      else environ_find env name := by
  unfold ensurePath
  by_cases pathName : name = cstr "PATH"
  · subst name
    split <;> rename_i absent <;> simp [absent]
  · split
    · exact (set_find_other env _ name path false (Ne.symm pathName)).trans (by simp [pathName])
    · simp [pathName]

theorem pane_environment_lookup (store : Store) (session : Option Nat) (pane : UInt32)
    (args : PaneEnvArgs) (name : CStringBytes) :
    let server := { args.server with noTerm := false }
    let inherited := overlayEntry (localEntry store session name)
      (overlayEntry (environ_find store.global name) none)
    let terminal := (terminalValues server).foldl (assignEntry name) inherited
    let cleared := if name ∈ systemdClears server then some (clearEntry terminal) else terminal
    let tmux := assignEntry name cleared (cstr "TMUX", tmuxValue server session)
    let overridden := overlayEntry (environ_find args.overrides name) tmux
    let withPane := (paneValues pane args).foldl (assignEntry name) overridden
    let withPath := if name = cstr "PATH" ∧ withPane.isNone then
      some ⟨some args.defaultPath, false⟩ else withPane
    let withShell := assignEntry name withPath (cstr "SHELL", paneShell args)
    environ_find (paneEnvironment store session pane args) name =
      (args.actualCwd.toList.map (cstr "PWD", ·)).foldl (assignEntry name) withShell := by
  dsimp only
  unfold paneEnvironment
  rw [setValues_lookup_at, set_lookup_at, ensurePath_lookup_at, setValues_lookup_at, copy_lookup]
  unfold environ_for_session
  rw [set_lookup_at, clearValues_lookup_at, setValues_lookup_at, copy_lookup, localEntry_eq, copy_lookup]
  simp [environ_find]

theorem copy_lookup_visible (src dst : Environment) (name value : CStringBytes) :
    environ_find (environ_copy src dst) name = some ⟨some value, false⟩ ↔
    (environ_find src name).or (environ_find dst name) = some ⟨some value, false⟩ := by
  cases found : environ_find src name with
  | none => rw [copy_find_absent _ _ _ found]; rfl
  | some entry =>
    rcases entry with ⟨stored, hidden⟩
    cases stored with
    | none => simp [copy_find_clear _ _ _ _ found, clearEntry]
    | some stored => rw [copy_find_value _ _ _ _ _ found]; rfl

theorem clears_find_other (env : Environment) (names : List CStringBytes)
    (name : CStringBytes) (absent : name ∉ names) :
    environ_find (names.foldl environ_clear env) name = environ_find env name := by
  induction names generalizing env with
  | nil => rfl
  | cons head tail ih =>
    rw [List.foldl_cons, ih _ (fun member => absent (List.mem_cons_of_mem _ member))]
    exact clear_find_other _ _ _ (fun same => absent (same ▸ List.mem_cons_self ..))

theorem pane_process_inherits (store : Store) (session : Option Nat) (pane : UInt32)
    (args : PaneEnvArgs) (name value : CStringBytes)
    (terminal : ∀ row ∈ terminalValues { args.server with noTerm := false }, row.1 ≠ name)
    (systemd : name ∉ systemdClears args.server) (tmux : cstr "TMUX" ≠ name)
    (overrideAbsent : environ_find args.overrides name = none)
    (paneVars : ∀ row ∈ paneValues pane args, row.1 ≠ name)
    (path : cstr "PATH" ≠ name) (shell : cstr "SHELL" ≠ name)
    (cwd : ∀ row ∈ args.actualCwd.toList.map (cstr "PWD", ·), row.1 ≠ name) :
    (name, value) ∈ paneProcessEnvironment store session pane args ↔
      name.data.isEmpty = false ∧ name.data.contains 61 = false ∧
        (localEntry store session name).or (environ_find store.global name) =
          some ⟨some value, false⟩ := by
  rw [process_environment_spec]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  unfold paneEnvironment
  rw [setValues_find_other _ _ _ cwd, set_find_other _ _ _ _ false shell]
  have pathLookup (env : Environment) :
      environ_find (ensurePath env args.defaultPath) name = environ_find env name := by
    unfold ensurePath
    split
    · exact set_find_other _ _ _ _ false path
    · rfl
  rw [pathLookup, setValues_find_other _ _ _ paneVars, copy_find_absent _ _ _ overrideAbsent]
  unfold environ_for_session
  rw [set_find_other _ _ _ _ false tmux, clears_find_other _ _ _ (show name ∉ systemdClears { args.server with noTerm := false } from systemd),
    setValues_find_other _ _ _ terminal, copy_lookup_visible, localEntry_eq]
  cases localEntry store session name with
  | none => simp only [Option.none_or]; rw [copy_lookup_visible]; cases environ_find store.global name <;> simp [environ_find]
  | some entry => rfl

theorem setValues_find_member (rows : List (CStringBytes × CStringBytes)) (dst : Environment)
    (name value : CStringBytes) (unique : (rows.map Prod.fst).Nodup)
    (present : (name, value) ∈ rows) :
    environ_find (setValues dst rows) name = some ⟨some value, false⟩ := by
  induction rows generalizing dst with
  | nil => simp at present
  | cons row rest ih =>
    change environ_find (setValues (environ_set dst row.1 row.2) rest) name = _
    obtain ⟨fresh, unique⟩ := List.nodup_cons.mp unique
    rcases List.mem_cons.mp present with rfl | member
    · rw [setValues_find_other]
      · exact set_find _ _ _ _
      · intro other member same
        exact fresh (List.mem_map.mpr ⟨other, member, same⟩)
    · exact ih _ unique member

def updateAction (matchName : Bytes → Bytes → Bool) (src : ClientEnvironment)
    (pattern name : CStringBytes) : Option (Option CStringBytes) :=
  if (src.toList.filter fun row => matchName pattern.data row.1.data).isEmpty then
    if pattern = name then some none else none
  else if matchName pattern.data name.data then src[name]?.map some else none

def applyUpdate (action : Option (Option CStringBytes)) (old : Option EnvEntry) :
    Option EnvEntry :=
  match action with
  | none => old
  | some none => some (clearEntry old)
  | some (some value) => some ⟨some value, false⟩

theorem updatePattern_lookup (matchName : Bytes → Bytes → Bool) (src : ClientEnvironment)
    (dst : Environment) (pattern name : CStringBytes) :
    environ_find (updatePattern matchName src.toList dst pattern) name =
      applyUpdate (updateAction matchName src pattern name) (environ_find dst name) := by
  unfold updatePattern updateAction
  generalize rowsEq : (src.toList.filter fun row => matchName pattern.data row.1.data) = rows
  cases rows with
  | nil =>
    by_cases same : pattern = name
    · subst pattern
      simp [applyUpdate, clearEntry]
    · simpa [applyUpdate, same] using clear_find_other dst pattern name same
  | cons head tail =>
    simp only [List.isEmpty_cons, Bool.false_eq_true, ite_false]
    change environ_find (setValues dst (head :: tail)) name = _
    by_cases matchedName : matchName pattern.data name.data = true
    · cases found : src[name]? with
      | none =>
        simp only [matchedName, ite_true, applyUpdate, Option.map_none]
        apply setValues_find_other
        intro row member same
        have inFilter : row ∈ src.toList.filter (fun row => matchName pattern.data row.1.data) := by
          simpa only [rowsEq] using member
        have present := List.mem_filter.mp inFilter
        have actual := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp present.1
        simp [same, found] at actual
      | some value =>
        simp only [matchedName, ite_true, applyUpdate, Option.map_some]
        apply setValues_find_member
        · have unique : (src.toList.map Prod.fst).Nodup := by simpa using src.nodup_keys
          apply List.Pairwise.sublist _ unique
          rw [← rowsEq]
          exact List.filter_sublist.map _
        · rw [← rowsEq]
          exact List.mem_filter.mpr ⟨Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr found, matchedName⟩
    · simp only [matchedName, applyUpdate]
      apply setValues_find_other
      intro row member same
      have inFilter : row ∈ src.toList.filter (fun row => matchName pattern.data row.1.data) := by
        simpa only [rowsEq] using member
      exact matchedName (same ▸ (List.mem_filter.mp inFilter).2)

theorem update_sets_and_clears (patterns : List CStringBytes) (matchName : Bytes → Bytes → Bool)
    (src : ClientEnvironment) (dst : Environment) (name : CStringBytes) :
    environ_find (environ_update patterns matchName src dst) name =
      patterns.foldl (fun old pattern => applyUpdate (updateAction matchName src pattern name) old)
        (environ_find dst name) := by
  induction patterns generalizing dst with
  | nil => rfl
  | cons pattern rest ih =>
    change environ_find (environ_update rest matchName src
      (updatePattern matchName src.toList dst pattern)) name = _
    rw [ih, List.foldl_cons, updatePattern_lookup]

theorem update_copies_matching_source (matchName : Bytes → Bytes → Bool) (src : ClientEnvironment)
    (dst : Environment) (pattern name value : CStringBytes)
    (matched : matchName pattern.data name.data = true) (found : src[name]? = some value) :
    environ_find (environ_update [pattern] matchName src dst) name = some ⟨some value, false⟩ := by
  have member : (name, value) ∈ src.toList.filter (fun row => matchName pattern.data row.1.data) :=
    List.mem_filter.mpr ⟨Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr found, matched⟩
  have nonempty : (src.toList.filter (fun row => matchName pattern.data row.1.data)).isEmpty = false := by
    cases h : src.toList.filter (fun row => matchName pattern.data row.1.data) with
    | nil => simp [h] at member
    | cons => rfl
  rw [update_sets_and_clears]
  simp only [List.foldl_cons, List.foldl_nil, updateAction, nonempty, Bool.false_eq_true, ite_false,
    matched, ite_true, found, Option.map_some, applyUpdate]

theorem update_clears_unmatched_pattern (matchName : Bytes → Bytes → Bool) (src : ClientEnvironment)
    (dst : Environment) (pattern : CStringBytes)
    (unmatched : ∀ row ∈ src.toList, matchName pattern.data row.1.data = false) :
    environ_find (environ_update [pattern] matchName src dst) pattern =
      some (clearEntry (environ_find dst pattern)) := by
  have noRows : (src.toList.filter fun row => matchName pattern.data row.1.data) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro row member
    simp [unmatched row member]
  rw [update_sets_and_clears]
  simp [updateAction, noRows, applyUpdate]

inductive EnvEdit where
  | set
  | hide
  | expand
  | unset
  | remove

def EnvEdit.flags : EnvEdit → List Bytes
  | .set => []
  | .hide => [bytes "-h"]
  | .expand => [bytes "-F"]
  | .unset => [bytes "-u"]
  | .remove => [bytes "-r"]

def EnvEdit.value (mode : EnvEdit) (value : CStringBytes) : Option CStringBytes :=
  match mode with
  | .unset | .remove => none
  | _ => some value

def EnvEdit.args (mode : EnvEdit) (global : Bool) (name value : CStringBytes) : SetEnvArgs :=
  { name, value := mode.value value, global
    hidden := match mode with | .hide => true | _ => false
    expand := match mode with | .expand => true | _ => false
    unset := match mode with | .unset => true | _ => false
    clear := match mode with | .remove => true | _ => false }

def runEnvArgv (store : Store) (target : Target) (expand : Bytes → Bytes)
    (arguments : List Bytes) : Option Step :=
  match Parse.parseCmd Parse.table 0 0 (arguments.map Parse.Value.text) with
  | .ok cmd => run store cmd target expand
  | .error _ => none

def globalFlag (global : Bool) : List Bytes := if global then [bytes "-g"] else []

def editArgv (mode : EnvEdit) (global : Bool) (name value : CStringBytes) : List Bytes :=
  [bytes "set-environment"] ++ globalFlag global ++ mode.flags ++
    [bytes "--", name.data] ++ ((mode.value value).toList.map CStringBytes.data)

def showArgv (global hidden : Bool) (name : Option CStringBytes) : List Bytes :=
  [bytes "show-environment"] ++ globalFlag global ++
    (if hidden then [bytes "-h"] else []) ++ [bytes "--"] ++ (name.toList.map CStringBytes.data)

theorem CStringBytes.eq_of_data {a b : CStringBytes} (same : a.data = b.data) : a = b := by
  cases a
  cases b
  cases same
  rfl

@[simp] theorem cString_of_cStringBytes (value : CStringBytes) :
    CStringBytes.ofBytes value.data = value := by
  rcases value with ⟨data, noNul⟩
  have unchanged : Parse.Lex.cString data = data := by
    induction data with
    | nil => rfl
    | cons head tail ih =>
      have headOk : (head != (0 : UInt8)) = true :=
        bne_iff_ne.mpr (fun same => noNul (same ▸ List.mem_cons_self ..))
      have tailOk : 0 ∉ tail := fun member => noNul (List.mem_cons_of_mem _ member)
      simpa [Parse.Lex.cString, List.takeWhile, headOk] using
        congrArg (head :: ·) (ih tailOk)
  exact CStringBytes.eq_of_data unchanged

def bareFlag (key : Char) : UInt8 × Parse.FlagUse :=
  (Parse.Args.ascii key, ⟨1, false, []⟩)

def editFlags (mode : EnvEdit) (global : Bool) : Parse.Args.Flags :=
  let g := if global then [bareFlag 'g'] else []
  match mode with
  | .set => g
  | .hide => g ++ [bareFlag 'h']
  | .expand => bareFlag 'F' :: g
  | .unset => g ++ [bareFlag 'u']
  | .remove => g ++ [bareFlag 'r']

def showFlags (global hidden : Bool) : Parse.Args.Flags :=
  (if global then [bareFlag 'g'] else []) ++ (if hidden then [bareFlag 'h'] else [])

theorem scan_end_of_flags (template : Bytes) (flags : Parse.Args.Flags) (tail : List Parse.Value) :
    Parse.Args.scanFlags template flags none (.text [45, 45] :: tail) = .ok (flags, tail) := by
  have dash : Parse.Args.ascii '-' = 45 := by decide +kernel
  simp [Parse.Args.scanFlags, Parse.Args.isFlagWord, dash]

theorem scan_bare_flag (template : Bytes) (flags : Parse.Args.Flags) (key : UInt8)
    (tail : List Parse.Value) (other : key ≠ 45) (alnum : Parse.Args.isAlnum key = true)
    (mode : Parse.Args.flagMode template key = some .bare) :
    Parse.Args.scanFlags template flags none (.text [45, key] :: tail) =
      Parse.Args.scanFlags template (Parse.Args.insertFlag key false none flags) none tail := by
  have dash : Parse.Args.ascii '-' = 45 := by decide +kernel
  have question : key ≠ Parse.Args.ascii '?' := by
    intro eq
    rw [eq] at alnum
    have notAlnum : Parse.Args.isAlnum (Parse.Args.ascii '?') = false := by decide +kernel
    rw [notAlnum] at alnum
    contradiction
  simp [Parse.Args.scanFlags, Parse.Args.isFlagWord, dash, other, Parse.Args.scanCluster,
    alnum, mode, question, Bind.bind, Except.bind]

theorem env_flag_spellings :
    bytes "--" = [45, 45] ∧ bytes "-g" = [45, 103] ∧ bytes "-h" = [45, 104] ∧
    bytes "-F" = [45, 70] ∧ bytes "-u" = [45, 117] ∧ bytes "-r" = [45, 114] := by decide +kernel

theorem lookup_from_exact (table : Array Parse.Entry) (name : Bytes) (index : Nat)
    (found : (match Parse.Lookup.scan name table.toList.zipIdx with
      | .exact n => n == index
      | _ => false) = true) :
    Parse.lookup table name = .ok index := by
  unfold Parse.lookup
  cases scanned : Parse.Lookup.scan name table.toList.zipIdx <;> simp_all

set_option maxRecDepth 8192 in
theorem parse_editArgv (mode : EnvEdit) (global : Bool) (name value : CStringBytes) :
    Parse.parseCmd Parse.table 0 0 ((editArgv mode global name value).map Parse.Value.text) =
      .ok (.mk 70 0 0 (editFlags mode global)
        (.text name.data :: ((mode.value value).toList.map (fun v => .text v.data)))) := by
  have lookup : Parse.lookup Parse.table (bytes "set-environment") = .ok 70 :=
    lookup_from_exact _ _ _ (by decide +kernel)
  have entry : Parse.table[70]? = some
    { name := bytes "set-environment", alias := some (bytes "setenv"), template := bytes "Fhgrt:u"
      lower := 1, upper := some 2, usage := bytes "[-Fhgru] [-t target-session] variable [value]", policy := none } :=
    by decide +kernel
  obtain ⟨dash, g, h, f, u, r⟩ := env_flag_spellings
  cases mode <;> cases global <;>
    simp only [editArgv, globalFlag, EnvEdit.flags, EnvEdit.value, Bool.false_eq_true, ite_true,
      ite_false, List.nil_append, List.cons_append, List.map_cons, List.map_nil,
      Option.toList_none, Option.toList_some, Parse.parseCmd, lookup, Bind.bind, Except.bind,
      entry, Parse.Args.parsePositionals, dash, g, h, f, u, r] <;>
    repeat first | rw [scan_bare_flag _ _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  all_goals rw [scan_end_of_flags]
  all_goals first | rfl | cbv

set_option maxRecDepth 8192 in
theorem parse_showArgv (global hidden : Bool) (name : Option CStringBytes) :
    Parse.parseCmd Parse.table 0 0 ((showArgv global hidden name).map Parse.Value.text) =
      .ok (.mk 75 0 0 (showFlags global hidden) (name.toList.map (fun n => .text n.data))) := by
  have lookup : Parse.lookup Parse.table (bytes "show-environment") = .ok 75 :=
    lookup_from_exact _ _ _ (by decide +kernel)
  have entry : Parse.table[75]? = some
    { name := bytes "show-environment", alias := some (bytes "showenv"), template := bytes "hgst:"
      lower := 0, upper := some 1, usage := bytes "[-hgs] [-t target-session] [variable]", policy := none } :=
    by decide +kernel
  obtain ⟨dash, g, h, _, _, _⟩ := env_flag_spellings
  cases global <;> cases hidden <;> cases name <;>
    simp only [showArgv, globalFlag, Bool.false_eq_true, ite_true, ite_false, List.nil_append,
      List.cons_append, List.map_cons, List.map_nil, Option.toList_none, Option.toList_some,
      Parse.parseCmd, lookup, Bind.bind, Except.bind, entry, Parse.Args.parsePositionals,
      dash, g, h] <;>
    repeat first | rw [scan_bare_flag _ _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  all_goals rw [scan_end_of_flags]
  all_goals first | rfl | cbv

set_option maxRecDepth 8192 in
theorem run_editArgv (store : Store) (target : Target) (expand : Bytes → Bytes) (mode : EnvEdit)
    (global : Bool) (name value : CStringBytes) :
    runEnvArgv store target expand (editArgv mode global name value) =
      some (setEnvironment store (mode.args global name value) target expand) := by
  rw [runEnvArgv, parse_editArgv]
  have entry : (Parse.table[70]?.map (·.name)).getD [] = bytes "set-environment" := by decide +kernel
  cases mode <;> cases global <;>
    simp [run, Command.positionals, Command.entryName, Command.has, Command.flagUse, EnvEdit.args,
      EnvEdit.value, editFlags, bareFlag, entry, Parse.Args.ascii] <;> cbv

set_option maxRecDepth 8192 in
theorem run_showArgv (store : Store) (target : Target) (expand : Bytes → Bytes)
    (global hidden : Bool) (name : Option CStringBytes) :
    runEnvArgv store target expand (showArgv global hidden name) =
      some (showEnvironment store { name, global, hidden } target) := by
  rw [runEnvArgv, parse_showArgv]
  have entry : (Parse.table[75]?.map (·.name)).getD [] = bytes "show-environment" := by decide +kernel
  have different : bytes "show-environment" ≠ bytes "set-environment" := by decide +kernel
  cases global <;> cases hidden <;> cases name <;>
    simp [run, Command.positionals, Command.entryName, Command.has, Command.flagUse, showFlags,
      bareFlag, entry, different, Parse.Args.ascii] <;> cbv

theorem run_show_environment_ordered (store : Store) (target : Target) (scope : Scope)
    (expand : Bytes → Bytes) (global hidden : Bool) (selected : selectScope global target = .ok scope)
    (targetOK : (target.text.isSome && target.session.isNone) = false) :
    ∃ (reply : Step) (rows : List (CStringBytes × EnvEntry)),
      runEnvArgv store target expand (showArgv global hidden none) = some reply ∧
      (rows.map Prod.fst).Pairwise (fun a b => compare a b = .lt) ∧
      reply.lines = rows.map (fun (name, entry) => renderEntry false name entry) := by
  obtain ⟨rows, ordered, lines, _⟩ :=
    show_environment_ordered store target scope global hidden false selected targetOK
  exact ⟨_, rows, run_showArgv _ _ _ _ _ _, ordered, lines⟩

def editThenShow (store : Store) (target : Target) (expand : Bytes → Bytes) (mode : EnvEdit)
    (global hidden : Bool) (name value : CStringBytes) : Option (Option Bytes × Option Bytes × List Bytes) :=
  (runEnvArgv store target expand (editArgv mode global name value)).bind fun edited =>
    (runEnvArgv edited.store target expand (showArgv global hidden (some name))).map fun shown =>
      (edited.error, shown.error, shown.lines)

theorem edit_then_show (store : Store) (target : Target) (scope : Scope)
    (expand : Bytes → Bytes) (mode : EnvEdit) (global hidden : Bool) (name value : CStringBytes)
    (nonempty : name.data.isEmpty = false) (noEquals : name.data.contains 61 = false)
    (selected : selectScope global target = .ok scope)
    (targetOK : (target.text.isSome && target.session.isNone) = false) :
    editThenShow store target expand mode global hidden name value = some
      (none,
        (match mode with
         | .unset => some (bytes "unknown variable: " ++ name.data)
         | _ => none),
        (match mode with
         | .set => if hidden then [] else [name.data ++ [61] ++ value.data]
         | .hide => if hidden then [name.data ++ [61] ++ value.data] else []
         | .expand => if hidden then [] else
             [name.data ++ [61] ++ Parse.Lex.cString (expand value.data)]
         | .unset => []
         | .remove =>
           if (environ_find (getScope store scope) name).any (·.hidden) == hidden
           then [45 :: name.data] else [])) := by
  have absent : 61 ∉ name.data := by simpa using noEquals
  simp only [editThenShow, run_editArgv, Option.bind_some, run_showArgv, Option.map_some]
  cases mode <;> cases hidden <;>
    simp [EnvEdit.args, EnvEdit.value, setEnvironment, nonempty, absent, selected,
      showEnvironment, targetOK, visibleEntry, renderEntry, CStringBytes.ofBytes, unset_find, fail] <;> split <;> rfl

theorem global_edit_then_session_lookup (store : Store) (sessionId : Nat) (name value : CStringBytes)
    (nonempty : name.data.isEmpty = false) (noEquals : name.data.contains 61 = false)
    (absent : environ_find (getScope store (.session sessionId)) name = none) :
    (runEnvArgv store { session := some sessionId } id (editArgv .set true name value)).map
      (fun edited => (edited.error, formatLookup edited.store (some sessionId) name,
        (runEnvArgv edited.store { session := some sessionId } id (editArgv .remove false name value)).map
          (fun removed => (removed.error, formatLookup removed.store (some sessionId) name)))) =
      some (none, some value, some (none, none)) := by
  have valid : 61 ∉ name.data := by simpa using noEquals
  change environ_find (store.sessions[sessionId]?.getD ∅) name = none at absent
  simp [run_editArgv, EnvEdit.args, EnvEdit.value, setEnvironment, nonempty, valid, selectScope,
    format_lookup_spec, localEntry, writeScope, getScope, absent, set_find, clear_find]

namespace Cases

mutual
theorem noAliases (raw : List Parse.RawCommand) :
    Parse.Build.NoAliases (Parse.stringCtx {}) false raw := by
  cases raw with
  | nil => simp [Parse.Build.NoAliases]
  | cons head tail =>
    obtain ⟨line, args⟩ := head
    rw [Parse.Build.NoAliases]
    refine ⟨?_, noAliasesArgs args, noAliases tail⟩
    cases args with
    | nil => trivial
    | cons arg rest => cases arg <;> simp [Parse.Build.NoAliasName, Parse.Build.aliasFor,
        Parse.stringCtx]
termination_by sizeOf raw

theorem noAliasesArgs (args : List Parse.RawArg) :
    Parse.Build.NoAliasesArgs (Parse.stringCtx {}) false args := by
  cases args with
  | nil => simp [Parse.Build.NoAliasesArgs]
  | cons arg rest =>
    cases arg with
    | text =>
      rw [Parse.Build.NoAliasesArgs]
      exact noAliasesArgs rest
    | block raw =>
      rw [Parse.Build.NoAliasesArgs]
      exact ⟨noAliases raw, noAliasesArgs rest⟩
termination_by sizeOf args
end

theorem parseString_default_store (store : Store) (input : Bytes) :
    parseString store {} input =
      let env := toParseEnv store.global
      let parsed := Parse.parseText (Parse.stringCtx {}) env (Parse.Lex.cString input)
      ({ store with global := environ_copy (fromParseEnv parsed.env) store.global },
        Parse.parseString {} env input) := by
  apply Prod.ext
  · unfold parseString Parse.parseString
    dsimp only
    split
    · rfl
    · rw [Parse.build_env_no_alias _ _ _ _ _ (noAliases _)]
  · rfl

def observe (step : Step) : List Bytes × Option Bytes := (step.lines, step.error)

def shown (lines : List String) : List Bytes × Option Bytes := (lines.map bytes, none)

def executeCommand (store : Store) (target : Target) (expand : Bytes → Bytes)
    (result : Except Bytes Tmuxspec.Parse.Cmd) : Step :=
  match result with
  | .error error => fail store error
  | .ok cmd => (run store cmd { target with text := Command.targetText cmd } expand).getD
    (fail store (bytes "outside"))

def argv (store : Store) (args : List String)
    (session : Option Nat := none) (expand : Bytes → Bytes := id) : Step :=
  executeCommand store { session } expand
    (Tmuxspec.Parse.parseCmd Tmuxspec.Parse.table 0 0
      (args.map fun arg => .text (bytes arg)))

def executeText (store : Store) (input : Bytes) : Step :=
  let parsed := Tmuxspec.Parse.parseText (Tmuxspec.Parse.stringCtx {}) (toParseEnv store.global) input
  let (store, _) := parseString store {} input
  match parsed.error with
  | some error => fail store error.message
  | none =>
    match parsed.commands.filter (fun command => !command.2.isEmpty) with
    | [] => { store }
    | [(line, args)] =>
      let values := args.filterMap fun
        | .text text => some (Tmuxspec.Parse.Value.text text)
        | .block _ => none
      executeCommand store {} id (Tmuxspec.Parse.parseCmd Tmuxspec.Parse.table line 0 values)
    | _ => fail store (bytes "outside")

def putGlobal (store : Store) (name value : String) (hidden : Bool := false) : Store :=
  { store with global := environ_set store.global (cstr name) (cstr value) hidden }

example :
    let store := putGlobal (putGlobal (putGlobal {} "b" "2") "A" "1") "a" "3"
    observe (argv store ["showenv", "-g"]) = shown ["A=1", "a=3", "b=2"] := by decide +kernel

example :
    let store := (argv {} ["setenv", "-g", "E", ""]).store
    observe (argv store ["showenv", "-g", "E"]) = shown ["E="] := by decide +kernel

example :
    let store := (argv {} ["setenv", "-gr", "E"]).store
    observe (argv store ["showenv", "-g", "E"]) = shown ["-E"] := by decide +kernel

example :
    let store := (argv {} ["setenv", "-gr", "E"]).store
    let store := (argv store ["setenv", "-gu", "E"]).store
    observe (argv store ["showenv", "-g", "E"]) = ([], some (bytes "unknown variable: E")) := by decide +kernel

example :
    let store := (argv {} ["setenv", "-gh", "H", "v"]).store
    observe (argv store ["showenv", "-g", "H"]) = shown [] := by decide +kernel

example :
    let store := putGlobal (putGlobal {} "H" "v" true) "V" "v"
    observe (argv store ["showenv", "-gh", "V"]) = shown [] := by decide +kernel

example :
    let store := (argv (putGlobal {} "H" "v" true) ["setenv", "-gr", "H"]).store
    observe (argv store ["showenv", "-ghs", "H"]) = shown ["unset H;"] := by decide +kernel

example :
    let store := (argv {} ["setenv", "-ghr", "H"]).store
    observe (argv store ["showenv", "-g", "H"]) = shown ["-H"] := by decide +kernel

example :
    let store := (argv (putGlobal {} "H" "v" true) ["setenv", "-g", "H", "new"]).store
    observe (argv store ["showenv", "-g", "H"]) = shown ["H=new"] := by decide +kernel

example :
    observe (argv {} ["setenv", "-gur", "V", "value"]) =
      ([], some (bytes "can't specify a value with -u")) := by decide +kernel

example :
    observe (argv {} ["setenv", "-gFr", "V", "#{missing}"] none (fun _ => [])) =
      ([], some (bytes "can't specify a value with -r")) := by decide +kernel

example :
    observe (argv {} ["setenv", "-g", "V"]) = ([], some (bytes "no value specified")) := by decide +kernel

example :
    observe (argv {} ["setenv", "-g", "", "v"]) =
      ([], some (bytes "empty variable name")) := by decide +kernel

example :
    observe (argv {} ["setenv", "-g", "A=B", "v"]) =
      ([], some (bytes "variable name contains =")) := by decide +kernel

example :
    let step := argv {} ["setenv", "-g", "-t", "missing", "V", "v"]
    observe step = shown [] ∧
      environ_find step.store.global (cstr "V") = some ⟨some (cstr "v"), false⟩ := by decide +kernel

example :
    observe (argv {} ["showenv", "-g", "-t", "missing", "V"]) =
      ([], some (bytes "no such session: missing")) := by decide +kernel

example :
    observe (argv {} ["showenv", "V"]) = ([], some (bytes "no current session")) := by decide +kernel

example :
    let store := addSession (putGlobal {} "V" "v") 0
    observe (argv store ["showenv", "V"] (some 0)) =
      ([], some (bytes "unknown variable: V")) := by decide +kernel

example :
    let value := CStringBytes.ofBytes [36, 96, 34, 92, 10, 88]
    let store : Store := { global := environ_set ∅ (cstr "Q") value }
    observe (argv store ["showenv", "-gs", "Q"]) =
      ([[81, 61, 34, 92, 36, 92, 96, 92, 34, 92, 92, 10, 88, 34, 59, 32,
        101, 120, 112, 111, 114, 116, 32, 81, 59]], none) := by decide +kernel

example :
    let env := environ_put ∅ (cstr "=x=y")
    observe (argv { global := env } ["showenv", "-g", ""]) = shown ["=x=y"] ∧
      environ_push env = [] := by decide +kernel

example :
    let src := environ_clear (environ_set ∅ (cstr "X") (cstr "old") true) (cstr "X")
    environ_find (environ_copy src ∅) (cstr "X") = some ⟨none, false⟩ := by decide +kernel

example :
    let src := environ_clear ∅ (cstr "X")
    let dst := environ_set ∅ (cstr "X") (cstr "old") true
    environ_find (environ_copy src dst) (cstr "X") = some ⟨none, true⟩ := by decide +kernel

def fooMatch (pattern name : Bytes) : Bool :=
  pattern == bytes "FOO*" && (bytes "FOO").isPrefixOf name

example :
    let dst := environ_set ∅ (cstr "FOO1") (cstr "old")
    let env := environ_update [cstr "FOO*"] fooMatch ∅ dst
    observe (argv { global := env } ["showenv", "-g"]) = shown ["-FOO*", "FOO1=old"] := by decide +kernel

example :
    let src : ClientEnvironment := (∅ : ClientEnvironment).insert (cstr "FOO1") (cstr "new")
      |>.insert (cstr "FOO2") (cstr "y")
    let dst := environ_set (environ_set ∅ (cstr "FOO1") (cstr "hidden") true)
      (cstr "FOO3") (cstr "old")
    let env := environ_update [cstr "FOO*"] fooMatch src dst
    observe (argv { global := env } ["showenv", "-g"]) =
      shown ["FOO1=new", "FOO2=y", "FOO3=old"] := by decide +kernel

def samplePaneArgs : PaneEnvArgs :=
  { server := { defaultTerminal := cstr "screen", version := cstr tmuxVersion
                socketPath := cstr "/tmp/tmux", serverPid := 9 }
    defaultPath := cstr "/bin", defaultShell := cstr "/bin/sh",
    fallbackShell := cstr "/bin/sh", executableShell := fun _ => true }

example :
    let store := putGlobal (addSession {} 0) "PATH" "/global"
    let store := (argv store ["setenv", "-r", "PATH"] (some 0)).store
    let env := paneEnvironment store (some 0) 12 samplePaneArgs
    environ_find env (cstr "PATH") = some ⟨none, false⟩ ∧
      (environ_push env).all (fun (name, _) => name != cstr "PATH") = true := by decide +kernel

example :
    let overrides := setValues ∅ [(cstr "TERM", cstr "local"), (cstr "TMUX", cstr "custom"),
      (cstr "TMUX_PANE", cstr "wrong")]
    let env := paneProcessEnvironment (addSession {} 0) (some 0) 12 { samplePaneArgs with overrides }
    env.filter (fun (name, _) =>
      [cstr "TERM", cstr "TMUX", cstr "TMUX_PANE"].contains name) =
      [(cstr "TERM", cstr "local"), (cstr "TMUX", cstr "custom"),
        (cstr "TMUX_PANE", cstr "%12")] := by decide +kernel

example :
    let (store, _) := parseString {} {} (bytes "%hidden H=secret")
    let step := executeText store (bytes "setenv -g X \"$H\"")
    observe step = shown [] ∧
      environ_find step.store.global (cstr "H") = some ⟨some (cstr "secret"), true⟩ ∧
      environ_find step.store.global (cstr "X") = some ⟨some (cstr "secret"), false⟩ := by
  simp only [executeText, parseString_default_store]
  decide +kernel

example :
    observe (executeText {} (bytes "ENV=X showenv -g ENV")) = shown ["ENV=X"] := by
  simp only [executeText, parseString_default_store]
  decide +kernel

example :
    let step := executeText {} (bytes "showenv -g ENV; ENV=X")
    observe step = shown [] ∧
      environ_find step.store.global (cstr "ENV") = some ⟨some (cstr "X"), false⟩ := by
  simp only [executeText, parseString_default_store]
  decide +kernel

example :
    let store := putGlobal (addSession {} 0) "X" "global"
    let store := (argv store ["setenv", "-r", "X"] (some 0)).store
    let step := executeText store (bytes "setenv -g Y \"$X\"")
    formatLookup store (some 0) (cstr "X") = none ∧
      environ_find step.store.global (cstr "Y") = some ⟨some (cstr "global"), false⟩ := by
  simp only [executeText, parseString_default_store]
  decide +kernel

theorem hidden_variable_is_visible_to_format_only :
    let store := putGlobal {} "X" "secret" true
    formatLookup store none (cstr "X") = some (cstr "secret") ∧
      ((paneProcessEnvironment store none 0 samplePaneArgs).map Prod.fst).contains (cstr "X") =
        false := by
  decide +kernel

theorem session_show_does_not_fall_back :
    let store := addSession (putGlobal {} "X" "global") 0
    formatLookup store (some 0) (cstr "X") = some (cstr "global") ∧
      observe (argv store ["showenv", "X"] (some 0)) =
        ([], some (bytes "unknown variable: X")) := by
  decide +kernel

theorem remove_hidden_entry_keeps_it_hidden :
    let before := putGlobal {} "X" "secret" true
    let after := (argv before ["setenv", "-gr", "X"]).store
    observe (argv after ["showenv", "-g", "X"]) = shown [] ∧
      observe (argv after ["showenv", "-gh", "X"]) = shown ["-X"] := by
  decide +kernel

theorem pane_terminal_replaces_inherited_term :
    let store := putGlobal {} "TERM" "old"
    let environment := paneEnvironment store none 0 samplePaneArgs
    environ_find environment (cstr "TERM") = some ⟨some (cstr "screen"), false⟩ := by
  decide +kernel

theorem update_unmatched_wildcard_clears_literal_only :
    let dst := environ_set ∅ (cstr "FOO1") (cstr "old")
    let env := environ_update [cstr "FOO*"] fooMatch ∅ dst
    environ_find env (cstr "FOO*") = some ⟨none, false⟩ ∧
      environ_find env (cstr "FOO1") = some ⟨some (cstr "old"), false⟩ := by
  decide +kernel

end Cases

end Tmuxspec.Server.Env
