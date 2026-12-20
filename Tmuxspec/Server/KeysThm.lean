import Tmuxspec.Server.KeysDefaults1
import Tmuxspec.Server.KeysDefaults2
import Tmuxspec.Server.KeysDefaults3
import Tmuxspec.Server.KeysDefaults4
import Tmuxspec.Server.KeysDefaults5

namespace Tmuxspec.Server.Keys

open Tmuxspec.Parse

theorem lookup_erase [BEq α] [LawfulBEq α] [DecidableEq α] (target key : α) (entries : Entries α β) :
    lookup target (erase key entries) = if target = key then none else lookup target entries := by
  induction entries with
  | nil => simp [lookup, erase]
  | cons entry rest ih =>
    rcases entry with ⟨name, value⟩
    by_cases removed : name = key
    · subst name
      by_cases same : target = key
      · simp [erase, same] at ih ⊢
        exact ih
      · have different : key ≠ target := Ne.symm same
        simpa [erase, lookup, same, different] using ih
    · by_cases found : name = target
      · subst name
        simp [erase, lookup, removed]
      · simpa [erase, lookup, removed, found] using ih

theorem lookup_put [BEq α] [LawfulBEq α] [DecidableEq α] [Ord α]
    (target key : α) (value : β) (entries : Entries α β) :
    lookup target (put key value entries) =
      if target = key then some value else lookup target entries := by
  induction entries with
  | nil =>
    by_cases same : target = key
    · simp [lookup, put, same]
    · simp [lookup, put, same, Ne.symm same]
  | cons entry rest ih =>
    by_cases insertHere : (entry.1 == key || compare key entry.1 == .lt) = true
    · simp only [put, insertHere, ite_true]
      have erased := lookup_erase target key (entry :: rest)
      by_cases same : target = key
      · simp [lookup, same]
      · simpa [lookup, same, Ne.symm same] using erased
    · have different : entry.1 ≠ key := by
        intro eq
        simp [eq] at insertHere
      simp only [put, insertHere]
      by_cases same : entry.1 = target
      · have targetDifferent : target ≠ key := by simpa [same] using different
        simp [lookup, same, targetDifferent]
      · simpa [lookup, same] using ih

theorem find_updated (store : Store) (name : Bytes) (key : Key)
    (current : KeyTable) (binding : Binding) :
    findBinding { store with tables := put name (updateBinding current key binding) store.tables }
      name key = some binding := by
  simp [findBinding, updateBinding, lookup_put]

theorem overwrite (store : Store) (name : Bytes) (key : Key) (note : Option Bytes)
    (repeats : Bool) (commands : List Cmd) :
    findBinding (key_bindings_add store name key note repeats (some commands)) name (normalize key) =
      some ⟨commands, note, repeats⟩ := by
  simpa [key_bindings_add] using
    find_updated store name (normalize key) ((lookup name store.tables).getD {}) ⟨commands, note, repeats⟩

theorem bodyless (store : Store) (name : Bytes) (key : Key) (note : Option Bytes)
    (repeats : Bool) (binding : Binding)
    (found : findBinding store name (normalize key) = some binding) :
    findBinding (key_bindings_add store name key note repeats none) name (normalize key) =
      some ⟨binding.commands, note.orElse (fun _ => binding.note), repeats || binding.repeats⟩ := by
  cases tableFound : lookup name store.tables with
  | none => simp [findBinding, tableFound] at found
  | some current =>
    have activeFound : lookup (normalize key) current.active = some binding := by
      simpa [findBinding, tableFound] using found
    simpa [key_bindings_add, tableFound, activeFound, editBinding] using
      find_updated store name (normalize key) current (editBinding note repeats binding)

theorem unlink_table_no_insert (store : Store) (name query : Bytes) (key : Key) (binding : Binding)
    (found : findBinding (unlinkTable store name) query key = some binding) :
    findBinding store query key = some binding := by
  by_cases same : query = name
  · simp [findBinding, unlinkTable, lookup_erase, same] at found
  · simpa [findBinding, unlinkTable, lookup_erase, same] using found

theorem remove_table_no_insert (store : Store) (name query : Bytes) (key : Key) (binding : Binding)
    (found : findBinding (key_bindings_remove_table store name) query key = some binding) :
    findBinding store query key = some binding := by
  unfold key_bindings_remove_table at found
  split at found
  · by_cases same : query = name
    · simp only [findBinding, lookup_put, same, ite_true] at found
      simp [lookup] at found
    · simpa [findBinding, lookup_put, lookup_erase, same] using found
  · exact unlink_table_no_insert _ _ _ _ _ found

theorem remove_no_insert (store : Store) (name query : Bytes) (key queryKey : Key) (binding : Binding)
    (found : findBinding (key_bindings_remove store name key) query queryKey = some binding) :
    findBinding store query queryKey = some binding := by
  unfold key_bindings_remove at found
  cases tableFound : lookup name store.tables with
  | none => simpa [tableFound] using found
  | some current =>
    simp only [tableFound] at found
    split at found
    · exact found
    · split at found
      · exact unlink_table_no_insert _ _ _ _ _ found
      · by_cases nameSame : query = name
        · subst query
          by_cases keySame : queryKey = normalize key
          · simp [findBinding, lookup_put, lookup_erase, keySame] at found
          · simpa [findBinding, lookup_put, lookup_erase, tableFound, keySame] using found
        · simpa [findBinding, lookup_put, nameSame] using found

theorem unbind_table_success (store : Store) (name : Bytes) (args : List Value)
    (next : Store) (result : unbindTable store name args = .ok next) :
    next = key_bindings_remove_table store name := by
  unfold unbindTable at result
  split at result
  · contradiction
  · split at result
    · contradiction
    · cases result
      rfl

theorem unbind_one_success (store : Store) (name : Bytes) (explicit : Bool)
    (args : List Value) (next : Store) (result : unbindOne store name explicit args = .ok next) :
    ∃ code, next = key_bindings_remove store name code := by
  cases head : args.head? with
  | none => simp [unbindOne, head] at result
  | some first =>
    cases parsed : bindableKey (valueText first) with
    | error reason => simp [unbindOne, head, parsed, bind, Except.bind] at result
    | ok code =>
      simp only [unbindOne, head, parsed, bind, Except.bind] at result
      split at result
      · contradiction
      · exact ⟨code, (Except.ok.inj result).symm⟩

theorem unbind_no_insert (store : Store) (ctx : Context) (flags : Args.Flags) (args : List Value)
    (query : Bytes) (key : Key) (binding : Binding)
    (found : findBinding (unbindKey store ctx flags args).store query key = some binding) :
    findBinding store query key = some binding := by
  cases mode : present flags 'a' with
  | false =>
    cases transition : unbindOne store (targetTable flags) (present flags 'T') args with
    | error reason =>
      cases reason <;> simp_all [unbindKey]
    | ok next =>
      obtain ⟨code, rfl⟩ := unbind_one_success _ _ _ _ _ transition
      exact remove_no_insert _ _ _ _ _ _ (by simpa [unbindKey, mode, transition] using found)
  | true =>
    cases transition : unbindTable store (targetTable flags) args with
    | error reason =>
      cases reason <;> simp_all [unbindKey]
    | ok next =>
      have equal := unbind_table_success _ _ _ _ transition
      subst next
      exact remove_table_no_insert _ _ _ _ _ (by simpa [unbindKey, mode, transition] using found)

theorem reset_absent (store : Store) (name : Bytes) (key : Key)
    (absent : findBinding store name (normalize key) = none) :
    key_bindings_reset store name key = store := by
  cases tableFound : lookup name store.tables with
  | none => simp [key_bindings_reset, tableFound]
  | some current =>
    have missing : lookup (normalize key) current.active = none := by
      simpa [findBinding, tableFound] using absent
    simp [key_bindings_reset, tableFound, missing]

theorem reset_default (store : Store) (name : Bytes) (key : Key)
    (current : KeyTable) (binding : Binding)
    (tableFound : lookup name store.tables = some current)
    (active : (lookup (normalize key) current.active).isSome = true)
    (defaultFound : lookup (normalize key) current.defaults = some binding) :
    findBinding (key_bindings_reset store name key) name (normalize key) = some binding := by
  cases found : lookup (normalize key) current.active with
  | none => simp [found] at active
  | some previous =>
    simpa [key_bindings_reset, tableFound, found, defaultFound] using
      find_updated store name (normalize key) current binding

theorem list_store (store : Store) (ctx : Context) (flags : Args.Flags) (args : List Value) :
    (listKeys store ctx flags args).store = store := rfl

def exactRequest (name spelling : Bytes) (key : Key) : ListRequest :=
  { tableName := some name, key := some (spelling, key) }

theorem list_after_add (store : Store) (ctx : Context) (name spelling : Bytes)
    (key : Key) (note : Option Bytes) (repeats : Bool) (commands : List Cmd) :
    let request := exactRequest name spelling (normalize key)
    let binding : Binding := ⟨commands, note, repeats⟩
    listRows (key_bindings_add store name key note repeats (some commands)) ctx request =
      renderRows ctx request [⟨name, normalize key, binding⟩] := by
  simp [exactRequest, listRows, selectRows, key_bindings_add, lookup_put, updateBinding,
    filterRows, bind, Except.bind, pure, Except.pure]

theorem bind_then_list (store : Store) (ctx : Context) (flags listFlags : Args.Flags)
    (first : Value) (args listArgs : List Value) (spelling : Bytes) (key : Key)
    (commands : List Cmd) (env : Env)
    (parsedKey : bindableKey (valueText first) = .ok key)
    (parsedBody : bindingCommands ctx args = (.ok (some commands), env))
    (parsedListing : readListRequest listFlags listArgs =
      .ok (exactRequest (targetTable flags) spelling (normalize key))) :
    let name := targetTable flags
    let request := exactRequest name spelling (normalize key)
    let binding : Binding := ⟨commands, flagValue flags 'N', present flags 'r'⟩
    (listKeys (bindKey store ctx flags (first :: args)).store ctx listFlags listArgs).result =
      renderRows ctx request [⟨name, normalize key, binding⟩] := by
  simpa [bindKey, parsedKey, parsedBody, listKeys, parsedListing, Except.bind] using
    list_after_add store ctx (targetTable flags) spelling key
      (flagValue flags 'N') (present flags 'r') commands

theorem send_fallback (ctx : Context) (text : Bytes) (code : Nat)
    (parsed : Options.keyFromString Options.keyNames text = .key code)
    (notNone : (UInt64.ofNat code == noneKey) = false)
    (notMouse : mouseKey (UInt64.ofNat code) = false)
    (rejected : ctx.accepts (UInt64.ofNat code) = false) :
    namedInput ctx text = .ok (.key (UInt64.ofNat code) :: literalText text) := by
  simp [namedInput, parsed, notNone, notMouse, rejected]


theorem send_repeats_in_order (ctx : Context) (flags : Args.Flags)
    (args : List Value) (count : Nat) (inputs : List (List PaneInput))
    (nonempty : args.isEmpty = false) (writable : ctx.readOnly = false)
    (noMode : ctx.paneHasMode = false)
    (ordinary : present flags 'X' = false ∧ present flags 'M' = false ∧ present flags 'K' = false)
    (counted : sendCount ctx flags = .ok count)
    (decoded : args.mapM (sendArgument ctx flags) = .ok inputs) :
    (send ctx flags args).map Output.pane =
      .ok ((List.replicate count inputs.flatten).flatten) := by
  obtain ⟨mode, mouse, client⟩ := ordinary
  cases flattened : inputs.flatten with
  | nil =>
    have empty (n : Nat) : (List.replicate n ([] : List PaneInput)).flatten = [] := by
      induction n with
      | zero => rfl
      | succ n ih => simp [List.replicate_succ, ih]
    simp [send, writable, noMode, mode, mouse, client, counted, decoded, nonempty,
      bind, Except.bind, pure, Except.pure, Except.map, Output.pane, flattened, empty]
  | cons first rest =>
    simp [send, writable, noMode, mode, mouse, client, counted, decoded, nonempty,
      bind, Except.bind, pure, Except.pure, Except.map, Output.pane, flattened]

theorem send_mode_command_without_mode (ctx : Context) (flags : Args.Flags)
    (args : List Value) (count : Nat) (mode : present flags 'X' = true)
    (noMode : ctx.paneHasMode = false) (counted : sendCount ctx flags = .ok count) :
    send ctx flags args = .error (failure (bytes "not in a mode")) := by
  simp [send, mode, noMode, counted, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]

theorem send_client_without_attachment (ctx : Context) (flags : Args.Flags)
    (args : List Value) (count : Nat) (client : present flags 'K' = true)
    (nonempty : args.isEmpty = false) (absent : ctx.attachedClient = false)
    (writable : ctx.readOnly = false)
    (ordinary : present flags 'X' = false ∧ present flags 'M' = false)
    (counted : sendCount ctx flags = .ok count) :
    send ctx flags args = .ok { resetInput := present flags 'R' } := by
  simp [send, client, nonempty, absent, writable, ordinary.1, ordinary.2,
    counted, bind, Except.bind, pure, Except.pure]

theorem dispatchClientKey_enters_prefix (store : Store) (table root : Bytes)
    (key primary secondary : Key) (timeout repeatTime : Int)
    (ordinary : mouseKey key = false) (other : table ≠ bytes "prefix")
    (matched : normalize key = normalize primary) :
    dispatchClientKey store table root key primary secondary timeout repeatTime = .ok .enterPrefix := by
  simp [dispatchClientKey, ordinary, other, matched, pure, Except.pure]

theorem dispatchClientKey_unbound (store : Store) (table root : Bytes)
    (key primary secondary : Key) (repeatTime : Int)
    (ordinary : mouseKey key = false)
    (first : normalize key ≠ normalize primary) (second : normalize key ≠ normalize secondary)
    (miss : clientBinding store table (normalize key) = none)
    (fallback : clientBinding store root (normalize key) = none) :
    dispatchClientKey store table root key primary secondary 0 repeatTime =
      .ok (if table == root then .forward else .discard) := by
  by_cases same : table = root <;>
    simp [dispatchClientKey, ordinary, first, second, miss, fallback, same, pure, Except.pure]

theorem default_bindings_parse_and_bind :
    (defaultBindingsExcept [111, 135, 136]).all defaultParsesAndBinds = true := by
  apply indexed_defaults_except
  have covered : (List.range' 0 defaultBindings.length).filter
        (fun index => !([111, 135, 136] : List Nat).contains index) =
      List.range' 0 111 ++ List.range' 112 23 ++ List.range' 137 57 ++
      List.range' 194 57 ++ List.range' 251 57 := by decide +kernel
  simp only [covered, List.all_append, defaultChecks1, defaultChecks2, defaultChecks3,
    defaultChecks4, defaultChecks5,
    Bool.true_and]

set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option Elab.async false

def textReply (store : Store) (text : String) : Reply :=
  let ctx : Context := {}
  let parsed := replayParse ctx.parser ctx.env (bytes text)
  match parsed.result with
  | .ok [command] =>
    (run store { ctx with env := parsed.env } command).getD
      ⟨store, .error (outside "command"), parsed.env⟩
  | .ok _ => ⟨store, .error (outside "command count"), parsed.env⟩
  | .error problem => ⟨store, .error (failure problem.message), parsed.env⟩

def prepare (commands : List String) : Store :=
  commands.foldl (fun store text => (textReply store text).store) {}

inductive Observation where
  | ok (lines : List Bytes) (pane : List PaneInput) (resetInput : Bool)
  | error (message : Option Bytes)
  | outside
deriving DecidableEq

def observe (reply : Reply) : Observation :=
  match reply.result with
  | .ok output => .ok output.lines output.pane output.resetInput
  | .error (.error message) => .error message
  | .error (.outside _) => .outside

def check (setup : List String) (command : String) : Observation :=
  observe (textReply (prepare setup) command)

def lines (rows : List String) : Observation := .ok (rows.map bytes) [] false

def errorText (text : String) : Observation := .error (some (bytes text))

def inputs (pane : List PaneInput) : Observation := .ok [] pane false

def asciiInputs (text : String) : List PaneInput := (bytes text).map fun byte => .text [byte]

theorem parse_separator (env : Env) :
    parseArguments defaultParseContext env [bytes ";"] = ⟨.ok [], env⟩ := by
  have ends : Build.argumentEnd (bytes ";") = (true, none) := by decide +kernel
  have split : splitArguments 0 [bytes ";"] = [(0, [])] := by
    simp [splitArguments, Build.split, ends]
  simp only [parseArguments, argumentsCtx, split, build, Build.commands.eq_3]
  rw [Build.command.eq_def]
  simp [defaultParseContext, bind, Except.bind, pure, Except.pure, Build.commands.eq_1, Build.allocate]

example :
    let reply := runArguments (withCommandClient {}) {} [bytes ";"]
    (reply.error.isNone, reply.lines, reply.batches.isNone) = (true, [], true) := by
  have parsed : parseArguments ({} : Context).parser ({} : Context).env [bytes ";"] =
      ⟨.ok [], Env.empty⟩ := parse_separator _
  simp only [runArguments, parsed] <;> decide +kernel

example :
    let store := withCommandClient (snapshot (prepare ["bind -n x { display-message }"]))
    let removed := textReply store "unbind-key -aT root"
    (observe removed, observe (textReply removed.store "list-keys -T root")) =
      (lines [], lines []) := by decide +kernel

example :
    let store := withCommandClient (prepare ["bind -n x { display-message }"])
    let removed := textReply store "unbind-key -n x"
    let command := "list-keys -T root"
    (observe (textReply removed.store command),
      observe (textReply (withCommandClient removed.store) command)) =
      (errorText "table root doesn't exist", lines []) := by decide +kernel

def rejectedPaneBytes (reply : Observation) : Option Bytes := do
  let .ok [] pane false := reply | none
  let chunks ← pane.mapM fun input =>
    match input with
    | .text text => some text
    | .key key =>
      if acceptsStandardKey key then none
      else some (if (key &&& UInt64.ofNat Options.KeyCode.metaBit) == 0 then [] else [27])
  return chunks.flatten

example :
    (rejectedPaneBytes (check [] "send-keys C-#"), rejectedPaneBytes (check [] "send-keys M-C-#")) =
      (some [67, 45, 35], some [27, 77, 45, 67, 45, 35]) := by decide +kernel

def noteAndRepeat (store : Store) (name : String) (key : Key) : Option (Option Bytes × Bool × Bytes) :=
  (findBinding store (bytes name) key).map (fun binding =>
    (binding.note, binding.repeats, printEscaped table binding.commands))

example : noteAndRepeat (prepare ["bind -n -T other x display-message hi"]) "other" 120 =
    some (none, false, bytes "display-message hi") ∧
    (lookup (bytes "root") (prepare ["bind -n -T other x display-message hi"]).tables).isNone =
      true := by decide +kernel

example : noteAndRepeat (prepare ["bind -N old -r -T T x display-message hi",
    "bind -T T x display-message bye"]) "T" 120 =
    some (none, false, bytes "display-message bye") := by decide +kernel

example : noteAndRepeat (prepare ["bind -N old -r -T T x display-message hi",
    "bind -N '' -T T x"]) "T" 120 = some (some [], true, bytes "display-message hi") := by decide +kernel

example : check ["bind -T fresh -N n X"] "lsk -T fresh" = lines [] := by decide +kernel

example : check [] "bind -T T None { display-message }" = errorText "unknown key: None" := by decide +kernel

example : check ["bind -T T x { display-message }"] "lsk -T T None" = errorText "unknown key: None" := by decide +kernel

example : check [] "lsk -O bogus 'not-a-key'" = errorText "invalid key: not-a-key" := by decide +kernel

example : check ["bind -T T x { display-message a; display-message b }"] "lsk -T T x" = lines ["bind-key  -T T x display-message a \\; display-message b"] := by decide +kernel

example : check ["bind -T T x display-message 'a;b'"] "lsk -T T x" = lines ["bind-key  -T T x display-message \"a;b\""] := by decide +kernel

example : check ["bind -T T x display-message 'a;' display-message b"] "lsk -T T x" = lines ["bind-key  -T T x display-message a \\; display-message b"] := by decide +kernel

example : check ["bind -T T '#' { display-message }", "bind -r -T T Up { display-message }"] "lsk -T T" = lines ["bind-key    -T T \\# display-message", "bind-key -r -T T Up display-message"] := by decide +kernel

example : check ["bind -T T '#' { display-message }", "bind -r -T T Up { display-message }"] "lsk -1 -T T" = lines ["bind-key  -T T \\# display-message"] := by decide +kernel

example : check ["bind -T T x { display-message }", "bind -T T F10 { display-message }"] "lsk -T T" = lines ["bind-key  -T T x   display-message", "bind-key  -T T F10 display-message"] := by decide +kernel

example : check ["bind -T 'two words' ';' { display-message }"] "lsk -T 'two words'" = lines ["bind-key  -T two words \\; display-message"] := by decide +kernel

example : check ["bind -N 0 -T T x { display-message }"] "lsk -N -P '' -T T" = lines [" x display-message"] := by decide +kernel

example : check ["bind -n -N tip z { display-message }"] "lsk -N -T root z" = lines ["C-b z tip"] := by decide +kernel

example : check ["bind -T T x { display-message }"] "lsk -N -T T x" = errorText "unknown key: x" := by decide +kernel

example : check ["bind -T T x { display-message }"] "lsk -Na -T T x" = lines ["C-b x display-message"] := by decide +kernel

example : check ["bind -T T x { display-message }"] "lsk -F '' -T T" = lines [] := by decide +kernel

example : check ["bind -T A z { display-message }", "bind -T B a { display-message }"] "lsk -r -F '#{key_table}/#{key_string}'" = lines ["A/z", "B/a"] := by decide +kernel

example : check ["bind -T A z { display-message }", "bind -T B a { display-message }"] "lsk -O key -F '#{key_table}/#{key_string}'" = lines ["B/a", "A/z"] := by decide +kernel

example : check ["bind -N note z { display-message }", "bind -n -N note a { display-message }"] "lsk -N -O key -F '#{key_table}/#{key_string}'" = lines ["prefix/z", "root/a"] := by decide +kernel

example : check [] "unbind -aq x" = .error none := by decide +kernel

example : check [] "unbind x" = lines [] := by decide +kernel

example : check [] "unbind -T prefix x" = errorText "table prefix doesn't exist" := by decide +kernel

example :
    let store := snapshot (prepare ["bind -T T x { display-message }"])
    let removed := key_bindings_remove store (bytes "T") 120
    let reset := key_bindings_reset_table (key_bindings_reset removed (bytes "T") 120) (bytes "T")
    (findBinding reset (bytes "T") 120).isNone = true ∧
      ((lookup (bytes "T") reset.tables).bind (fun current => lookup 120 current.defaults)).isSome =
        true := by decide +kernel

example : check ["bind -T T Up { display-message }"] "lsk -T T up" = lines ["bind-key  -T T Up display-message"] := by decide +kernel

example : check [] "send Up typo None" = inputs (.key 0x0400020000001b :: asciiInputs "typoNone") := by decide +kernel

example : check [] "send -l Up" = inputs (asciiInputs "Up") := by decide +kernel

example : check [] "send -lH 00 0x41 G1 ff ' +f' 'f ' -1" = inputs [.key 0x01000000000000, .key 0x01000000000041, .key 0x010000000000ff, .key 0x0100000000000f] := by decide +kernel

example : check [] "send -N2 A B" = inputs [.key 65, .key 66, .key 65, .key 66] := by decide +kernel

example : check [] "send -N0 -R A" = errorText "repeat count too small" := by decide +kernel

example : check [] "send -N 4294967296 A" = errorText "repeat count too large" := by decide +kernel

example : check [] "send -F '#{pane_id}'" = inputs (asciiInputs "#{pane_id}") := by decide +kernel

example : check [] "send-prefix -2" = inputs [.key noneKey] := by decide +kernel

example : check [] "send MouseDown1Pane" = inputs (asciiInputs "MouseDown1Pane") := by decide +kernel

example : check ["bind z { display-message }"] "lsk -N" = .outside := by decide +kernel

end Tmuxspec.Server.Keys
