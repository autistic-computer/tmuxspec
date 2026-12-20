import Tmuxspec.Options.Tree

namespace Tmuxspec.Options

open Tmuxspec.Parse (bytes)

theorem get_local_first (c : Catalog) (w : World) (node : Node) (name : Bytes) (entry : Entry)
    (localEntry : options_get_only c w node name = some (node, entry)) :
    get c w node name = some (node, entry) := by
  simp [get, chain, localEntry]

private theorem findSome_of_member {α β : Type} (f : α → Option β) (nodes : List α)
    (node : α) (member : node ∈ nodes) (hit : (f node).isSome = true) :
    (nodes.findSome? f).isSome = true := by
  induction nodes with
  | nil => simp at member
  | cons head rest ih =>
    cases found : f head with
    | some value => simp [List.findSome?, found]
    | none =>
      rcases List.mem_cons.mp member with rfl | later
      · simp [found] at hit
      · simpa [List.findSome?, found] using ih later

theorem get_total (c : Catalog) (w : World) (node root : Node) (name : Bytes)
    (ancestor : root ∈ chain w node) (held : (options_get_only c w root name).isSome = true) :
    (get c w node name).isSome = true :=
  findSome_of_member _ _ _ ancestor held

theorem get_from_parent (c : Catalog) (w : World) (node : Node) (name : Bytes) :
    get c w node name = (options_get_only c w node name).orElse
      (fun _ => (parent w node).bind fun p => get c w p name) := by
  change (node :: (parent w node).toList.flatMap (fun p => p :: (parent w p).toList)).findSome?
    (fun owner => options_get_only c w owner name) = _
  simp only [List.findSome?_cons]
  cases options_get_only c w node name with
  | some _ => rfl
  | none =>
    cases node <;> simp [parent, get, chain]
    case pane id =>
      cases paneRecord w id with
      | none => rfl
      | some _ => simp

private theorem findEdited {α : Type} (items : List α) (test : α → Bool) (edit : α → α)
    (preserve : ∀ item, test (edit item) = test item) :
    (items.map fun item => if test item then edit item else item).find? test =
      (items.find? test).map edit := by
  induction items with
  | nil => rfl
  | cons item rest ih =>
    simp only [List.map_cons, List.find?_cons]
    cases hit : test item <;> simp [hit, preserve, ih]

private theorem nodeTree_modify_self (w : World) (node : Node) (f : Tree → Tree) :
    nodeTree (modifyTree w node f) node = (nodeTree w node).map f := by
  cases node <;> simp only [modifyTree, nodeTree, Option.map_some]
  case session id =>
    rw [findEdited w.sessions (·.1 == id) (fun pair => (pair.1, f pair.2)) (by intro; rfl)]
    cases w.sessions.find? (·.1 == id) <;> rfl
  case window id =>
    rw [findEdited w.windows (·.1 == id) (fun pair => (pair.1, f pair.2)) (by intro; rfl)]
    cases w.windows.find? (·.1 == id) <;> rfl
  case pane id =>
    simp only [paneRecord]
    rw [findEdited w.panes (·.id == id) (fun pane => { pane with tree := f pane.tree }) (by intro; rfl)]
    cases w.panes.find? (·.id == id) <;> rfl

theorem get_after_remove (c : Catalog) (w : World) (node p : Node) (stored name : Bytes)
    (edge : parent w node = some p) :
    get c (options_remove w node stored) node name =
      ((lookupEntries c name ((options_entries w node).filter (·.name != stored))).map
        (node, ·)).orElse (fun _ => get c w p name) := by
  have localResult : options_get_only c (options_remove w node stored) node name =
      (lookupEntries c name ((options_entries w node).filter (·.name != stored))).map
        (node, ·) := by
    unfold options_get_only options_entries options_remove
    rw [nodeTree_modify_self]
    cases nodeTree w node <;> rfl
  have inherited : ((parent (options_remove w node stored) node).bind fun p =>
      get c (options_remove w node stored) p name) = get c w p name := by
    cases node with
    | server | globalSession | globalWindow => simp [parent] at edge
    | session id =>
      simp [parent] at edge
      subst p
      rfl
    | window id =>
      simp [parent] at edge
      subst p
      rfl
    | pane id =>
      have update : paneRecord (options_remove w (.pane id) stored) id =
          (paneRecord w id).map (fun pane => { pane with
            tree := ⟨pane.tree.entries.filter (·.name != stored)⟩ }) := by
        unfold options_remove modifyTree paneRecord
        exact findEdited w.panes (·.id == id) _ (by intro; rfl)
      cases found : paneRecord w id with
      | none => simp [parent, found] at edge
      | some pane =>
        simp [parent, found] at edge
        subst p
        simp only [parent, update, found, Option.map_some, Option.bind_some]
        rfl
  rw [get_from_parent, localResult, inherited]

theorem remove_then_get (c : Catalog) (w : World) (node p : Node) (stored name : Bytes)
    (edge : parent w node = some p)
    (cleared : lookupEntries c name ((options_entries w node).filter (·.name != stored)) = none) :
    get c (options_remove w node stored) node name = get c w p name := by
  rw [get_after_remove c w node p stored name edge, cleared]
  rfl

theorem remove_canonical_then_get (c : Catalog) (w : World) (node p : Node) (name : Bytes)
    (edge : parent w node = some p) (canonical : options_map_name c name = name) :
    get c (options_remove w node name) node name = get c w p name := by
  apply remove_then_get c w node p name name edge
  have absent : ((options_entries w node).filter (·.name != name)).find?
      (·.name == name) = none := by
    apply List.find?_eq_none.mpr
    intro entry member
    simpa using (List.mem_filter.mp member).2
  simp [lookupEntries, canonical, absent]

private theorem parse_unbracketed (input : Bytes) (noBracket : (91 : UInt8) ∉ input) :
    options_parse input = if input = [] then none else some (input, none) := by
  have halves : input.takeWhile (· != 91) = input ∧ input.dropWhile (· != 91) = [] := by
    induction input with
    | nil => simp
    | cons head tail ih =>
      have h : head ≠ 91 := fun eq => noBracket (eq ▸ List.mem_cons_self)
      have t : (91 : UInt8) ∉ tail := fun mem => noBracket (List.mem_cons_of_mem _ mem)
      obtain ⟨take, drop⟩ := ih t
      have notBracket : (head != (91 : UInt8)) = true := by simpa using h
      simp [List.takeWhile, List.dropWhile, notBracket, take, drop]
  cases input <;> simp [options_parse, halves.1, halves.2]

theorem match_spec (c : Catalog) (input : Bytes) (noBracket : (91 : UInt8) ∉ input) :
    let name := options_map_name c input
    let candidates := prefixRows name c.rows.toList
    let actual := options_match c input
    (actual = .error .invalid ↔ input = []) ∧
    (input.head? = some 64 → ∀ out, actual = .ok (out, none) ↔ out = input) ∧
    (input ≠ [] → input.head? ≠ some 64 →
      (∀ out, actual = .ok (out, none) ↔
        (out = name ∧ ∃ row ∈ candidates.take 2, row.name = name) ∨
        (∃ row, candidates = [row] ∧ row.name ≠ name ∧ out = row.name)) ∧
      (actual = .error .ambiguous ↔
        ∃ first second rest, candidates = first :: second :: rest ∧
          first.name ≠ name ∧ second.name ≠ name) ∧
      (actual = .error .unknown ↔ candidates = [])) := by
  dsimp
  have parsed := parse_unbracketed input noBracket
  by_cases empty : input = []
  · subst input
    rw [show options_match c [] = .error .invalid from rfl]
    simp
  have parsed : options_parse input = some (input, none) := by simpa [empty] using parsed
  by_cases user : input.head? = some 64
  · have actual : options_match c input = .ok (input, none) := by
      unfold options_match
      rw [parsed]
      simp only [isUser, beq_iff_eq, user, ite_true]
      rfl
    rw [actual]
    simp [user, empty]
    intro out
    exact eq_comm
  have actual : options_match c input =
      (matchRows (options_map_name c input) c.rows.toList).map (·, none) := by
    unfold options_match
    rw [parsed]
    simp only [isUser, beq_iff_eq, user, ite_false]
    cases matchRows (options_map_name c input) c.rows.toList <;> rfl
  rw [actual]
  unfold matchRows
  cases prefixRows (options_map_name c input) c.rows.toList with
  | nil => simp [Except.map, user, empty]
  | cons first remaining =>
    cases remaining with
    | nil =>
      by_cases firstExact : first.name = options_map_name c input
      · simp [Except.map, user, empty, firstExact, eq_comm]
      · simp [Except.map, user, empty, firstExact, eq_comm]
    | cons second rest =>
      by_cases firstExact : first.name = options_map_name c input <;>
        by_cases secondExact : second.name = options_map_name c input <;>
        simp [Except.map, user, empty, firstExact, secondExact, eq_comm] <;> grind

private def row (name : String) (type : OptType) : Row :=
  ⟨bytes name, type, false, false, false, false, false, false, false, false,
    0, 0, [], some [], 0, none, none, none, none⟩

private def sample : Catalog :=
  ⟨#[
    { row "buffer-limit" .number with
      server := true, minimum := 1, maximum := 2147483647,
      defaultNum := 50 },
    { row "command-alias" .string with
      server := true, isArray := true,
      defaultStr := some (bytes "ls=list-sessions"), separator := some [44] },
    { row "user-keys" .string with server := true, isArray := true, separator := some [44] },
    { row "default-size" .string with
      session := true, defaultStr := some (bytes "80x24"),
      pattern := some (bytes "[0-9]*x[0-9]*") },
    { row "mouse" .flag with session := true },
    { row "prefix" .key with session := true, defaultNum := 2 },
    { row "status" .choice with
      session := true,
      choices := ["off", "on", "2", "3", "4", "5"].map bytes, defaultNum := 1 },
    { row "status-bg" .colour with session := true, defaultNum := 2 },
    { row "pane-colours" .colour with
      window := true, pane := true, isArray := true,
      defaultStr := some (bytes "red") },
    { row "after-new-window" .command with
      session := true, isArray := true, isHook := true,
      separator := some [] }
  ], [(bytes "pane-colors", bytes "pane-colours")]⟩

private def converters : Convert where
  colourFromString := fun text =>
    if text == bytes "red" then some 1
    else if text == bytes "blue" then some 4
    else if text == bytes "green" then some 2
    else none
  colourToString := fun n => if n == 1 then bytes "red" else bytes "blue"
  keyFromString := fun text => if text == [32] then some 32 else none
  keyToString := fun n => if n == 32 then bytes "Space" else bytes "C-b"
  styleValid := fun _ => true
  fnmatch := fun _ text => text != bytes "x24"
  shellValid := fun text => text.head? == some 47
  expand := id
  parseCommand := fun aliases text =>
    if text == bytes "zzzz-no-command" then .error (bytes "unknown command: zzzz-no-command")
    else if text == bytes "ls" && aliases.contains (bytes "ls=list-sessions") then
      .ok (bytes "list-sessions")
    else .ok text

private def start : World :=
  initial converters sample ⟨bytes "/bin/sh", none⟩

private def entryAt (w : World) (node : Node) (name : String) : Entry :=
  ((get sample w node (bytes name)).map Prod.snd).getD ⟨bytes name, .array []⟩

private def write (w : World) (node : Node) (name : String) (value : Option String)
    (append := false) : World × Option Bytes :=
  options_from_string converters sample w node (options_search sample (bytes name)) (bytes name)
    (value.map bytes) append

private def item (entry : Entry) (key : String) (value : Option String) (append := false) :
    Except Bytes Entry :=
  options_array_set converters sample start entry (bytes key) (value.map bytes) append

local instance [DecidableEq ε] [DecidableEq α] : DecidableEq (Except ε α)
  | .ok a, .ok b => decidable_of_iff (a = b) (by simp)
  | .error a, .error b => decidable_of_iff (a = b) (by simp)
  | .ok _, .error _ | .error _, .ok _ => isFalse (by simp)

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

example : options_match sample (bytes "status") = .ok (bytes "status", none) := by decide +kernel

example : options_match sample (bytes "buf") = .ok (bytes "buffer-limit", none) := by decide +kernel

example : options_match sample (bytes "statu[x]") = .error .ambiguous := by decide +kernel

example : options_match sample (bytes "pane-colors[0002]") =
    .ok (bytes "pane-colours", some (.index 2)) := by decide +kernel

example : options_match sample (bytes "pane-color") = .error .unknown := by decide +kernel

example : options_match_get sample start .server (bytes "@absent[9]") false = .ok none := by decide +kernel

example : options_parse (bytes "x[a[b]") = some (bytes "x", some (.text (bytes "a[b"))) := by decide +kernel

example : options_parse (bytes "x[4294967295]") = some (bytes "x", some (.index 4294967295)) :=
  by decide +kernel

example : options_parse (bytes "x[4294967296]") = none := by decide +kernel

example : options_parse (bytes "x[4294967296a]") =
    some (bytes "x", some (.text (bytes "4294967296a"))) := by decide +kernel

example : (write start .server "buffer-limit" (some " +1")).2 = none ∧
    options_get_number sample (write start .server "buffer-limit" (some " +1")).1
      .server (bytes "buffer-limit") = .ok 1 := by decide +kernel

example : (write start .server "buffer-limit" (some "2147483648")).2 =
    some (bytes "value is too large: 2147483648") := by decide +kernel

example : (write start .server "buffer-limit" (some "1 ")).2 =
    some (bytes "value is invalid: 1 ") := by decide +kernel

example : options_get_number sample (write start .globalSession "prefix" (some " ") true).1
    .globalSession (bytes "prefix") = .ok 32 := by decide +kernel

example :
    let w := (write start .globalSession "mouse" (some "YeS") true).1
    let result := write (addSession w 0) (.session 0) "mouse" none
    result.2 = none ∧ options_get_only sample result.1 (.session 0) (bytes "mouse") =
      some (.session 0, ⟨bytes "mouse", .scalar (.number 0)⟩) := by decide +kernel

example :
    let w := (write start .globalSession "status" (some "3")).1
    let result := write (addSession w 0) (.session 0) "status" none
    result.2 = none ∧ options_get_only sample result.1 (.session 0) (bytes "status") =
      some (.session 0, ⟨bytes "status", .scalar (.number 3)⟩) := by decide +kernel

example :
    let result := write (addSession start 0) (.session 0) "default-size" (some "x24")
    result.2 = some (bytes "value is invalid: x24") ∧
      options_get_only sample result.1 (.session 0) (bytes "default-size") =
        some (.session 0, ⟨bytes "default-size", .scalar (.string (bytes "80x24"))⟩) := by decide +kernel

example :
    let e := entryAt start .server "user-keys"
    (do let e ← item e "07" (some "a")
        let e ← item e "7" (some ",b") true
        pure (options_array_items e)) =
      .ok [(.index 7, .string (bytes "a,b"))] := by decide +kernel

example :
    let e := entryAt start .server "user-keys"
    let indexed : Except Bytes Entry := ["20", "02", "10", "A", "a", "-1"].foldl
      (fun result key => result.bind fun e => item e key (some "x")) (.ok e)
    indexed.map (fun e => (options_array_items e).map (keyBytes ∘ Prod.fst)) =
      .ok (["2", "10", "20", "-1", "A", "a"].map bytes) := by decide +kernel

example : item (entryAt start .server "user-keys") "4294967296" none =
    .error (bytes "bad array key: 4294967296") := by decide +kernel

example :
    let e := options_array_clear (entryAt start .globalWindow "pane-colours")
    let (e, error) := options_array_assign converters sample start e (bytes "red,colour256,blue")
    error = some (bytes "bad colour: colour256") ∧
      options_array_items e = [(.index 0, .number 1)] := by decide +kernel

example :
    let e := entryAt start .globalSession "after-new-window"
    (do let e ← item e "2" (some "list-sessions")
        let e ← item e "2" (some "list-windows") true
        pure (options_array_items e)) =
      .ok [(.index 2, .command (bytes "list-windows"))] := by decide +kernel

example :
    let w := addPane (addWindow start 1) 2 1
    let w := (options_search sample (bytes "pane-colours")).elim w (options_empty sample w (.pane 2))
    options_get_only sample w (.pane 2) (bytes "pane-colours") =
        some (.pane 2, ⟨bytes "pane-colours", .array []⟩) ∧
      options_array_get (entryAt w (.pane 2) "pane-colours") (bytes "0") = none := by decide +kernel

example : options_scope_from_name sample { pane := true, global := true, targetText := some [120] }
    {} (bytes "pane-colours") = .error (some (bytes "no such pane: x")) := by decide +kernel

example :
    let w := (write start .server "buffer-limit" (some "9")).1
    let result := options_remove_or_default converters sample w
      (.server, entryAt w .server "buffer-limit") none
    (result.bind fun w => options_get_number sample w .server (bytes "buffer-limit")) =
      .ok 50 := by decide +kernel

end Tmuxspec.Options
