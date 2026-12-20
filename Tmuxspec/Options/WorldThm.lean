import Tmuxspec.Options.MatchThm
import Tmuxspec.Options.SetShowThm

namespace Tmuxspec.Options

open Command
open Tmuxspec.Parse (bytes)

option_helpers Tmuxspec.Options.Tree insertBy
option_helpers Tmuxspec.Options.TotalThm lookup_only_origin

inductive ExtendedReachable (cat : Catalog) (startup : Startup) : World → Prop
  | initial (cv : Convert) : ExtendedReachable cat startup (Options.initial cv cat startup)
  | session {w} (prev : ExtendedReachable cat startup w) (id : Nat) :
      ExtendedReachable cat startup (addSession w id)
  | window {w} (prev : ExtendedReachable cat startup w) (id : Nat) :
      ExtendedReachable cat startup (addWindow w id)
  | pane {w} (prev : ExtendedReachable cat startup w) (id window : Nat) :
      ExtendedReachable cat startup (addPane w id window)
  | freeSession {w} (prev : ExtendedReachable cat startup w) (id : Nat) :
      ExtendedReachable cat startup (options_free w (.session id))
  | freeWindow {w} (prev : ExtendedReachable cat startup w) (id : Nat) :
      ExtendedReachable cat startup (options_free w (.window id))
  | freePane {w} (prev : ExtendedReachable cat startup w) (id : Nat) :
      ExtendedReachable cat startup (options_free w (.pane id))
  | movePane {w} (prev : ExtendedReachable cat startup w) (id window : Nat) :
      ExtendedReachable cat startup (reparentPane w id window)
  | command {w out} (prev : ExtendedReachable cat startup w) (cv : Convert) (target : Target)
      (cmd : Tmuxspec.Parse.Cmd) (ran : run cv cat w target cmd = some out) :
      ExtendedReachable cat startup out.world

theorem Reachable.extended {cv : Convert} {cat : Catalog} {startup : Startup} {w : World}
    (reachable : Reachable cv cat startup w) : ExtendedReachable cat startup w := by
  induction reachable with
  | initial => exact .initial cv
  | session _ id ih => exact .session ih id
  | window _ id ih => exact .window ih id
  | pane _ id window ih => exact .pane ih id window
  | command _ target cmd ran ih => exact .command ih cv target cmd ran

theorem complete_same_roots {cat : Catalog} {w next : World} (complete : Complete cat w)
    (server : next.server = w.server) (sessions : next.globalSession = w.globalSession)
    (windows : next.globalWindow = w.globalWindow) : Complete cat next := by
  intro row member node bit
  have h := complete row member node bit
  cases node <;> try exact False.elim (Bool.noConfusion bit)
  all_goals simpa only [HoldsName, options_entries, nodeTree, Option.map_some, Option.getD_some,
    server, sessions, windows] using h

theorem extended_complete {cat : Catalog} {startup : Startup} {w : World}
    (fixed : FixedRowNames cat) (builtins : BuiltinRowNames cat)
    (reachable : ExtendedReachable cat startup w) : Complete cat w := by
  induction reachable with
  | initial cv => exact initial_complete cv cat startup fixed
  | session _ id ih => exact (add_complete ih id 0).1
  | window _ id ih => exact (add_complete ih id 0).2.1
  | pane _ id window ih => exact (add_complete ih id window).2.2
  | freeSession _ _ ih => exact complete_same_roots ih rfl rfl rfl
  | freeWindow _ _ ih => exact complete_same_roots ih rfl rfl rfl
  | freePane _ _ ih => exact complete_same_roots ih rfl rfl rfl
  | movePane _ _ _ ih => exact complete_same_roots ih rfl rfl rfl
  | command _ _ _ _ ran ih => exact run_complete builtins ih ran

theorem scoped_lookup {cat : Catalog} {w : World} {row : Row} {node : Node}
    (total : LookupTotal cat w) (member : row ∈ cat.rows.toList)
    (scope : rowInScope row node = true) (present : (nodeTree w node).isSome = true)
    (paneWindow : row.pane = true → row.window = true) :
    (get cat w node row.name).isSome = true := by
  obtain ⟨server, session, window⟩ := total row member
  cases node with
  | server => exact server scope
  | globalSession => exact (session scope).1
  | globalWindow => exact (window scope).1
  | session id => exact (session scope).2 id
  | window id => exact (window scope).2.1 id
  | pane id => exact (window (paneWindow scope)).2.2 id present

theorem printEntry_valueOnly_empty (cv : Convert) (cat : Catalog) (entry : Entry) (inherited : Bool) :
    printEntry cv cat true entry none inherited = [] ↔
      options_is_array cat entry = true ∧ options_array_items entry = [] := by
  cases isArray : options_is_array cat entry <;>
    cases items : options_array_items entry <;> simp [printEntry, isArray, items]

set_option maxRecDepth 16384 in
theorem catalog_pane_window {row : Row} (member : row ∈ catalog.rows.toList)
    (pane : row.pane = true) : row.window = true := by
  have checked : catalog.rows.toList.all (fun r => !r.pane || r.window) = true := by decide +kernel
  simpa [pane] using List.all_eq_true.mp checked row member

theorem show_option_total {cv : Convert} {w : World} {startup : Startup} {target : Target}
    {cmd : Tmuxspec.Parse.Cmd} {row : Row} {node : Node} {raw : Bytes}
    (reachable : ExtendedReachable catalog startup w)
    (member : row ∈ catalog.rows.toList) (present : (nodeTree w node).isSome = true)
    (scope : rowInScope row node = true)
    (resolvedScope : options_scope_from_name catalog (scopeFlags cmd) target row.name = .ok node)
    (args : positionals cmd = [raw]) (expanded : cv.expand raw = row.name)
    (valueOnly : has cmd 'v' = true)
    (format : (has cmd 'F' || (entryName cmd == bytes "show-hooks" && has cmd 'B')) = false)
    (inherit : has cmd 'A' = true ∨ (options_get_only catalog w node row.name).isSome = true) :
    ∃ entry inherited,
      picked catalog w node row.name (has cmd 'A') = some (entry, inherited) ∧
      (showOptions cv catalog w target cmd).error = none ∧
      ((showOptions cv catalog w target cmd).lines = [] ↔
        options_is_array catalog entry = true ∧ options_array_items entry = []) := by
  have available := scoped_lookup (lookup_total (extended_complete catalog_fixed_names catalog_builtin_names reachable))
    member scope present (catalog_pane_window member)
  have resolved : resolve catalog cmd target (cv.expand raw) = .ok (node, row.name, none) := by
    simp [resolve, expanded, (catalog_matches_row row member).1, resolvedScope, Except.mapError,
      bind, Except.bind, pure, Except.pure]
  have chosen : (picked catalog w node row.name (has cmd 'A')).isSome = true := by
    unfold picked
    cases localEntry : options_get_only catalog w node row.name with
    | some loc => rfl
    | none =>
      have inherited : has cmd 'A' = true := by simpa [localEntry] using inherit
      cases get catalog w node row.name <;> simp_all
  cases pick : picked catalog w node row.name (has cmd 'A') with
  | none => simp [pick] at chosen
  | some loc =>
    obtain ⟨entry, inherited⟩ := loc
    exact ⟨entry, inherited, rfl, by
      simp [showOptions, showLines, args, format, resolved, showNamed, pick, valueOnly,
        printEntry_valueOnly_empty]⟩

def AllTrees (p : Tree → Prop) (w : World) : Prop :=
  p w.server ∧ p w.globalSession ∧ p w.globalWindow ∧
    (∀ item ∈ w.sessions, p item.2) ∧ (∀ item ∈ w.windows, p item.2) ∧
    (∀ pane ∈ w.panes, p pane.tree)

theorem allTrees_modify {p : Tree → Prop} {w : World} (h : AllTrees p w) (node : Node)
    (f : Tree → Tree) (step : ∀ t, p t → p (f t)) : AllTrees p (modifyTree w node f) := by
  rcases h with ⟨s, gs, gw, ss, ws, ps⟩
  cases node with
  | server => exact ⟨step _ s, gs, gw, ss, ws, ps⟩
  | globalSession => exact ⟨s, step _ gs, gw, ss, ws, ps⟩
  | globalWindow => exact ⟨s, gs, step _ gw, ss, ws, ps⟩
  | session id =>
    refine ⟨s, gs, gw, ?_, ws, ps⟩
    intro item member
    obtain ⟨before, mem, rfl⟩ := List.mem_map.mp member
    split
    · exact step _ (ss before mem)
    · exact ss before mem
  | window id =>
    refine ⟨s, gs, gw, ss, ?_, ps⟩
    intro item member
    obtain ⟨before, mem, rfl⟩ := List.mem_map.mp member
    split
    · exact step _ (ws before mem)
    · exact ws before mem
  | pane id =>
    refine ⟨s, gs, gw, ss, ws, ?_⟩
    intro item member
    obtain ⟨before, mem, rfl⟩ := List.mem_map.mp member
    split
    · exact step _ (ps before mem)
    · exact ps before mem

theorem allTrees_node {p : Tree → Prop} {w : World} (h : AllTrees p w) {node : Node} {tree : Tree}
    (found : nodeTree w node = some tree) : p tree := by
  rcases h with ⟨s, gs, gw, ss, ws, ps⟩
  cases node with
  | server => exact (Option.some.inj found) ▸ s
  | globalSession => exact (Option.some.inj found) ▸ gs
  | globalWindow => exact (Option.some.inj found) ▸ gw
  | session id =>
    cases hit : w.sessions.find? (·.1 == id) with
    | none => simp [nodeTree, hit] at found
    | some before =>
      have same : before.2 = tree := by simpa [nodeTree, hit] using found
      exact same ▸ ss before (List.mem_of_find?_eq_some hit)
  | window id =>
    cases hit : w.windows.find? (·.1 == id) with
    | none => simp [nodeTree, hit] at found
    | some before =>
      have same : before.2 = tree := by simpa [nodeTree, hit] using found
      exact same ▸ ws before (List.mem_of_find?_eq_some hit)
  | pane id =>
    cases hit : w.panes.find? (·.id == id) with
    | none => simp [nodeTree, paneRecord, hit] at found
    | some before =>
      have same : before.tree = tree := by simpa [nodeTree, paneRecord, hit] using found
      exact same ▸ ps before (List.mem_of_find?_eq_some hit)

theorem lookup_entries_member {cat : Catalog} {name : Bytes} {entries : List Entry} {entry : Entry}
    (found : lookupEntries cat name entries = some entry) : entry ∈ entries := by
  unfold lookupEntries at found
  cases h : entries.find? (·.name == name) with
  | some e =>
    have same : e = entry := by simpa [h] using found
    exact same ▸ List.mem_of_find?_eq_some h
  | none => exact List.mem_of_find?_eq_some (by simpa [h] using found)

theorem local_entry_member {cat : Catalog} {w : World} {node owner : Node} {name : Bytes} {entry : Entry}
    (found : options_get_only cat w node name = some (owner, entry)) :
    entry ∈ options_entries w node := by
  unfold options_get_only at found
  cases hit : lookupEntries cat name (options_entries w node) with
  | none => simp [hit] at found
  | some e =>
    have same : e = entry := by simpa [hit] using (congrArg (fun o => o.map Prod.snd) found)
    exact same ▸ lookup_entries_member hit

theorem get_entry_mem {cat : Catalog} {w : World} {node owner : Node} {name : Bytes} {entry : Entry}
    (found : get cat w node name = some (owner, entry)) :
    ∃ n, options_get_only cat w n name = some (owner, entry) := by
  unfold get at found
  generalize chain w node = nodes at found
  induction nodes with
  | nil => cases found
  | cons hd tl ih =>
    simp only [List.findSome?_cons] at found
    cases localEntry : options_get_only cat w hd name with
    | none => exact ih (by simpa [localEntry] using found)
    | some located =>
      exact ⟨hd, by simpa [localEntry] using found⟩

theorem insertBy_member {α : Type} {cmp : α → α → Ordering} {item entry : α}
    {entries : List α} (mem : item ∈ insertBy cmp entry entries) : item = entry ∨ item ∈ entries := by
  induction entries with
  | nil => simpa [insertBy] using mem
  | cons hd tl ih =>
    cases h : cmp entry hd with
    | lt =>
      rw [insertBy, h] at mem
      exact List.mem_cons.mp mem
    | eq =>
      rw [insertBy, h] at mem
      exact (List.mem_cons.mp mem).imp_right (List.mem_cons_of_mem _)
    | gt =>
      rw [insertBy, h] at mem
      rcases List.mem_cons.mp mem with rfl | rest
      · exact .inr List.mem_cons_self
      · exact (ih rest).imp_right (List.mem_cons_of_mem _)

theorem table_row_member {cat : Catalog} {entry : Entry} {row : Row}
    (found : options_table_entry cat entry = some row) :
    row ∈ cat.rows.toList ∧ row.name = entry.name := by
  unfold options_table_entry at found
  split at found
  · cases found
  · unfold options_search at found
    exact ⟨List.mem_of_find?_eq_some found, by simpa using List.find?_some found⟩

theorem allTrees_add {p : Tree → Prop} {w : World} (h : AllTrees p w) (empty : p ⟨[]⟩)
    (id window : Nat) :
    AllTrees p (addSession w id) ∧ AllTrees p (addWindow w id) ∧ AllTrees p (addPane w id window) := by
  rcases h with ⟨s, gs, gw, ss, ws, ps⟩
  refine ⟨?_, ?_, ?_⟩
  · unfold addSession
    split
    · exact ⟨s, gs, gw, ss, ws, ps⟩
    · exact ⟨s, gs, gw, fun e mem => (List.mem_cons.mp mem).elim (fun eq => eq ▸ empty) (ss e), ws, ps⟩
  · unfold addWindow
    split
    · exact ⟨s, gs, gw, ss, ws, ps⟩
    · exact ⟨s, gs, gw, ss, fun e mem => (List.mem_cons.mp mem).elim (fun eq => eq ▸ empty) (ws e), ps⟩
  · unfold addPane
    split
    · exact ⟨s, gs, gw, ss, ws, ps⟩
    · exact ⟨s, gs, gw, ss, ws, fun e mem => (List.mem_cons.mp mem).elim (fun eq => eq ▸ empty) (ps e)⟩

theorem allTrees_free {p : Tree → Prop} {w : World} (h : AllTrees p w) (id : Nat) :
    AllTrees p (options_free w (.session id)) ∧
      AllTrees p (options_free w (.window id)) ∧ AllTrees p (options_free w (.pane id)) := by
  rcases h with ⟨s, gs, gw, ss, ws, ps⟩
  exact ⟨⟨s, gs, gw, fun e mem => ss e (List.mem_filter.mp mem).1, ws, ps⟩,
    ⟨s, gs, gw, ss, fun e mem => ws e (List.mem_filter.mp mem).1, ps⟩,
    ⟨s, gs, gw, ss, ws, fun e mem => ps e (List.mem_filter.mp mem).1⟩⟩

theorem allTrees_reparent {p : Tree → Prop} {w : World} (h : AllTrees p w) (id window : Nat) :
    AllTrees p (reparentPane w id window) := by
  rcases h with ⟨s, gs, gw, ss, ws, ps⟩
  refine ⟨s, gs, gw, ss, ws, ?_⟩
  intro pane mem
  obtain ⟨old, oldMem, rfl⟩ := List.mem_map.mp mem
  split <;> exact ps old oldMem

def ActionEntries (cat : Catalog) (w : World) : SetAction → Prop
  | .array node row localEntry _ _ _ =>
    row.isArray = true ∧ row ∈ cat.rows.toList ∧
      ∀ entry, localEntry = some entry → entry ∈ options_entries w node
  | .unset _ name localEntry _ =>
    ∀ owner entry, localEntry = some (owner, entry) → entry ∈ options_entries w owner
  | .scalar node name row _ _ =>
    name = row.name ∧ ∃ argument owner entry,
      get cat w node argument = some (owner, entry) ∧ options_table_entry cat entry = some row
  | _ => True

theorem setAt_entries {cat : Catalog} {w : World} {target : Target} {cmd : Tmuxspec.Parse.Cmd}
    {argument : Bytes} {value : Option Bytes} {action : SetAction}
    (plan : setAt cat w target cmd argument value = .ok (some action)) :
    ActionEntries cat w action := by
  cases resolved : resolve cat cmd target argument with
  | error error =>
    cases quiet : has cmd 'q' <;> simp [setAt, resolved, quiet, bind, Except.bind, pure, Except.pure] at plan
  | ok parsed =>
    obtain ⟨node, name, key⟩ := parsed
    have onUnset (panes : List Nat) :
        ActionEntries cat w (.unset panes name (options_get_only cat w node name) key) := by
      intro owner entry found
      have same := (lookup_only_origin found).1
      subst owner
      exact local_entry_member found
    simp only [setAt, resolved, bind, Except.bind, pure, Except.pure] at plan
    split at plan
    · cases plan
    split at plan
    · split at plan <;> cases plan
    split at plan
    · split at plan
      · cases tw : target.window <;> simp only [tw] at plan <;> cases plan
        exact onUnset _
      · cases plan
        exact onUnset []
    · split at plan
      · cases value <;> simp only [requireValue] at plan <;> cases plan
        trivial
      · split at plan
        · rename_i row effective
          have info : ∃ owner entry, get cat w node name = some (owner, entry) ∧
              options_table_entry cat entry = some row := by
            cases found : get cat w node name with
            | none => simp [found] at effective
            | some located =>
              obtain ⟨owner, entry⟩ := located
              exact ⟨owner, entry, rfl, by simpa [options_get, found] using effective⟩
          obtain ⟨owner, entry, found, table⟩ := info
          split at plan
          · rename_i array
            cases value <;> simp only [requireValue] at plan <;> cases plan
            refine ⟨by simpa [found, options_is_array, table] using array, (table_row_member table).1, ?_⟩
            intro e hit
            cases localEntry : options_get_only cat w node name with
            | none => simp [localEntry] at hit
            | some loc =>
              obtain ⟨owner, old⟩ := loc
              have same : old = e := by simpa [localEntry] using hit
              exact same ▸ local_entry_member localEntry
          · cases plan
            exact ⟨rfl, name, owner, entry, found, table⟩
        · cases plan

theorem setPlan_entries {cv : Convert} {cat : Catalog} {w : World} {target : Target}
    {cmd : Tmuxspec.Parse.Cmd} {action : SetAction}
    (plan : setPlan cv cat w target cmd = .ok (some action)) : ActionEntries cat w action := by
  unfold setPlan at plan
  dsimp only at plan
  split at plan
  · split at plan <;> try cases plan
    split at plan <;> cases plan
  · split at plan
    · cases plan
    · split at plan
      · split at plan
        · cases plan
        · exact setAt_entries plan
      · cases plan

theorem picked_effective_entry {cat : Catalog} {w : World} {node : Node} {name : Bytes}
    {inheritance inherited : Bool} {entry : Entry} (pickedEntry : picked cat w node name inheritance = some (entry, inherited)) :
    ∃ owner, get cat w node name = some (owner, entry) := by
  unfold picked at pickedEntry
  cases read : options_get_only cat w node name with
  | some located =>
    obtain ⟨owner, actual⟩ := located
    have same : actual = entry := by simpa [read] using (congrArg (fun (x : Option (Entry × Bool)) => x.map Prod.fst) pickedEntry)
    subst actual
    exact ⟨owner, by rw [get_from_parent, read]; rfl⟩
  | none =>
    cases inheritance
    · simp [read] at pickedEntry
    · cases fromParent : get cat w node name with
      | none => simp [read, fromParent] at pickedEntry
      | some located =>
        obtain ⟨owner, actual⟩ := located
        have same : actual = entry := by
          simpa [read, fromParent] using (congrArg (fun (x : Option (Entry × Bool)) => x.map Prod.fst) pickedEntry)
        exact ⟨owner, same ▸ rfl⟩

end Tmuxspec.Options
