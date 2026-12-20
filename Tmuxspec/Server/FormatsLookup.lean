import Tmuxspec.Server.Formats
import Tmuxspec.Server.BaseThm
import Tmuxspec.Options.Table

namespace Tmuxspec.Server.Formats

open Tmuxspec.Parse (bytes)

structure CatalogDisjoint (catalog : Options.Catalog) : Prop where
  nameSyntax : builtinNames.all (fun name =>
    let key := bytes name
    !key.isEmpty && !key.contains 91 && !Options.isUser key) = true
  rows : ∀ name ∈ builtinNames, ∀ row ∈ catalog.rows.toList, row.name ≠ bytes name
  renames : ∀ name ∈ builtinNames, Options.options_map_name catalog (bytes name) = bytes name

def unqualifiedBuiltins : List Bytes :=
  ["host", "pid", "uid", "user", "version"].map bytes

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
theorem catalog_no_builtin : CatalogDisjoint Options.catalog := by
  have names : (builtinNames.map bytes).all (fun key => !key.contains 45) = true := by decide +kernel
  have renamed : Options.catalog.renames.all (fun row => row.1.contains 45) = true := by decide +kernel
  have short : unqualifiedBuiltins = (builtinNames.map bytes).filter (fun key => !key.contains 95) := by
    decide +kernel
  have keys : Options.catalog.rows.toList.all
      (fun row => !row.name.contains 95 && !unqualifiedBuiltins.contains row.name) = true := by
    decide +kernel
  constructor
  · decide +kernel
  · intro name mem row rowMem eq
    have rule := List.all_eq_true.mp keys row rowMem
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at rule
    have matchName : bytes name ∈ builtinNames.map bytes := List.mem_map.mpr ⟨_, mem, rfl⟩
    have keyMem : row.name ∈ unqualifiedBuiltins := by
      rw [short]
      exact List.mem_filter.mpr ⟨eq.symm ▸ matchName, by rw [rule.1]; rfl⟩
    have present := List.contains_iff_mem.mpr keyMem
    rw [rule.2] at present
    contradiction
  · intro name mem
    have matchName : bytes name ∈ builtinNames.map bytes := List.mem_map.mpr ⟨_, mem, rfl⟩
    have nameRule := List.all_eq_true.mp names (bytes name) matchName
    have absent : Options.catalog.renames.find? (fun row => row.1 == bytes name) = none := by
      apply List.find?_eq_none.mpr
      intro row hr eq
      have rule := List.all_eq_true.mp renamed row hr
      rw [beq_iff_eq.mp eq] at rule
      rw [rule] at nameRule
      contradiction
    simp [Options.options_map_name, absent]

def OptionNamesValid (catalog : Options.Catalog) (options : Options.World) : Prop :=
  ∀ node entry, entry ∈ Options.options_entries options node →
    Options.isUser entry.name = true ∨ ∃ row ∈ catalog.rows.toList, row.name = entry.name

theorem findSome_none {α β : Type} (f : α → Option β) (xs : List α)
    (absent : ∀ x ∈ xs, f x = none) : xs.findSome? f = none := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp [List.findSome?, absent x (by simp), ih (fun y hy => absent y (by simp [hy]))]

theorem option_builtin_absent (ctx : Context) (st : State) (scope : Scope) (name : String)
    (member : name ∈ builtinNames) (disjoint : CatalogDisjoint ctx.catalog)
    (names : OptionNamesValid ctx.catalog st.options) :
    optionValue ctx st scope (bytes name) = none := by
  let key := bytes name
  have checks := List.all_eq_true.mp disjoint.nameSyntax name member
  change (!key.isEmpty && !key.contains 91 && !Options.isUser key) = true at checks
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at checks
  obtain ⟨⟨nonempty, bracket⟩, notUser⟩ := checks
  have rename : Options.options_map_name ctx.catalog key = key := disjoint.renames name member
  have takeAll (input : Bytes) (all : (91 : UInt8) ∉ input) :
      input.takeWhile (· != 91) = input := by
    induction input with
    | nil => rfl
    | cons x xs ih =>
      have ne : (x != (91 : UInt8)) = true := by
        apply bne_iff_ne.mpr
        intro eq
        apply all
        simp [eq]
      have tail : (91 : UInt8) ∉ xs := fun hx => all (List.mem_cons_of_mem _ hx)
      simp [List.takeWhile_cons, ne, ih tail]
  have parsed : Options.options_parse key = some (key, none) := by
    have take := takeAll key (by simpa using bracket)
    have drop : key.dropWhile (· != 91) = [] := by
      have eq : key.takeWhile (· != 91) ++ key.dropWhile (· != 91) = key :=
        List.takeWhile_append_dropWhile
      rw [take] at eq
      have lengths := congrArg List.length eq
      simp at lengths
      simpa using lengths
    simp [Options.options_parse, nonempty, take, drop]
  have noRows : ∀ row ∈ ctx.catalog.rows.toList, row.name ≠ key := disjoint.rows name member
  have noEntries (node : Options.Node) :
      Options.lookupEntries ctx.catalog key (Options.options_entries st.options node) = none := by
    have hf : (Options.options_entries st.options node).find? (fun entry => entry.name == key) = none := by
      apply List.find?_eq_none.mpr
      intro entry mem
      intro eq
      have eq : entry.name = key := beq_iff_eq.mp eq
      rcases names node entry mem with user | ⟨row, rm, he⟩
      · simp [eq, notUser] at user
      · exact noRows row rm (he.trans eq)
    simp [Options.lookupEntries, hf, rename]
  have noOwners (node : Options.Node) : Options.get ctx.catalog st.options node key = none := by
    apply findSome_none
    intro owner _
    simp [Options.options_get_only, noEntries]
  have noNodes :
      (optionNodes scope).findSome? (fun node => Options.get ctx.catalog st.options node key) = none :=
    findSome_none _ _ (fun node _ => noOwners node)
  change (do let parsed ← Options.options_parse key
             let (_, entry) ← (optionNodes scope).findSome? (fun node => Options.get ctx.catalog st.options node parsed.1)
             return Options.options_to_string ctx.convert ctx.catalog entry parsed.2 true) = none
  simp [parsed, noNodes, bind, Option.bind]

theorem lookup_order (ctx : Context) (st : State) (scope : Scope) (mode : Format.LookupMode)
    (locals : Format.Locals) (name : Bytes) :
    (∀ v, optionValue ctx st scope name = some v → lookup ctx st scope mode locals name = .text v) ∧
    (optionValue ctx st scope name = none → ∀ v, builtin ctx st scope name = some v →
      lookup ctx st scope mode locals name = v) ∧
    (optionValue ctx st scope name = none → builtin ctx st scope name = none →
      ∀ v, (locals ++ scope.names).lookup name = some v → lookup ctx st scope mode locals name = .text v) ∧
    (optionValue ctx st scope name = none → builtin ctx st scope name = none →
      (locals ++ scope.names).lookup name = none →
      lookup ctx st scope mode locals name =
        if mode = .withoutEnvironment then .missing else
          text ((Env.formatLookup ctx.environment (scope.session.map Session.id)
            (Env.CStringBytes.ofBytes name)).map Env.CStringBytes.data)) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intros <;> simp [lookup, *]

theorem findByKey_self {α : Type} (key : α → Nat) (xs : List α) (x : α)
    (unique : (xs.map key).Nodup) (mem : x ∈ xs) :
    xs.find? (fun y => key y == key x) = some x := by
  induction xs with
  | nil => simp at mem
  | cons y ys ih =>
    have h := List.nodup_cons.mp unique
    rcases List.mem_cons.mp mem with rfl | mem
    · simp
    · have different : key y ≠ key x := fun e => h.1 (e ▸ List.mem_map_of_mem (f := key) mem)
      simp [different, ih h.2 mem]

theorem paneById_self (windows : List Window) (w : Window) (p : Pane)
    (unique : ((paneOwners windows).map Prod.fst).Nodup)
    (wm : w ∈ windows) (pm : p ∈ w.panes) :
    windows.findSome? (fun v => (paneIn v p.id).map (v, ·)) = some (w, p) := by
  induction windows with
  | nil => simp at wm
  | cons v vs ih =>
    have h : ((v.panes.map Pane.id) ++ (paneOwners vs).map Prod.fst).Nodup := by
      simpa [paneOwners, List.map_map, Function.comp_def] using unique
    have cross := List.nodup_append.mp h
    rcases List.mem_cons.mp wm with rfl | wm
    · simp [List.findSome?, paneIn, findByKey_self Pane.id w.panes p cross.1 pm]
    · have tail : p.id ∈ (paneOwners vs).map Prod.fst := by
        exact List.mem_map.mpr ⟨(p.id, w.id), List.mem_flatMap.mpr
          ⟨w, wm, List.mem_map.mpr ⟨p, pm, rfl⟩⟩, rfl⟩
      have absent : p.id ∉ v.panes.map Pane.id := fun mem => cross.2.2 _ mem _ tail rfl
      have noPane : paneIn v p.id = none := by
        apply List.find?_eq_none.mpr
        intro q qm
        exact fun eq => absent (List.mem_map.mpr ⟨q, qm, beq_iff_eq.mp eq⟩)
      simp [List.findSome?, noPane, ih cross.2.1 wm]

theorem scopeOf_target (st : State) (inv : Invocation) (target : Find.FindState)
    (wf : WellFormed st) (valid : TargetExists st target) :
    ∃ s ∈ st.sessions, ∃ l ∈ s.links, ∃ w ∈ st.windows, ∃ p ∈ w.panes,
      target.session = some s.id ∧ target.link = some ⟨s.id, l.index⟩ ∧
      target.window = some w.id ∧ target.pane = some p.id ∧
      (scopeOf st inv target).session = some s ∧
      (scopeOf st inv target).link = some (s, l) ∧
      (scopeOf st inv target).window = some w ∧
      (scopeOf st inv target).pane = some (w, p) := by
  obtain ⟨s, sm, l, lm, w, wm, p, pm, ses, link, win, lw, pane⟩ := valid.witness
  have links : (s.links.map Winlink.index).Nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    exact (wf.sessionsValid s sm).linkOrder.imp (fun h => Nat.ne_of_lt h)
  have hs := findByKey_self Session.id st.sessions s wf.sessionIds sm
  have hl := findByKey_self Winlink.index s.links l links lm
  have hw := findByKey_self Window.id st.windows w wf.windowIds wm
  have hp := paneById_self st.windows w p wf.paneIds wm pm
  refine ⟨s, sm, l, lm, w, wm, p, pm, ses, link, win, pane, ?_⟩
  simp [scopeOf, defaults, resolveLink, ses, link, pane, sessionById, linkAt, windowById,
    paneById, hs, hl, ← lw, hw, hp, bind]

end Tmuxspec.Server.Formats
