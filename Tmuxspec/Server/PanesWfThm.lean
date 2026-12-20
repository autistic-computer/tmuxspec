import Tmuxspec.Server.PanesWfRelink
import Tmuxspec.Server.PanesWfRelocation
import Tmuxspec.Server.PanesWfUngrouped
import Tmuxspec.Server.PanesWfRemoval
import Tmuxspec.Server.PanesWfArrange
import Tmuxspec.Server.PanesWfSwap
import Tmuxspec.Server.PanesWfLifetime
import Tmuxspec.Server.PanesWfArrangeIds

namespace Tmuxspec.Server.Panes

open Tmuxspec.Parse (bytes)
open Tmuxspec.LayoutIds

theorem finish_preserves {st : State} {name : String} {r : Step}
    (h : Preserves st r.state) : Preserves st (finish st name r).state := by
  unfold finish
  split
  · exact Preserves.refl _
  · split
    · exact h
    · exact Preserves.refl _
  · exact h

def MetadataCommand (name : String) : Prop :=
  name = "select-pane" ∨ name = "last-pane" ∨ name = "list-panes" ∨ name = "display-message" ∨
  name = "new-pane" ∨ name = "display-panes" ∨ name = "respawn-pane" ∨ name = "respawn-window"

theorem run_metadata_preserves {g : Given} {st : State} {inv : Invocation} {cmd : Command}
    {r : Step} (wf : WellFormed st) (step : runPlain g st inv cmd = some r)
    (family : MetadataCommand (textOf (entryName cmd))) : Preserves st r.state := by
  obtain ⟨exec, he, rfl⟩ := run_finish step
  apply finish_preserves
  unfold MetadataCommand at family
  rcases family with h | h | h | h | h | h | h | h <;> rw [h] at he <;> cases he
  · exact selectPane_preserves _ _ _ wf
  · exact lastPane_preserves _ _ _ wf
  · rw [listPanes_state]; exact Preserves.refl _
  · rw [displayMessage_state]; exact Preserves.refl _
  all_goals exact Preserves.refl _

def KeepsPanesCommand (name : String) : Prop :=
  MetadataCommand name ∨ name = "resize-pane" ∨ name = "resize-window" ∨ name = "rotate-window"

def DiscardedResult (cmd : Command) (r : Step) : Prop :=
  (∃ reason, r.status = .outside reason) ∨
    r.status = .error ∧ errorMayChangeState (textOf (entryName cmd)) = false

theorem run_discarded_preserves {g : Given} {st : State} {inv : Invocation} {cmd : Command}
    {r : Step} (step : runPlain g st inv cmd = some r) (discarded : DiscardedResult cmd r) :
    Preserves st r.state := by
  rcases discarded with ⟨reason, h⟩ | ⟨h, plain⟩
  · rw [run_outside_unchanged step h]
    exact Preserves.refl _
  · rw [run_error_unchanged step h plain]
    exact Preserves.refl _

theorem run_keeps_panes_preserves {g : Given} {st : State} {inv : Invocation} {cmd : Command}
    {r : Step} (wf : WellFormed st) (step : runPlain g st inv cmd = some r)
    (family : KeepsPanesCommand (textOf (entryName cmd))) : Preserves st r.state := by
  rcases family with metadata | family
  · exact run_metadata_preserves wf step metadata
  obtain ⟨exec, he, rfl⟩ := run_finish step
  apply finish_preserves
  rcases family with h | h | h <;> rw [h] at he <;> cases he
  · exact resizePane_preserves _ _ _ wf
  · exact resizeWindow_preserves _ _ _ wf
  · exact rotateWindow_preserves _ _ _ wf

theorem run_split_effect {g : Given} {st : State} {inv : Invocation} {cmd : Command}
    {r : Step} (wf : WellFormed st) (step : runPlain g st inv cmd = some r)
    (name : textOf (entryName cmd) = "split-window") : SplitEffect (has cmd 'f') st r.state := by
  obtain ⟨exec, he, rfl⟩ := run_finish step
  rw [name] at he
  cases he
  unfold finish
  split
  · exact SplitEffect.refl wf
  · split
    · exact splitWindow_effect _ _ _ wf
    · exact SplitEffect.refl wf
  · exact splitWindow_effect _ _ _ wf

def CoveredRun (cmd : Command) (r : Step) : Prop :=
  KeepsPanesCommand (textOf (entryName cmd)) ∨ DiscardedResult cmd r

def LocalMutation (cmd : Command) (r : Step) : Prop :=
  CoveredRun cmd r ∨ textOf (entryName cmd) = "split-window"

theorem run_covered_preserves {g : Given} {st : State} {inv : Invocation} {cmd : Command}
    {r : Step} (wf : WellFormed st) (step : runPlain g st inv cmd = some r)
    (covered : CoveredRun cmd r) : Preserves st r.state :=
  covered.elim (run_keeps_panes_preserves wf step) (run_discarded_preserves step)

theorem run_wellFormed_completed {g : Given} {st : State} {inv : Invocation} {cmd : Command}
    {r : Step} (wf : WellFormed st) (step : runPlain g st inv cmd = some r)
    (covered : LocalMutation cmd r) : WellFormed r.state :=
  covered.elim (fun h => (run_covered_preserves wf step h).wf wf)
    (fun h => (run_split_effect wf step h).valid)

theorem safe_layout_result {before after : Layout} {c : Cmd}
    (safe : before.StepSafe c) (wf : WF before.root) (done : before.exec c = .done after) :
    WF after.refit.root := by
  have keep := Layout.step_wf_of_safe before c wf safe
  simpa [Layout.step, done] using keep

theorem removed_tiled_root {w after : Window} {pane : Nat}
    (wf : WF w.layout.root) (removed : removeTiledPane w pane = some after) :
    WF after.layout.root := by
  unfold removeTiledPane at removed
  cases h : w.layout.exec (.kill pane) <;> simp [h] at removed
  subst after
  simp only [Layout.exec, Layout.ofOption] at h
  cases e : kill pane w.layout.root <;> simp [e] at h
  subst_vars
  exact (kill_spec w.layout.root wf _ e).1

theorem killFromWindow_registry {st : State} {w : Window} {pane : Nat} {r : State × List String}
    (wf : WellFormed st) (owner : w ∈ st.windows) (live : pane ∈ w.panes.map Pane.id)
    (h : killFromWindow st w pane = some r) :
    paneRegistry r.1 = (paneRegistry st).filter (· != pane) := by
  unfold killFromWindow at h
  cases e : removeTiledPane w pane with
  | none => simp [e] at h
  | some after =>
    simp only [e] at h
    cases h
    change paneRegistry (replaceWindow st after) = (paneRegistry st).filter (· != pane)
    exact replaceWindow_filters_pane wf owner live (removeTiledPane_key e)
      (removeTiledPane_ids (wf.windowsValid w owner).paneOrder.symm e)

def SingleKillDelta (st r : State) : Prop :=
  paneRegistry r = paneRegistry st ∨
    ∃ pane ∈ paneRegistry st, paneRegistry r = (paneRegistry st).filter (· != pane)

theorem kill_one_panes {g : Given} {st : State} {inv : Invocation} {cmd : Command}
    (wf : WellFormed st) (single : has cmd 'a' = false) :
    SingleKillDelta st (killPane g st inv cmd).state := by
  apply withWindow_prop (Or.inl rfl) _
  intro t w hw
  have owner := targetWindow_mem hw
  simp only [single, Bool.not_false, Bool.and_true, Bool.false_eq_true, ite_false]
  split
  · exact .inl rfl
  split
  · exact .inl rfl
  · rename_i pane _
    split
    · exact .inl rfl
    split
    · rename_i length
      have len : w.panes.length = 1 := by simpa using length
      obtain ⟨p, only⟩ := List.length_eq_one_iff.mp len
      exact .inr ⟨p.id, by
        rw [paneRegistry, paneOwners_ids]
        exact List.mem_flatMap.mpr ⟨w, owner, by simp [only]⟩,
        destroySingleton_registry wf owner only⟩
    · split
      · rename_i result h
        by_cases live : pane ∈ w.panes.map Pane.id
        · exact .inr ⟨pane, by
            rw [paneRegistry, paneOwners_ids]
            exact List.mem_flatMap.mpr ⟨w, owner, live⟩, killFromWindow_registry wf owner live h⟩
        · apply Or.inl
          unfold killFromWindow at h
          cases e : removeTiledPane w pane with
          | none => simp [e] at h
          | some after =>
            simp only [e] at h
            cases h
            change paneRegistry (replaceWindow st after) = paneRegistry st
            simp only [paneRegistry, paneOwners_ids, replaceWindow, List.flatMap_map]
            apply flatMap_congr_members
            intro old hm
            by_cases same : old.id = after.id
            · have eq := same_of_mem_nodup_map wf.windowIds hm owner
                (same.trans (removeTiledPane_key e))
              subst old
              simp only [beq_iff_eq.mpr same, ite_true]
              rw [removeTiledPane_ids (wf.windowsValid w owner).paneOrder.symm e]
              exact List.filter_eq_self.mpr (fun i hi => by
                have ne : i ≠ pane := fun e => live (e ▸ hi)
                simp [ne])
            · simp [same]
      · exact .inl rfl

theorem run_single_kill_delta {g : Given} {st : State} {inv : Invocation} {cmd : Command}
    {r : Step} (wf : WellFormed st) (step : runPlain g st inv cmd = some r)
    (name : textOf (entryName cmd) = "kill-pane") (single : has cmd 'a' = false) :
    SingleKillDelta st r.state := by
  obtain ⟨exec, he, rfl⟩ := run_finish step
  rw [name] at he
  cases he
  unfold finish
  split
  · exact .inl rfl
  · split
    · exact kill_one_panes wf single
    · exact .inl rfl
  · exact kill_one_panes wf single

theorem killFromWindow_tiling {st : State} {w : Window} {pane : Nat} {r : State × List String}
    (wf : WellFormed st) (owner : w ∈ st.windows) (h : killFromWindow st w pane = some r) :
    TilingKept st r.1 := by
  unfold killFromWindow at h
  cases e : removeTiledPane w pane with
  | none => simp [e] at h
  | some after =>
    simp only [e] at h
    cases h
    change TilingKept st (replaceWindow st after)
    intro new hn
    obtain ⟨old, ho, eq⟩ := List.mem_map.mp hn
    by_cases key : old.id = after.id
    · have hw : after = new := by simpa [key] using eq
      rw [← hw]
      have same := same_of_mem_nodup_map wf.windowIds ho owner (key.trans (removeTiledPane_key e))
      exact ⟨old, ho, key, fun h => removed_tiled_root (same ▸ h) e⟩
    · have hw : old = new := by simpa [key] using eq
      rw [← hw]
      exact ⟨old, ho, rfl, id⟩

theorem kill_one_tiling {g : Given} {st : State} {inv : Invocation} {cmd : Command}
    (wf : WellFormed st) (single : has cmd 'a' = false) :
    TilingKept st (killPane g st inv cmd).state := by
  have unchanged := (Preserves.refl st).geometry
  apply withWindow_prop unchanged _
  intro t w hw
  simp only [single, Bool.not_false, Bool.and_true, Bool.false_eq_true, ite_false]
  split
  · exact unchanged
  split
  · exact unchanged
  · split
    · exact unchanged
    split
    · intro old ho
      change old ∈ st.windows.filter (·.id != w.id) at ho
      exact ⟨old, (List.mem_filter.mp ho).1, rfl, id⟩
    · split
      · rename_i result h
        exact killFromWindow_tiling wf (targetWindow_mem hw) h
      · exact unchanged

structure BulkKill (st : State) (w : Window) (keep : Nat) (out : State) : Prop where
  valid : WellFormed out
  geometry : TilingKept st out
  removed : ∃ gone : List Nat,
    (∀ id ∈ gone, id ∈ w.panes.map Pane.id ∧ id ≠ keep) ∧
    paneRegistry out = (paneRegistry st).filter (fun id => !gone.contains id)

theorem BulkKill.refl {st : State} {w : Window} {keep : Nat}
    (wf : WellFormed st) : BulkKill st w keep st :=
  ⟨wf, (Preserves.refl st).geometry, ⟨[], by simp, (List.filter_eq_self.mpr (fun _ _ => rfl)).symm⟩⟩

theorem bulk_kill_next {st mid : State} {w current : Window} {keep : Nat} {p : Pane}
    {next : State × List String} (b : BulkKill st w keep mid) (owner : current ∈ mid.windows)
    (pMem : p ∈ w.panes) (pOther : p.id ≠ keep)
    (remaining : (current.panes.map Pane.id).filter (· != p.id) ≠ [])
    (h : killFromWindow mid current p.id = some next) : BulkKill st w keep next.1 := by
  have afterWf := killFromWindow_wellFormed b.valid owner remaining h
  have live : p.id ∈ current.panes.map Pane.id := by
    unfold killFromWindow at h
    cases e : removeTiledPane current p.id with
    | none => simp [e] at h
    | some after =>
      exact (removeTiledPane_valid (b.valid.windowsValid current owner)
        (window_pane_ids_nodup b.valid owner) remaining e).2
  obtain ⟨gone, legal, delta⟩ := b.removed
  refine ⟨afterWf, b.geometry.trans (killFromWindow_tiling b.valid owner h), ⟨p.id :: gone, ?_, ?_⟩⟩
  · intro id hi
    rcases List.mem_cons.mp hi with rfl | tail
    · exact ⟨List.mem_map_of_mem pMem, pOther⟩
    · exact legal _ tail
  · rw [killFromWindow_registry b.valid owner live h, delta, List.filter_filter]
    apply List.filter_congr
    intro i _
    by_cases e : i = p.id <;> simp [e, List.contains_cons, Bool.and_comm]

theorem killFromWindow_preserves_kept {mid : State} {current : Window} {keep id : Nat}
    {next : State × List String} (h : killFromWindow mid current id = some next)
    (live : keep ∈ current.panes.map Pane.id) (ne : keep ≠ id)
    (owner : windowById mid current.id = some current) (wf : WellFormed mid) :
    ∃ w, windowById next.1 current.id = some w ∧ keep ∈ w.panes.map Pane.id := by
  unfold killFromWindow at h
  cases e : removeTiledPane current id with
  | none => simp [e] at h
  | some after =>
    simp only [e] at h
    cases h
    have key := removeTiledPane_key e
    have selected := replaceWindow_selected (st := mid) (w := after)
      ⟨current, List.mem_of_find?_eq_some owner, key.symm⟩
    refine ⟨after, ?_, ?_⟩
    · change windowById (replaceWindow mid after) current.id = some after
      simpa only [key] using selected
    rw [removeTiledPane_ids (wf.windowsValid _ (List.mem_of_find?_eq_some owner)).paneOrder.symm e]
    exact List.mem_filter.mpr ⟨live, by simpa using ne⟩

def killPanePasses (g : Given) (st : State) (inv : Invocation) (t : Find.FindState)
    (id : Nat) (filter : Option Bytes) : Option Bool :=
  match filter with
  | none => some true
  | some f => (g.expand st { inv with client := none } (paneTarget t id) f).map formatTrue

inductive BulkKillWalk (g : Given) (inv : Invocation) (t : Find.FindState)
    (w : Window) (keep : Nat) (filter : Option Bytes) (st : State) :
    List Pane → State → List Nat → Prop where
  | start : BulkKillWalk g inv t w keep filter st [] st []
  | target {seen mid gone p} (walk : BulkKillWalk g inv t w keep filter st seen mid gone)
      (kept : p.id = keep) :
      BulkKillWalk g inv t w keep filter st (seen ++ [p]) mid gone
  | reject {seen mid gone p} (walk : BulkKillWalk g inv t w keep filter st seen mid gone)
      (other : p.id ≠ keep) (rejected : killPanePasses g mid inv t p.id filter = some false) :
      BulkKillWalk g inv t w keep filter st (seen ++ [p]) mid gone
  | remove {seen mid gone p current next added}
      (walk : BulkKillWalk g inv t w keep filter st seen mid gone) (other : p.id ≠ keep)
      (passed : killPanePasses g mid inv t p.id filter = some true)
      (owner : windowById mid w.id = some current)
      (removed : killFromWindow mid current p.id = some (next, added)) :
      BulkKillWalk g inv t w keep filter st (seen ++ [p]) next (p.id :: gone)

theorem forIn_prefix {α β : Type} (pending seen : List α) (init : β) (f : α → β → Id (ForInStep β))
    (P : List α → β → Prop) (Q : β → Prop) (before : P seen init)
    (next : ∀ pre p post b, seen ++ pending = pre ++ p :: post → P pre b →
      match f p b with | .done z => Q z | .yield z => P (pre ++ [p]) z)
    (complete : ∀ b, P (seen ++ pending) b → Q b) :
    Q ((forIn pending init f : Id β).run) := by
  induction pending generalizing seen init with
  | nil => exact complete _ (by simpa using before)
  | cons p post ih =>
    have h := next seen p post init rfl before
    rw [List.forIn_cons]
    cases step : f p init with
    | done z => simpa [step, Id.run, Bind.bind, Pure.pure, Id.instMonad] using h
    | yield z =>
      simp only [step, Bind.bind, Id.instMonad]
      refine ih (seen ++ [p]) z (by simpa [step] using h) ?_ ?_
      · intro pre p post b eq
        exact next pre p post b (by simpa [List.append_assoc] using eq)
      · intro b hb
        exact complete b (by simpa [List.append_assoc] using hb)

theorem BulkKillWalk.keeps_target {g : Given} {inv : Invocation} {t : Find.FindState}
    {w : Window} {keep : Nat} {filter : Option Bytes} {st mid : State} {seen : List Pane}
    {gone : List Nat} (walk : BulkKillWalk g inv t w keep filter st seen mid gone) :
    keep ∉ gone := by
  induction walk with
  | start => simp
  | target _ _ ih => exact ih
  | reject _ _ _ ih => exact ih
  | remove _ other _ _ _ ih => simp [other.symm, ih]

def BulkKillExact (g : Given) (st : State) (inv : Invocation) (t : Find.FindState)
    (w : Window) (keep : Nat) (filter : Option Bytes) (out : State) : Prop :=
  ∃ mid gone, BulkKillWalk g inv t w keep filter st w.panes mid gone ∧
    paneRegistry out = (paneRegistry st).filter (fun id => !gone.contains id)

def BulkKillWindows (g : Given) (st : State) (inv : Invocation) (t : Find.FindState)
    (w : Window) (keep : Nat) (filter : Option Bytes) (out : State) : Prop :=
  ∃ walked gone, BulkKillWalk g inv t w keep filter st w.panes walked gone ∧
    paneRegistry out = (paneRegistry st).filter (fun id => !gone.contains id) ∧
    (∃ now, windowById out w.id = some now ∧
      now.panes.map Pane.id = (w.panes.map Pane.id).filter (fun id => !gone.contains id)) ∧
    ∀ id, id ≠ w.id → windowById out id = windowById st id

theorem killOthers_windows_result (g : Given) {st : State} (inv : Invocation) (t : Find.FindState)
    {w : Window} {keep : Nat} (filter : Option Bytes) (wf : WellFormed st)
    (lookup : windowById st w.id = some w) (live : keep ∈ w.panes.map Pane.id) :
    let result : Step := killOthers g st inv t w keep filter
    BulkKill st w keep result.state ∧
      ((result.status ≠ .ok ∧ result.state = st) ∨ BulkKillWindows g st inv t w keep filter result.state) := by
  unfold killOthers
  simp only [Id.run, Bind.bind, Pure.pure]
  generalize hLoop : (forIn w.panes _ _ : Id (Option Step × State × List String)) = loop
  let Inv := fun seen (b : Option Step × State × List String) =>
    b.1 = none ∧ BulkKill st w keep b.2.1 ∧
    ∃ now gone, windowById b.2.1 w.id = some now ∧ keep ∈ now.panes.map Pane.id ∧
      BulkKillWalk g inv t w keep filter st seen b.2.1 gone ∧
      paneRegistry b.2.1 = (paneRegistry st).filter (fun id => !gone.contains id) ∧
      now.panes.map Pane.id = (w.panes.map Pane.id).filter (fun id => !gone.contains id) ∧
      ∀ id, id ≠ w.id → windowById b.2.1 id = windowById st id
  let Post := fun (b : Option Step × State × List String) =>
    match b.1 with
    | some r => BulkKill st w keep r.state ∧ (r.status ≠ Status.ok ∧ r.state = st)
    | none => BulkKill st w keep b.2.1 ∧ BulkKillWindows g st inv t w keep filter b.2.1
  have effect : Post loop := by
    rw [← hLoop]
    apply forIn_prefix w.panes [] _ _ Inv Post
    · refine ⟨rfl, BulkKill.refl wf, w, [], lookup, live, .start, ?_, ?_, fun _ _ => rfl⟩
      all_goals exact (List.filter_eq_self.mpr (fun _ _ => rfl)).symm
    · intro seen p pending b parts hb
      rcases b with ⟨result, mid, events⟩
      obtain ⟨_, valid, now, gone, owner, kept, walk, delta, here, otherWindows⟩ := hb
      have pMem : p ∈ w.panes := by
        have eq : w.panes = seen ++ p :: pending := parts
        rw [eq]
        simp
      dsimp only
      by_cases other : (p.id != keep) = true
      · rw [ite_eq_left other]
        have ne : p.id ≠ keep := by simpa using other
        have reject (passes : killPanePasses g mid inv t p.id filter = some false) :
            Inv (seen ++ [p]) (none, mid, events) :=
          ⟨rfl, valid, now, gone, owner, kept, walk.reject ne passes, delta, here, otherWindows⟩
        have remove (passes : killPanePasses g mid inv t p.id filter = some true)
            (next : State) (added : List String)
            (removed : killFromWindow mid now p.id = some (next, added)) :
            Inv (seen ++ [p]) (none, next, events ++ added) := by
          have remaining : (now.panes.map Pane.id).filter (· != p.id) ≠ [] := by
            intro empty
            have mem : keep ∈ (now.panes.map Pane.id).filter (· != p.id) :=
              List.mem_filter.mpr ⟨kept, by simpa using ne.symm⟩
            simp [empty] at mem
          have key : now.id = w.id := by simpa using List.find?_some owner
          have nowMem := List.mem_of_find?_eq_some owner
          have oldValid := valid.valid.windowsValid now nowMem
          have unpacked : ∃ after, removeTiledPane now p.id = some after ∧
              next.windows = (replaceWindow mid after).windows := by
            unfold killFromWindow at removed
            cases h : removeTiledPane now p.id with
            | none => simp [h] at removed
            | some after =>
              simp only [h] at removed
              cases removed
              exact ⟨after, rfl, rfl⟩
          obtain ⟨after, erased, windows⟩ := unpacked
          have liveNow := (removeTiledPane_valid oldValid (window_pane_ids_nodup valid.valid nowMem)
            remaining erased).2
          have afterKey : after.id = w.id := (removeTiledPane_key erased).trans key
          have afterLookup : windowById next w.id = some after := by
            change (next.windows.find? (·.id == w.id)) = some after
            rw [windows, ← afterKey]
            exact replaceWindow_selected ⟨now, nowMem, key.trans afterKey.symm⟩
          have afterOrder := removeTiledPane_ids oldValid.paneOrder.symm erased
          have afterKeep : keep ∈ after.panes.map Pane.id := by
            rw [afterOrder]
            exact List.mem_filter.mpr ⟨kept, bne_iff_ne.mpr ne.symm⟩
          have dropNext (ids : List Nat) :
              (ids.filter (fun id => !gone.contains id)).filter (· != p.id) =
                ids.filter (fun id => !(p.id :: gone).contains id) := by
            rw [List.filter_filter]
            apply List.filter_congr
            intro id _
            by_cases eq : id = p.id <;> simp [eq]
          refine ⟨rfl, bulk_kill_next (next := (next, added)) valid nowMem pMem ne remaining removed,
            after, p.id :: gone, afterLookup, afterKeep, walk.remove ne passes owner removed, ?_, ?_, ?_⟩
          · rw [killFromWindow_registry valid.valid nowMem liveNow removed, delta, dropNext]
          · rw [afterOrder, here, dropNext]
          · intro id outside
            have same : windowById next id = windowById (replaceWindow mid after) id :=
              congrArg (fun windows => windows.find? (·.id == id)) windows
            exact same.trans ((replaceWindow_other
              (fun eq => outside (eq.trans afterKey))).trans (otherWindows id outside))
        cases filter with
        | none =>
          simp only [ite_true, owner]
          cases removed : killFromWindow mid now p.id with
          | none => exact ⟨BulkKill.refl wf, by simp [outside], rfl⟩
          | some pair => obtain ⟨next, added⟩ := pair; exact remove rfl next added removed
        | some format =>
          cases expanded : g.expand mid { inv with client := none } (paneTarget t p.id) format with
          | none =>
            simp only [expanded]
            exact ⟨BulkKill.refl wf, by simp [outside], rfl⟩
          | some value =>
            simp only [expanded]
            by_cases passes : formatTrue value = true
            · simp only [passes, ite_true, owner]
              cases removed : killFromWindow mid now p.id with
              | none => exact ⟨BulkKill.refl wf, by simp [outside], rfl⟩
              | some pair =>
                obtain ⟨next, added⟩ := pair
                exact remove (by simp [killPanePasses, expanded, passes]) next added removed
            · simp only [passes]
              exact reject (by simp [killPanePasses, expanded, Bool.eq_false_iff.mpr passes])
      · rw [ite_eq_right other]
        have eq : p.id = keep := by simpa using other
        exact ⟨rfl, valid, now, gone, owner, kept, walk.target eq, delta, here, otherWindows⟩
    · intro b hb
      change b.1 = none ∧ _ at hb
      simp only [Post, hb.1]
      obtain ⟨now, gone, owner, _, walk, delta, here, otherWindows⟩ := hb.2.2
      exact ⟨hb.2.1, b.2.1, gone, walk, delta, ⟨now, owner, here⟩, otherWindows⟩
  cases h : loop.1 with
  | none =>
    simp only [Post, h] at effect
    exact ⟨effect.1, .inr effect.2⟩
  | some r =>
    simp only [Post, h] at effect
    exact ⟨effect.1, .inl effect.2⟩

theorem killOthers_result (g : Given) {st : State} (inv : Invocation) (t : Find.FindState)
    {w : Window} {keep : Nat} (filter : Option Bytes) (wf : WellFormed st)
    (lookup : windowById st w.id = some w) (live : keep ∈ w.panes.map Pane.id) :
    let result : Step := killOthers g st inv t w keep filter
    BulkKill st w keep result.state ∧
      ((result.status ≠ .ok ∧ result.state = st) ∨ BulkKillExact g st inv t w keep filter result.state) := by
  obtain ⟨valid, failed | changed⟩ := killOthers_windows_result g inv t filter wf lookup live
  · exact ⟨valid, .inl failed⟩
  · obtain ⟨walked, gone, walk, registry, _, _⟩ := changed
    exact ⟨valid, .inr ⟨walked, gone, walk, registry⟩⟩

theorem killOthers_effect (g : Given) {st : State} (inv : Invocation) (t : Find.FindState)
    {w : Window} {keep : Nat} (filter : Option Bytes) (wf : WellFormed st)
    (lookup : windowById st w.id = some w) (live : keep ∈ w.panes.map Pane.id) :
    BulkKill st w keep (killOthers g st inv t w keep filter).state :=
  (killOthers_result g inv t filter wf lookup live).1

def LocalTiling (cmd : Command) (r : Step) : Prop :=
  CoveredRun cmd r ∨ (textOf (entryName cmd) = "kill-pane" ∧ has cmd 'a' = false) ∨
  (textOf (entryName cmd) = "split-window" ∧ has cmd 'f' = false)

theorem run_local_tiles {g : Given} {st : State} {inv : Invocation} {cmd : Command}
    {r : Step} (wf : WellFormed st) (step : runPlain g st inv cmd = some r)
    (covered : LocalTiling cmd r) : TilingKept st r.state := by
  rcases covered with h | ⟨name, single⟩ | ⟨name, safe⟩
  · exact (run_covered_preserves wf step h).geometry
  · obtain ⟨exec, he, rfl⟩ := run_finish step
    rw [name] at he
    cases he
    unfold finish
    split
    · exact (Preserves.refl _).geometry
    · split
      · exact kill_one_tiling wf single
      · exact (Preserves.refl _).geometry
    · exact kill_one_tiling wf single

  · exact (run_split_effect wf step name).geometry safe

theorem targetWindow_lookup {st : State} {t : Find.FindState} {w : Window}
    (h : targetWindow st t = some w) : windowById st w.id = some w := by
  cases e : t.window with
  | none => simp [targetWindow, e] at h
  | some id =>
    have found : windowById st id = some w := by simpa [targetWindow, e] using h
    have key : w.id = id := by simpa using List.find?_some found
    exact key.symm ▸ found

def BulkKillTarget (g : Given) (st : State) (inv : Invocation) (cmd : Command)
    (t : Find.FindState) (w : Window) (keep : Nat) : Prop :=
  resolveTarget g st inv (flag cmd 't') .pane {} = .found t ∧
    targetWindow st t = some w ∧ t.pane = some keep ∧ keep ∈ w.panes.map Pane.id

theorem kill_a_windows {g : Given} {st : State} {inv : Invocation} {cmd : Command}
    (wf : WellFormed st) (bulk : has cmd 'a' = true) :
    let r := killPane g st inv cmd
    (r.status ≠ .ok ∧ r.state = st) ∨ ∃ t w keep, BulkKillTarget g st inv cmd t w keep ∧
      BulkKill st w keep r.state ∧ BulkKillWindows g st inv t w keep (flag cmd 'f') r.state := by
  dsimp only [killPane, withWindow, withTarget]
  cases ht : resolveTarget g st inv (flag cmd 't') .pane {} with
  | failed err reported state =>
    cases reported <;> exact .inl ⟨by simp [failedTarget, message, silentError], rfl⟩
  | fatal => exact .inl ⟨by simp [outside], rfl⟩
  | found t =>
    dsimp only
    cases hw : targetWindow st t with
    | none => exact .inl ⟨by simp [silentError], rfl⟩
    | some w =>
      simp only [bulk, Bool.not_true, Bool.and_false, Bool.false_eq_true, ite_false, ite_true]
      cases hk : t.pane with
      | none => exact .inl ⟨by simp [message], rfl⟩
      | some keep =>
        cases found : paneIn w keep with
        | none =>
          simp only [found, Option.isNone, ite_true]
          exact .inl ⟨by simp [silentError], rfl⟩
        | some p =>
          have live : keep ∈ w.panes.map Pane.id :=
            List.mem_map.mpr ⟨p, List.mem_of_find?_eq_some found, by simpa using List.find?_some found⟩
          simp only [found, Option.isNone, Bool.false_eq_true, ite_false]
          obtain ⟨effect, same | done⟩ := killOthers_windows_result g inv t (flag cmd 'f') wf
            (targetWindow_lookup hw) live
          · exact .inl same
          · exact .inr ⟨t, w, keep, ⟨ht, hw, hk, live⟩, effect, done⟩

theorem kill_a_details {g : Given} {st : State} {inv : Invocation} {cmd : Command}
    (wf : WellFormed st) (bulk : has cmd 'a' = true) :
    let r := killPane g st inv cmd
    (r.status ≠ .ok ∧ r.state = st) ∨ ∃ t w keep, BulkKillTarget g st inv cmd t w keep ∧
      BulkKill st w keep r.state ∧ BulkKillExact g st inv t w keep (flag cmd 'f') r.state := by
  rcases kill_a_windows (g := g) (inv := inv) wf bulk with failed | ⟨t, w, keep, target, valid, changed⟩
  · exact .inl failed
  · obtain ⟨walked, gone, walk, registry, _, _⟩ := changed
    exact .inr ⟨t, w, keep, target, valid, walked, gone, walk, registry⟩

theorem kill_a_result {g : Given} {st : State} {inv : Invocation} {cmd : Command}
    (wf : WellFormed st) (bulk : has cmd 'a' = true) :
    (killPane g st inv cmd).state = st ∨
      ∃ w ∈ st.windows, ∃ keep ∈ w.panes.map Pane.id,
        BulkKill st w keep (killPane g st inv cmd).state := by
  rcases kill_a_details (g := g) (inv := inv) wf bulk with same | ⟨_, w, keep, target, effect, _⟩
  · exact .inl same.2
  · exact .inr ⟨w, targetWindow_mem target.2.1, keep, target.2.2.2, effect⟩

theorem run_kill_a_result {g : Given} {st : State} {inv : Invocation} {cmd : Command}
    {r : Step} (wf : WellFormed st) (step : runPlain g st inv cmd = some r)
    (name : textOf (entryName cmd) = "kill-pane") (bulk : has cmd 'a' = true) :
    r.state = st ∨ ∃ w ∈ st.windows, ∃ keep ∈ w.panes.map Pane.id, BulkKill st w keep r.state := by
  obtain ⟨exec, he, rfl⟩ := run_finish step
  rw [name] at he
  cases he
  exact finish_property (P := fun out => out = st ∨
    ∃ w ∈ st.windows, ∃ keep ∈ w.panes.map Pane.id, BulkKill st w keep out)
    (Or.inl rfl) (kill_a_result wf bulk)

def TargetedBulkKill (g : Given) (st : State) (inv : Invocation) (cmd : Command) (r : Step) : Prop :=
  (r.status ≠ .ok ∧ paneRegistry r.state = paneRegistry st) ∨
    ∃ t w keep, BulkKillTarget g st inv cmd t w keep ∧
      BulkKillExact g st inv t w keep (flag cmd 'f') r.state ∧ keep ∈ paneRegistry r.state

theorem run_kill_a_targeted {g : Given} {st : State} {inv : Invocation} {cmd : Command}
    {r : Step} (wf : WellFormed st) (step : runPlain g st inv cmd = some r)
    (name : textOf (entryName cmd) = "kill-pane") (bulk : has cmd 'a' = true) :
    TargetedBulkKill g st inv cmd r := by
  obtain ⟨exec, he, rfl⟩ := run_finish step
  rw [name] at he ⊢
  cases he
  have details := kill_a_details (g := g) (inv := inv) wf bulk
  cases hs : (killPane g st inv cmd).status with
  | outside reason => exact .inl ⟨by simp [finish, hs], by simp [finish, hs]⟩
  | error => exact .inl ⟨by simp [finish, hs], by simp [finish, hs, errorMayChangeState]⟩
  | ok =>
    rw [finish, hs]
    rcases details with ⟨failed, _⟩ | ⟨t, w, keep, target, _, effect⟩
    · exact (failed hs).elim
    · obtain ⟨mid, gone, walk, delta⟩ := effect
      refine .inr ⟨t, w, keep, target, ⟨mid, gone, walk, delta⟩, ?_⟩
      rw [delta]
      apply List.mem_filter.mpr
      refine ⟨?_, by simpa using walk.keeps_target⟩
      simp only [paneRegistry, paneOwners_ids, List.mem_flatMap]
      exact ⟨w, targetWindow_mem target.2.1, target.2.2.2⟩

theorem killPane_wellFormed {g : Given} {st : State} {inv : Invocation} {cmd : Command}
    (wf : WellFormed st) : WellFormed (killPane g st inv cmd).state := by
  cases bulk : has cmd 'a' with
  | true =>
    rcases kill_a_result (g := g) (inv := inv) wf bulk with same | ⟨_, _, _, _, good⟩
    · rw [same]
      exact wf
    · exact good.valid
  | false =>
    apply withWindow_prop (P := WellFormed) wf
    intro target w hw
    have mem := targetWindow_mem hw
    simp only [bulk, Bool.not_false, Bool.and_true, Bool.false_eq_true, ite_false]
    split
    · exact wf
    split
    · exact wf
    · split
      · exact wf
      · split
        · rename_i only
          have len : w.panes.length = 1 := by simpa using only
          obtain ⟨p, eq⟩ := List.length_eq_one_iff.mp len
          exact destroySingleton_wellFormed wf mem eq
        · rename_i pane _ _ more
          split
          · rename_i next events done
            apply killFromWindow_wellFormed wf mem _ done
            apply filter_retains (window_pane_ids_nodup wf mem)
            · simpa [beq_iff_eq] using more
            · intro empty
              have live := (wf.windowsValid w mem).activePane
              simp [empty] at live
          · exact wf

def LayoutCommand (name : String) : Prop :=
  name = "select-layout" ∨ name = "next-layout" ∨ name = "previous-layout"

theorem run_arrangement_registry {g : Given} {st : State} {inv : Invocation} {cmd : Command}
    {r : Step} (wf : WellFormed st) (step : runPlain g st inv cmd = some r)
    (name : LayoutCommand (textOf (entryName cmd))) :
    (paneRegistry r.state).Perm (paneRegistry st) := by
  obtain ⟨exec, he, rfl⟩ := run_finish step
  apply finish_property (P := fun s => (paneRegistry s).Perm (paneRegistry st)) (.refl _)
  rcases name with h | h | h <;> rw [h] at he <;> cases he
  · exact arrangeLayout_registry .select _ _ _ wf
  · exact arrangeLayout_registry .next _ _ _ wf
  · exact arrangeLayout_registry .previous _ _ _ wf

def swapsMarkedAcross (g : Given) (st : State) (inv : Invocation) (cmd : Command) : Bool :=
  if textOf (entryName cmd) != "swap-pane" || has cmd 'Z' || has cmd 'D' || has cmd 'U' then false
  else ((do
    let mark ← st.marked
    let .found s := resolveTarget g st inv (flag cmd 's') .pane { defaultMarked := true } | none
    let .found t := resolveTarget g st inv (flag cmd 't') .pane {} | none
    let src ← targetWindow st s
    let dst ← targetWindow st t
    let a ← s.pane >>= paneIn src
    let b ← t.pane >>= paneIn dst
    return src.id != dst.id && a.id != b.id && (a.id == mark.pane || b.id == mark.pane)
    : Option Bool)).getD false

def Exceptional_raw (_ : Given) (_ : State) (_ : Invocation) (_ : Command) : Prop :=
  False

instance (g : Given) (st : State) (inv : Invocation) (cmd : Command) :
    Decidable (Exceptional_raw g st inv cmd) :=
  inferInstanceAs (Decidable False)

def markedSwapCmd : Command :=
  ((directArgv ["swap-pane", "-s", "%0", "-t", "%1"]).toOption.bind List.head?).getD default

theorem markedSwap_not_exceptional : ¬ Exceptional_raw fixtureGiven beforeMarkedSwap fixtureInv markedSwapCmd := by
  decide +kernel

example :
    let step := (runPlain fixtureGiven beforeMarkedSwap fixtureInv markedSwapCmd).getD default
    WellFormed beforeMarkedSwap ∧ step.status = .ok ∧ WellFormed step.state ∧ (findMark step.state).isNone := by
  simp only [beforeMarkedSwap]
  checkPaneSequence

def inconsistentGroup : State :=
  let st := (sequence (three ++ [["break-pane", "-ds", "%2", "-t", "s:4"]])).state
  let src := (sessionById st 0).getD default
  let group := some (bytes "group")
  let src := { src with group, links := [⟨0, 0⟩] }
  let peer := { workedSession 1 "peer" 4 1 0 with group }
  let st := insertSession (replaceSession st src) peer
  { st with nextSession := 2, options := Options.addSession st.options 1 }

def inconsistentBreakCmd : Command :=
  ((directArgv ["break-pane", "-s", "s:0.1", "-t", "s:5"]).toOption.bind List.head?).getD default

theorem inconsistentGroup_wellFormed : WellFormed inconsistentGroup := by
  simp only [inconsistentGroup]
  checkPaneSequence

theorem inconsistentBreak_not_exceptional (g : Given) :
    ¬ Exceptional_raw g inconsistentGroup fixtureInv inconsistentBreakCmd := by
  intro h
  have entry : textOf (entryName inconsistentBreakCmd) = "break-pane" := by decide +kernel
  simp [Exceptional_raw, swapsMarkedAcross, entry] at h

theorem inconsistentBreak_orphans_window :
    let out := runPlain fixtureGiven inconsistentGroup fixtureInv inconsistentBreakCmd
    out.isSome ∧ (out.getD default).status = .ok ∧ ¬ WellFormed (out.getD default).state := by
  simp only [inconsistentGroup]
  checkPaneSequence

example :
    let out := (runPlain fixtureGiven inconsistentGroup fixtureInv inconsistentBreakCmd).getD default
    ∃ w ∈ out.state.windows, w.id = 1 ∧ ¬ LinkExists out.state.sessions w.id := by
  simp only [inconsistentGroup]
  checkPaneSequence

theorem run_wellFormed_all_false :
    ¬ (∀ g st inv cmd r, WellFormed st → runPlain g st inv cmd = some r →
      (¬ ∃ given, Exceptional_raw given st inv cmd) → WellFormed r.state) := by
  intro h
  have fails := inconsistentBreak_orphans_window
  cases step : runPlain fixtureGiven inconsistentGroup fixtureInv inconsistentBreakCmd with
  | none => simp [step] at fails
  | some r =>
    have bad : ¬ WellFormed r.state := by simpa [step] using fails.2.2
    exact bad (h _ _ _ _ _ inconsistentGroup_wellFormed step (fun ⟨given, bad⟩ => inconsistentBreak_not_exceptional given bad))

theorem synchronizeGroup_windows (st : State) (s : Session) :
    (synchronizeGroup st s).windows = st.windows := by
  dsimp only [synchronizeGroup]
  split <;> rfl

theorem detachLink_windows (st : State) (s : Session) (i : Nat) :
    (detachLink st s i).windows = st.windows := by
  dsimp only [detachLink]
  split
  · apply synchronizeGroup_windows
  · rfl

theorem breakExisting_registry (g : Given) (original st : State) (inv : Invocation)
    (cmd : Command) (src dst : Session) (sourceIndex index : Nat) (w : Window)
    (p : Pane) (name : Option Bytes) (same : st.windows = original.windows)
    (mem : w ∈ st.windows) (uni : (st.windows.map Window.id).Nodup) :
    (paneRegistry (breakExisting g original st inv cmd src dst sourceIndex index w p name).state).Perm
      (paneRegistry original) := by
  let newDst := attachLink dst ⟨index, w.id⟩ (has cmd 'd')
  let synced := synchronizeGroup st newDst
  have syncedWindows : synced.windows = st.windows := synchronizeGroup_windows _ _
  have renamed (nm : Bytes) :
      (paneRegistry (replaceWindow st { w with name := nm })).Perm (paneRegistry original) := by
    have h : paneRegistry st = paneRegistry original :=
      congrArg (fun ws => (paneOwners ws).map Prod.fst) same
    rw [← h]
    apply replace_preserves_pane_ids
    intro old ho key
    have eq := same_of_mem_nodup_map uni ho mem key
    rw [eq]
  let retargeted := relinkPaneMark synced src.id newDst.id sourceIndex index
  have draft :
      (paneRegistry (match name with
        | none => retargeted
        | some nm => setNumber (replaceWindow retargeted { w with name := nm })
            (.window w.id) "automatic-rename" 0)).Perm (paneRegistry original) := by
    cases name with
    | none => rw [paneRegistry]; change ((paneOwners synced.windows).map Prod.fst).Perm _; rw [syncedWindows, same]; exact .refl _
    | some nm =>
      change ((paneOwners (synced.windows.map fun old => if old.id == w.id then { w with name := nm } else old)).map Prod.fst).Perm _
      rw [syncedWindows]
      exact renamed nm
  have finish (mid : State) (i : Nat) (h : (paneRegistry mid).Perm (paneRegistry original)) :
      (paneRegistry (detachLink mid ((sessionById mid src.id).getD src) i)).Perm (paneRegistry original) := by
    rw [paneRegistry, detachLink_windows]
    exact h
  have orig : (paneRegistry st).Perm (paneRegistry original) := by
    rw [paneRegistry, same]; exact .refl _
  unfold breakExisting
  simp only [Id.run, Pure.pure]
  repeat' first
    | exact orig
    | exact finish _ _ draft
    | (apply printResult_property (P := fun out => (paneRegistry out).Perm (paneRegistry original))
        (.refl _); exact finish _ _ draft)
    | split


theorem breakIndex_windows {st : State} {s : Session} {src dst : Find.FindState}
    {cmd : Command} {mid : State} {next : Session} {old : Nat} {index : Int}
    (h : breakIndex st s src dst cmd = some (mid, next, old, index)) :
    mid.windows = st.windows := by
  dsimp only [breakIndex, Pure.pure] at h
  by_cases shift : (has cmd 'a' || has cmd 'b') = true
  · rw [ite_eq_left shift] at h
    let anchor := (dst.link.map Find.LinkRef.index).getD s.current
    let i := if has cmd 'b' then anchor else anchor + 1
    let free := firstFree s.links i
    by_cases big : (decide (Int.ofNat anchor >= intMax) || decide (Int.ofNat free >= intMax)) = true
    · rw [ite_eq_left big] at h
      contradiction
    · rw [ite_eq_right big] at h
      cases h
      rfl
  · rw [ite_eq_right shift] at h
    cases h
    rfl

theorem breakNew_registry (g : Given) (original st : State) (inv : Invocation)
    (cmd : Command) (dst : Session) (index : Nat) (w : Window) (p : Pane)
    (name : Option Bytes) (wf : WellFormed original) (same : st.windows = original.windows)
    (mem : w ∈ original.windows) (pMem : p ∈ w.panes) :
    (paneRegistry (breakNew g original st inv cmd dst index w p name).state).Perm (paneRegistry original) := by
  have old : (paneRegistry st).Perm (paneRegistry original) := by
    rw [paneRegistry, same]; exact .refl _
  have changed (remaining : Window) (removed : removeTiledPane w p.id = some remaining)
      (new : Window) (single : new.panes = [p]) :
      (paneRegistry (insertWindow (replaceWindow (clearPaneMark (freshWindow st).2 p.id) remaining) new)).Perm
        (paneRegistry original) := by
    have delete := replaceWindow_filters_pane wf mem (List.mem_map_of_mem pMem)
      (removeTiledPane_key removed)
      (removeTiledPane_ids (wf.windowsValid w mem).paneOrder.symm removed)
    let mid := replaceWindow (clearPaneMark (freshWindow st).2 p.id) remaining
    have midIds : paneRegistry mid = (paneRegistry original).filter (· != p.id) := by
      unfold paneRegistry at delete ⊢
      dsimp only [mid, replaceWindow, clearPaneMark, freshWindow]
      rw [same]
      exact delete
    have inserted := (insertOrdered_perm (fun a b : Window => a.id < b.id) new mid.windows).flatMap_right
      (fun w => w.panes.map Pane.id)
    have prepended : (paneRegistry (insertWindow mid new)).Perm (p.id :: paneRegistry mid) := by
      simpa only [paneRegistry, paneOwners_ids, insertWindow, List.flatMap_cons, single, List.map_cons,
        List.map_nil, List.singleton_append] using inserted
    have live : p.id ∈ paneRegistry original := by
      rw [paneRegistry, paneOwners_ids]
      exact List.mem_flatMap.mpr ⟨w, mem, List.mem_map_of_mem pMem⟩
    have unique : (paneRegistry original).Nodup := wf.paneIds
    rw [midIds, ← unique.erase_eq_filter] at prepended
    exact prepended.trans (List.perm_cons_erase live).symm
  unfold breakNew
  simp only [Id.run, Pure.pure]
  split
  · exact old
  · split
    next remaining h =>
      apply printResult_property (P := fun out => (paneRegistry out).Perm (paneRegistry original)) (.refl _)
      rw [setCurrent_state]
      simp only [success, paneRegistry, synchronizeGroup_windows]
      split <;> exact changed remaining h _ rfl
    next => exact .refl _

theorem breakPane_registry (g : Given) {st : State} (inv : Invocation)
    (cmd : Command) (wf : WellFormed st) :
    (paneRegistry (breakPane g st inv cmd).state).Perm (paneRegistry st) := by
  apply withTarget_prop (P := fun out => (paneRegistry out).Perm (paneRegistry st)) (.refl _)
  intro src
  apply withTarget_prop (P := fun out => (paneRegistry out).Perm (paneRegistry st)) (.refl _)
  intro dst
  simp only [Id.run, Pure.pure]
  split
  · exact .refl _
  split
  next w hw =>
    split
    next p hp =>
      split
      next source hs =>
        split
        next target ht =>
          split
          · exact .refl _
          · split
            next mid dst' old i indexEq =>
              have agrees := breakIndex_windows indexEq
              have mem := targetWindow_mem hw
              split
              · exact breakExisting_registry _ _ _ _ _ _ _ _ _ _ _ _ agrees
                  (agrees.symm ▸ mem) (agrees.symm ▸ wf.windowIds)
              · exact breakNew_registry _ _ _ _ _ _ _ _ _ _ wf agrees mem
                  (by cases e : src.pane with
                      | none => simp [e] at hp
                      | some i => exact List.mem_of_find?_eq_some (show paneIn w i = some p by simpa [e] using hp))
            next => exact .refl _
        next => exact .refl _
      next => exact .refl _
    next => exact .refl _
  next => exact .refl _

theorem run_break_registry {g : Given} {st : State} {inv : Invocation} {cmd : Command}
    {r : Step} (wf : WellFormed st) (step : runPlain g st inv cmd = some r)
    (name : textOf (entryName cmd) = "break-pane") :
    (paneRegistry r.state).Perm (paneRegistry st) := by
  obtain ⟨exec, he, rfl⟩ := run_finish step
  rw [name] at he
  cases he
  exact finish_property (P := fun out => (paneRegistry out).Perm (paneRegistry st)) (.refl _)
    (breakPane_registry _ _ _ wf)

theorem registry_prepend_filter {st updated : State} {id : Nat} {w new : Window}
    (wf : WellFormed st) (oldKey : w.id = new.id)
    (keys : (updated.windows.map Window.id).Nodup) (owner : w ∈ updated.windows)
    (live : id ∈ paneRegistry st) (listed : paneRegistry updated = (paneRegistry st).filter (· != id))
    (perm : (new.panes.map Pane.id).Perm (id :: w.panes.map Pane.id)) :
    (paneRegistry (replaceWindow updated new)).Perm (paneRegistry st) := by
  have added : (paneRegistry (replaceWindow updated new)).Perm (id :: paneRegistry updated) := by
    simp only [paneRegistry, paneOwners_ids, replaceWindow]
    exact flatMap_replace_add Window.id (fun w => w.panes.map Pane.id) updated.windows w new id
      keys owner oldKey.symm perm
  have unique : (paneRegistry st).Nodup := wf.paneIds
  rw [listed, ← unique.erase_eq_filter] at added
  exact added.trans (List.perm_cons_erase live).symm

theorem transfer_registry_of_windows {g : Given} {st out : State} {src dst new : Window}
    {p : Pane} {target : Nat} {cmd : Command} {rest : Option Window}
    (wf : WellFormed st) (sm : src ∈ st.windows) (dm : dst ∈ st.windows) (pm : p ∈ src.panes)
    (key : new.id = dst.id)
    (order : new.panes.map Pane.id = Layout.insertPane target p.id (has cmd 'b')
      (dst.layout.paneIds.filter (· != p.id)))
    (remaining : src.id ≠ dst.id → rest = removeTiledPane src p.id ∨ src.panes.length = 1 ∧ rest = none)
    (drop : src.id ≠ dst.id → rest = none → src.panes.length = 1)
    (windows : out.windows = if src.id == dst.id then (replaceWindow st new).windows else
      match rest with
      | none => (removeWindow (replaceWindow st new) src.id).windows
      | some old => (replaceWindow (replaceWindow st new) old).windows) :
    (paneRegistry out).Perm (paneRegistry st) := by
  have oldD := wf.windowsValid dst dm
  have live : p.id ∈ paneRegistry st := by
    rw [paneRegistry, paneOwners_ids]
    exact List.mem_flatMap.mpr ⟨src, sm, List.mem_map_of_mem pm⟩
  by_cases same : src.id = dst.id
  · have eq := same_of_mem_nodup_map wf.windowIds sm dm same
    subst src
    have perm : (new.panes.map Pane.id).Perm (dst.panes.map Pane.id) := by
      rw [order, ← oldD.paneOrder, ← (window_pane_ids_nodup wf dm).erase_eq_filter]
      exact (insertPane_ids _ _ _ _).trans (List.perm_cons_erase (List.mem_map_of_mem pm)).symm
    change ((paneOwners out.windows).map Prod.fst).Perm _
    rw [windows]
    simp only [beq_self_eq_true, ite_true]
    apply replace_preserves_pane_ids
    intro w hw wk
    have eq := same_of_mem_nodup_map wf.windowIds hw dm (wk.trans key)
    simpa [eq] using perm
  · simp only [beq_eq_false_iff_ne.mpr same, Bool.false_eq_true, ite_false] at windows
    have notHere : p.id ∉ dst.panes.map Pane.id := fun hit =>
      same (congrArg Window.id (paneWindow_unique wf sm dm (List.mem_map_of_mem pm) hit))
    have added : (new.panes.map Pane.id).Perm (p.id :: dst.panes.map Pane.id) := by
      rw [order, ← oldD.paneOrder, filter_keep_other notHere]
      exact insertPane_ids _ _ _ _
    cases rest with
    | none =>
      have n := drop same rfl
      obtain ⟨pane, only⟩ := List.length_eq_one_iff.mp n
      have isP : p = pane := by simpa [only] using pm
      subst pane
      let mid := removeWindow st src.id
      have keys := (removeWindow_registry wf.toRegistryWF src.id).windowIds
      have hm : dst ∈ mid.windows := List.mem_filter.mpr ⟨dm, by simpa using Ne.symm same⟩
      have delet : paneRegistry mid = (paneRegistry st).filter (· != p.id) :=
        destroySingleton_registry (g := g) wf sm only
      have perm := registry_prepend_filter wf key.symm keys hm live delet added
      change ((paneOwners out.windows).map Prod.fst).Perm _
      rw [windows]
      exact window_replace_remove_commute st new src.id ▸ perm
    | some old =>
      have removed : removeTiledPane src p.id = some old := by
        rcases remaining same with eq | ⟨_, no⟩
        · exact eq.symm
        · contradiction
      have oldKey := removeTiledPane_key removed
      let mid := replaceWindow st old
      have keys : (mid.windows.map Window.id).Nodup := by
        change (List.map Window.id (st.windows.map fun b => if b.id == old.id then old else b)).Nodup
        rw [map_replace_key Window.id Window.id old st.windows (fun _ _ h => h)]
        exact wf.windowIds
      have hm : dst ∈ mid.windows := by
        apply List.mem_map.mpr
        have neq : dst.id ≠ old.id := fun eq => same (oldKey.symm.trans eq.symm)
        exact ⟨dst, dm, by simp [neq]⟩
      have delet := replaceWindow_filters_pane wf sm (List.mem_map_of_mem pm) oldKey
        (removeTiledPane_ids (wf.windowsValid src sm).paneOrder.symm removed)
      have perm := registry_prepend_filter wf key.symm keys hm live delet added
      have diff : new.id ≠ old.id := fun eq => same (oldKey.symm.trans (eq.symm.trans key))
      change ((paneOwners out.windows).map Prod.fst).Perm _
      rw [windows]
      change ((paneOwners (replaceWindow (replaceWindow st new) old).windows).map Prod.fst).Perm _
      rw [window_replacements_commute st new old diff]
      exact perm

theorem layout_kill_tiles {before after : Layout} {pane : Nat}
    (done : before.exec (.kill pane) = .done after) (tiled : WF before.root) : WF after.root := by
  simp only [Layout.exec, Layout.ofOption] at done
  cases killed : kill pane before.root with
  | none => simp [killed] at done
  | some r =>
    simp only [killed, Option.map_some, Layout.Outcome.done.injEq] at done
    cases done
    exact (kill_spec before.root tiled r killed).1

theorem transferPane_effect (g : Given) {st : State} (cmd : Command) (t : Find.FindState)
    {src dst : Window} {source : Pane} (target : Nat) (after : Layout) (wf : WellFormed st)
    (sm : src ∈ st.windows) (dm : dst ∈ st.windows) (pm : source ∈ src.panes) :
    let out := (transferPane g st cmd t src dst source target after).state
    (paneRegistry out).Perm (paneRegistry st) ∧
      ((WF dst.layout.root → WF after.root) → TilingKept st out) := by
  dsimp only [transferPane, Id.run, Pure.pure]
  have unchanged : (paneRegistry st).Perm (paneRegistry st) ∧
      ((WF dst.layout.root → WF after.root) → TilingKept st st) :=
    ⟨.refl _, fun _ => (Preserves.refl st).geometry⟩
  let order := Layout.insertPane target source.id (has cmd 'b') (dst.layout.paneIds.filter (· != source.id))
  let added := { after with paneOrder := some order }
  let rename := fun i => if i == st.nextPane then source.id else i
  let layoutResult : Option Layout :=
    if src.id == dst.id then
      match added.exec (.kill source.id) with
      | .done closed => some { closed with root := closed.root.mapPaneIds rename, paneOrder := some order }
      | _ => none
    else some { added with root := added.root.mapPaneIds rename }
  generalize he : (if (src.id == dst.id) = true then
      match ({ after with paneOrder := some order } : Layout).exec (.kill source.id) with
      | .done closed => some { closed with
          root := closed.root.mapPaneIds rename
          paneOrder := some order }
      | _ => none
      else some { after with
        root := after.root.mapPaneIds rename
        paneOrder := some order }) = result
  cases result with
  | none => exact unchanged
  | some layout =>
    dsimp only
    have paneOrder : layout.paneOrder = some order := by
      change layoutResult = some layout at he
      dsimp only [layoutResult] at he
      split at he
      · split at he <;> cases he <;> rfl
      · cases he
        rfl
    have layoutWf (wfAfter : WF after.root) : WF layout.root := by
      change layoutResult = some layout at he
      dsimp only [layoutResult] at he
      split at he
      · split at he
        · rename_i closed killed
          cases he
          exact Cell.mapPaneIds_wf _ _ (layout_kill_tiles killed wfAfter)
        · contradiction
      · cases he
        exact Cell.mapPaneIds_wf _ _ wfAfter
    let afterLayout := { layout with next := dst.layout.next }
    let updated := transferLayoutPane dst (manualRefit g st dst afterLayout) source target (has cmd 'b')
    have panes : updated.panes.map Pane.id = order := by
      simp only [updated, transferLayoutPane_ids, (wf.windowsValid dst dm).paneOrder, order]
    have keys : (if transferKeepsFocus cmd dst source.id then (st, updated) else activate st updated source.id).2.id = dst.id := by
      split
      · rfl
      · exact activate_id _ _ _
    have ids : (if transferKeepsFocus cmd dst source.id then (st, updated) else activate st updated source.id).2.panes.map Pane.id = order := by
      split
      · exact panes
      · exact (activate_ids _ _ _).trans panes
    have changedRoot (root : WF after.root) :
        WF (if transferKeepsFocus cmd dst source.id then (st, updated) else activate st updated source.id).2.layout.root := by
      have tiled : WF updated.layout.root := manualRefit_wf g st dst _ (layoutWf root)
      split
      · exact tiled
      · rw [activate_layout]
        exact tiled
    have oldWindows : (if transferKeepsFocus cmd dst source.id then (st, updated) else activate st updated source.id).1.windows = st.windows := by
      split
      · rfl
      · exact activate_windows _ _ _
    generalize hrem : (if src.id == dst.id || src.panes.length == 1 then none else removeTiledPane src source.id) = rest
    by_cases failure : (!(src.id == dst.id) && rest.isNone && src.panes.length != 1) = true
    · rw [ite_eq_left failure]
      exact unchanged
    · rw [ite_eq_right failure]
      have remaining (ne : src.id ≠ dst.id) :
          rest = removeTiledPane src source.id ∨ src.panes.length = 1 ∧ rest = none := by
        by_cases single : src.panes.length = 1
        · exact .inr ⟨single, by simpa [single] using hrem.symm⟩
        · exact .inl (by simpa [ne, single] using hrem.symm)
      have drop (ne : src.id ≠ dst.id) (absent : rest = none) : src.panes.length = 1 := by
        by_cases single : src.panes.length = 1
        · exact single
        · exact False.elim (failure (by simp [absent, ne, single]))
      have finishPair (rem : Option Window)
          (hremMatch : ∀ old', rem = some old' →
            ∃ old, rest = some old ∧ old' = { old with layout := manualRefit g st old old.layout })
          (hremNone : rem = none → rest = none) :
          let pair := if transferKeepsFocus cmd dst source.id then (st, updated) else activate st updated source.id
          let base := replaceWindow (if src.id == dst.id then pair.1 else clearPaneMark pair.1 source.id) pair.2
          let next := if src.id == dst.id then base else
            match rem with
            | none => destroyWindow g base { src with panes := [], tiledZOrder := none, tiledOrderValid := by simp }
            | some w => replaceWindow base w
          let rep := { next with options := Options.reparentPane next.options source.id dst.id }
          (paneRegistry rep).Perm (paneRegistry st) ∧
            ((WF dst.layout.root → WF after.root) → TilingKept st rep) := by
        generalize pairEq : (if transferKeepsFocus cmd dst source.id then (st, updated) else activate st updated source.id) = pair
        rcases pair with ⟨mid, changed⟩
        rw [pairEq] at keys ids oldWindows changedRoot
        dsimp only at keys ids oldWindows changedRoot ⊢
        let base := replaceWindow (if src.id == dst.id then mid else clearPaneMark mid source.id) changed
        let next := if src.id == dst.id then base else
          match rem with
          | none => destroyWindow g base { src with panes := [], tiledZOrder := none, tiledOrderValid := by simp }
          | some w => replaceWindow base w
        have projection : next.windows = if src.id == dst.id then (replaceWindow st changed).windows else
            match rem with
            | none => (removeWindow (replaceWindow st changed) src.id).windows
            | some w => (replaceWindow (replaceWindow st changed) w).windows := by
          have changedWindows : base.windows = (replaceWindow st changed).windows := by
            dsimp only [base, replaceWindow]
            split <;> simp only [clearPaneMark, oldWindows]
          dsimp only [next]
          split
          · exact changedWindows
          · cases rem <;> simp only [destroyWindow, reconcileLinks, removeWindow, replaceWindow, changedWindows]
        refine ⟨?_, ?_⟩
        · cases rem with
          | none =>
            have hNone := hremNone rfl
            apply transfer_registry_of_windows (g := g) (cmd := cmd) (target := target) (rest := none)
              wf sm dm pm keys ids (hNone ▸ remaining) (hNone ▸ drop)
            exact projection
          | some old' =>
            obtain ⟨old, hRestOld, rfl⟩ := hremMatch old' rfl
            have hRegEq : paneRegistry next =
                paneRegistry (if src.id == dst.id then replaceWindow st changed
                  else replaceWindow (replaceWindow st changed) old) := by
              simp only [paneRegistry, paneOwners_ids]
              rw [projection]
              by_cases same : (src.id == dst.id) = true
              · simp [same]
              · simp only [same, Bool.false_eq_true, ite_false, replaceWindow, List.flatMap_map]
                apply flatMap_congr_members
                intro w _
                split <;> split <;> rfl
            change (paneRegistry next).Perm (paneRegistry st)
            rw [hRegEq]
            apply transfer_registry_of_windows (g := g) (cmd := cmd) (target := target) (rest := some old)
              wf sm dm pm keys ids (hRestOld ▸ remaining) (hRestOld ▸ drop)
            split <;> rfl
        intro good
        have destRoot : WF dst.layout.root → WF changed.layout.root := changedRoot ∘ good
        have installed := replaceWindow_geometry wf.windowIds dm keys destRoot
        intro w hw
        change w ∈ next.windows at hw
        rw [projection] at hw
        by_cases same : src.id = dst.id
        · simp only [beq_iff_eq.mpr same, ite_true] at hw
          exact installed w hw
        · simp only [beq_eq_false_iff_ne.mpr same, Bool.false_eq_true, ite_false] at hw
          cases rem with
          | none =>
            exact installed w (List.mem_filter.mp hw).1
          | some old' =>
            obtain ⟨old, hRestOld, rfl⟩ := hremMatch old' rfl
            have h : removeTiledPane src source.id = some old := by
              rcases remaining same with eq | ⟨_, no⟩
              · exact eq.symm.trans hRestOld
              · rw [no] at hRestOld; cases hRestOld
            let refitted : Window := { old with layout := manualRefit g st old old.layout }
            have sourceKey : refitted.id = src.id := show old.id = src.id from removeTiledPane_key h
            have ne : dst.id ≠ src.id := Ne.symm same
            exact replaceTwoWindows_geometry wf.windowIds dm sm ne keys sourceKey
              destRoot (fun hw => manualRefit_wf g st old old.layout (removed_tiled_root hw h)) w hw
      cases hRest : rest with
      | none =>
        have final := finishPair none (by simp) (fun _ => hRest)
        simp only [Option.map_none]
        split
        · split
          · split <;> exact final
          · exact final
        · exact final
      | some old =>
        by_cases hsb : (scrollbarExtraOption g st old).isNone = true
        · simp only [hsb, ite_true, outside]
          exact unchanged
        · have final := finishPair (some { old with layout := manualRefit g st old old.layout })
            (fun _ eq => by cases eq; exact ⟨old, hRest, rfl⟩) (by simp)
          simp only [hsb, Bool.false_eq_true, ite_false, Option.map_some]
          split
          · split
            · split <;> exact final
            · exact final
          · exact final

def TransferSplitSafe (cmd : Command) : Prop :=
  ∀ (l : Layout) pane size, l.StepSafe (splitCommand cmd pane size)

theorem joinOrMove_effect (move : Bool) (g : Given) {st : State} (inv : Invocation)
    (cmd : Command) (wf : WellFormed st) :
    let out := (joinOrMove move g st inv cmd).state
    (paneRegistry out).Perm (paneRegistry st) ∧ (TransferSplitSafe cmd → TilingKept st out) := by
  let P := fun out => (paneRegistry out).Perm (paneRegistry st) ∧ (TransferSplitSafe cmd → TilingKept st out)
  have same : P st := ⟨.refl _, fun _ => (Preserves.refl st).geometry⟩
  apply withTarget_prop (P := P) same
  intro source
  apply withWindow_prop (P := P) same
  intro target dst hd
  simp only [Id.run, Pure.pure]
  have dest := targetWindow_mem hd
  have effect (src : Window) (p : Pane) (t : Nat) (size : Option Size) (layout : Layout)
      (hs : targetWindow st source = some src) (hp : source.pane >>= paneIn src = some p)
      (done : ({ dst.layout with next := st.nextPane, paneOrder := some dst.layout.paneIds } : Layout).exec
        (splitCommand cmd t size) (scrollbarExtra g st dst) = .done layout) :
      P (transferPane g st cmd target src dst p t layout).state := by
    have result := transferPane_effect g cmd target t layout wf (targetWindow_mem hs) dest (paneBound_mem hp)
    refine ⟨result.1, fun safe => result.2 ?_⟩
    intro hw
    have ordinary : has cmd 'f' = false := by
      cases f : has cmd 'f' with
      | false => rfl
      | true =>
        have h := safe dst.layout t size
        simp [splitCommand, f, Layout.StepSafe, Cmd.mayBreakTiling] at h
    have splitDone := done
    simp only [splitCommand, ordinary, Bool.false_eq_true, ite_false, Layout.exec, Layout.ofOption] at splitDone
    cases h : split st.nextPane t (axis cmd) (has cmd 'b') size dst.layout.root with
    | none => simp [h] at splitDone
    | some root =>
      simp only [h, Option.map_some, Layout.Outcome.done.injEq] at splitDone
      have tiled := split_spec dst.layout.root hw _ h
      exact splitDone ▸ tiled.1
  repeat' first | exact same | (apply effect <;> assumption) | split

theorem joinOrMove_wellFormed (move : Bool) (g : Given) {st : State} (inv : Invocation)
    (cmd : Command) (wf : WellFormed st) : WellFormed (joinOrMove move g st inv cmd).state := by
  apply withTarget_prop wf
  intro source
  apply withWindow_prop wf
  intro target dst hd
  simp only [Id.run, Pure.pure]
  have dest := targetWindow_mem hd
  have effect (src : Window) (p : Pane) (t : Nat) (size : Option Size) (layout : Layout)
      (hs : targetWindow st source = some src) (hp : source.pane >>= paneIn src = some p)
      (done : ({ dst.layout with next := st.nextPane, paneOrder := some dst.layout.paneIds } : Layout).exec
        (splitCommand cmd t size) (scrollbarExtra g st dst) = .done layout) :
      WellFormed (transferPane g st cmd target src dst p t layout).state := by
    have sm := targetWindow_mem hs
    have pm := paneBound_mem hp
    by_cases same : src.id = dst.id
    · have equal := same_of_mem_nodup_map wf.windowIds sm dest same
      subst src
      exact transferWithin_wellFormed g cmd target wf dest pm done
    · exact transferAcross_wellFormed g cmd target wf sm dest pm same done
  repeat' first | exact wf | (apply effect <;> assumption) | split

theorem run_transfer_registry {g : Given} {st : State} {inv : Invocation}
    {cmd : Command} {out : Step} (wf : WellFormed st) (step : runPlain g st inv cmd = some out)
    (name : textOf (entryName cmd) = "join-pane" ∨ textOf (entryName cmd) = "move-pane") :
    (paneRegistry out.state).Perm (paneRegistry st) := by
  obtain ⟨exec, he, rfl⟩ := run_finish step
  apply finish_property (P := fun out => (paneRegistry out).Perm (paneRegistry st)) (.refl _)
  rcases name with h | h <;> rw [h] at he <;> cases he
  · exact (joinOrMove_effect false _ _ _ wf).1
  · exact (joinOrMove_effect true _ _ _ wf).1

theorem crossSwap_candidates {st : State} {cmd : Command} {s t : Find.FindState}
    {src dst : Window} {a b : Pane} (different : src.id ≠ dst.id)
    (selected : swapCandidates st cmd s t dst = some (src, a, b)) :
    (has cmd 'D' || has cmd 'U') = false ∧ targetWindow st s = some src ∧
      s.pane >>= paneIn src = some a ∧ t.pane >>= paneIn dst = some b := by
  unfold swapCandidates at selected
  cases ht : t.pane >>= paneIn dst with
  | none => simp [ht] at selected
  | some to =>
    simp only [ht, Option.bind_some] at selected
    cases hs : targetWindow st s with
    | none => simp [hs] at selected
    | some src' =>
      simp only [hs, Option.bind_some] at selected
      cases ha : s.pane.bind (paneIn src') with
      | none => simp [ha] at selected
      | some fromPane =>
        simp [ha] at selected
        by_cases direction : (has cmd 'D' || has cmd 'U') = true
        · have h : has cmd 'D' = true ∨ has cmd 'U' = true := by simpa using direction
          simp only [h, ite_true] at selected
          cases origin : paneIn dst (adjacentId dst.layout.paneIds to.id (has cmd 'D')) with
          | none => simp [origin] at selected
          | some origin =>
            simp [origin] at selected
            exact (different (congrArg Window.id selected.1.symm)).elim
        · have h : ¬ (has cmd 'D' = true ∨ has cmd 'U' = true) :=
            fun yes => direction (by simpa using yes)
          simp only [h, ite_false, Option.some.injEq, Prod.mk.injEq] at selected
          obtain ⟨rfl, rfl, rfl⟩ := selected
          exact ⟨by cases h : has cmd 'D' || has cmd 'U' <;> simp_all, rfl, ha, rfl⟩

theorem swapPane_wellFormed {g : Given} {st : State} {inv : Invocation} {cmd : Command}
    (wf : WellFormed st) :
    WellFormed (swapPane g st inv cmd).state := by
  unfold swapPane withWindow withTarget
  cases hs : resolveTarget g st inv (flag cmd 's') .pane { defaultMarked := true } with
  | found s =>
    simp only
    cases ht : resolveTarget g st inv (flag cmd 't') .pane {} with
    | found t =>
      simp only
      cases hw : targetWindow st t with
      | none => exact wf
      | some dst =>
        dsimp only
        split
        · exact wf
        · rename_i noZ
          change WellFormed ((match swapCandidates st cmd s t dst with
              | none => silentError st
              | some (src, a, b) => applySwap st src dst a b (has cmd 'd')).state)
          cases got : swapCandidates st cmd s t dst with
          | none => exact wf
          | some triple =>
            rcases triple with ⟨src, a, b⟩
            have dm := targetWindow_mem hw
            obtain ⟨sm, am, bm⟩ := swapCandidates_mem dm got
            exact (applySwap_effect wf sm dm am bm _).2.2
    | failed => dsimp only [failedTarget]; split <;> exact wf
    | fatal => exact wf
  | failed => dsimp only [failedTarget]; split <;> exact wf
  | fatal => exact wf


example : WellFormed (swapPane fixtureGiven beforeMarkedSwap fixtureInv markedSwapCmd).state :=
  swapPane_wellFormed beforeMarkedSwap_wellFormed


def TiledSelectionOverflow (g : Given) (st : State) (inv : Invocation) (cmd : Command) : Prop :=
  let name := textOf (entryName cmd)
  (name = "select-layout" ∧ TiledOverflow .select g st inv cmd) ∨
  (name = "next-layout" ∧ TiledOverflow .next g st inv cmd) ∨
  (name = "previous-layout" ∧ TiledOverflow .previous g st inv cmd)

theorem tiledSelectionOverflow_count {g : Given} {st : State} {inv : Invocation} {cmd : Command}
    (overflow : TiledSelectionOverflow g st inv cmd) :
    ∃ w ∈ st.windows, 4294967296 ≤ w.layout.paneIds.length := by
  have tooMany {mode : LayoutSelection} (h : TiledOverflow mode g st inv cmd) :
      ∃ w ∈ st.windows, 4294967296 ≤ w.layout.paneIds.length := by
    obtain ⟨_, w, _, _, resolved, _, _, _, capacity⟩ := h
    refine ⟨w, targetWindow_mem resolved, Nat.le_of_not_gt ?_⟩
    intro count
    exact capacity (ArrangementIds.tiled_capacity_of_count_unwrapped count)
  rcases overflow with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
  all_goals exact tooMany h

def PaneCountsFit (st : State) : Prop :=
  ∀ w ∈ st.windows, w.panes.length < 4294967296

theorem paneCountsFit_no_tiledOverflow {g : Given} {st : State} {inv : Invocation} {cmd : Command}
    (wf : WellFormed st) (counts : PaneCountsFit st) :
    ¬ TiledSelectionOverflow g st inv cmd := by
  intro h
  obtain ⟨w, hw, tooMany⟩ := tiledSelectionOverflow_count h
  rw [← (wf.windowsValid w hw).paneOrder, List.length_map] at tooMany
  exact Nat.not_lt_of_ge tooMany (counts w hw)

theorem paneCountsFit_split_boundary {out : State} {before after : Window}
    (boundary : before.panes.length = 4294967295)
    (live : after ∈ out.windows) (growth : after.panes.length = before.panes.length + 1) :
    ¬ PaneCountsFit out := by
  intro h
  have check := h after live
  rw [growth, boundary] at check
  omega

theorem tiled_count_wrap_early_return :
    wrap32 4294967296 ≤ 1 ∧
      ∀ l : Layout, l.paneIds.length = 4294967296 →
        ∃ root, Preset.tiled.select l.root l.paneIds l.presetOptions = some root ∧
          root.paneIds.length < l.paneIds.length := by
  exact ⟨by decide, fun _ => ArrangementIds.tiled_full_count_result⟩

theorem run_layout_selection_wf {g : Given} {st : State} {inv : Invocation}
    {cmd : Command} {r : Step} (wf : WellFormed st) (step : runPlain g st inv cmd = some r)
    (name : LayoutCommand (textOf (entryName cmd))) (counts : PaneCountsFit st) :
    WellFormed r.state := by
  have fits : ¬ TiledSelectionOverflow g st inv cmd := paneCountsFit_no_tiledOverflow wf counts
  obtain ⟨exec, he, rfl⟩ := run_finish step
  apply finish_property wf
  rcases name with h | h | h <;> rw [h] at he <;> cases he
  · exact (layoutSelection_wellFormed .select _ _ _ wf).mpr (fun over => fits (.inl ⟨h, over⟩))
  · exact (layoutSelection_wellFormed .next _ _ _ wf).mpr (fun over => fits (.inr (.inl ⟨h, over⟩)))
  · exact (layoutSelection_wellFormed .previous _ _ _ wf).mpr (fun over => fits (.inr (.inr ⟨h, over⟩)))

theorem executorName_cases {name : String} {exec : Executor} (h : executor name = some exec) :
    KeepsPanesCommand name ∨ name = "split-window" ∨ name = "kill-pane" ∨ LayoutCommand name ∨
      name = "break-pane" ∨ name = "swap-pane" ∨ name = "join-pane" ∨ name = "move-pane" := by
  unfold executor at h
  repeat' split at h
  all_goals first | contradiction | simp [KeepsPanesCommand, MetadataCommand, LayoutCommand]

def BreakStateAfterIndex (g : Given) (st : State) (inv : Invocation) (cmd : Command) (out : State) : Prop :=
  ∃ source target dst prepared old requested,
    resolveTarget g st inv (flag cmd 's') .pane {} = .found source ∧
    resolveTarget g st inv (flag cmd 't') .window { windowIndex := true } = .found target ∧
    target.session >>= sessionById st = some dst ∧
    breakIndex st dst source target cmd = some (out, prepared, old, requested)

theorem breakStateAfterIndex_wellFormed {g : Given} {st out : State} {inv : Invocation} {cmd : Command}
    (wf : WellFormed st) (h : BreakStateAfterIndex g st inv cmd out) : WellFormed out := by
  obtain ⟨source, target, dst, prepared, old, requested, _, _, hd, h⟩ := h
  have present : dst ∈ st.sessions := by
    cases e : target.session with
    | none => simp [e] at hd
    | some id =>
      exact List.mem_of_find?_eq_some (show sessionById st id = some dst by simpa [e] using hd)
  exact breakIndex_wellFormed wf present h

theorem breakIndex_destination {st mid : State} {s next : Session} {source target : Find.FindState}
    {cmd : Command} {old : Nat} {index : Int} (sm : s ∈ st.sessions)
    (h : breakIndex st s source target cmd = some (mid, next, old, index)) :
    next ∈ mid.sessions := by
  dsimp only [breakIndex, Pure.pure] at h
  by_cases shift : (has cmd 'a' || has cmd 'b') = true
  · rw [ite_eq_left shift] at h
    let anchor := (target.link.map Find.LinkRef.index).getD s.current
    let i := if has cmd 'b' then anchor else anchor + 1
    let free := firstFree s.links i
    by_cases big : (decide (Int.ofNat anchor >= intMax) || decide (Int.ofNat free >= intMax)) = true
    · rw [ite_eq_left big] at h
      contradiction
    · rw [ite_eq_right big] at h
      cases h
      apply List.mem_map.mpr
      refine ⟨s, sm, ?_⟩
      simp [remapLinks]
  · rw [ite_eq_right shift] at h
    cases h
    exact sm

theorem breakPane_wellFormed (g : Given) {st : State} (inv : Invocation)
    (cmd : Command) (wf : WellFormed st) (un : Ungrouped st) :
    WellFormed (breakPane g st inv cmd).state := by
  unfold breakPane withTarget
  split
  · rename_i source sourceFound
    split
    · rename_i target targetFound
      simp only [Id.run, Pure.pure]
      split
      · exact wf
      · rename_i floating
        split
        next w windowFound =>
          split
          next p paneFound =>
            split
            next src srcFound =>
              split
              next dst dstFound =>
                split
                · exact wf
                · rename_i title
                  split
                  next mid prepared old requested indexResult =>
                    have dm : dst ∈ st.sessions := by
                      cases sid : target.session with
                      | none => simp [sid] at dstFound
                      | some id => exact List.mem_of_find?_eq_some (by simpa [sid, sessionById] using dstFound)
                    have middle := breakIndex_wellFormed wf dm indexResult
                    have preparedMem := breakIndex_destination dm indexResult
                    obtain ⟨unMiddle, group⟩ := breakIndex_ungrouped un (un dst dm) indexResult
                    have wm : w ∈ mid.windows :=
                      (breakIndex_windows indexResult).symm ▸ targetWindow_mem windowFound
                    let ix := if requested < 0 then
                      firstFree prepared.links (number g mid (.session prepared.id) "base-index").toNat
                      else requested.toNat
                    split
                    · exact breakExisting_wellFormed g st mid inv cmd src prepared old ix w p _
                        wf middle unMiddle preparedMem wm
                    · rename_i more
                      exact breakNew_wellFormed g st mid inv cmd ix _ wf middle preparedMem group
                        wm
                        (paneBound_mem paneFound) (by simpa using more)
                  next => exact wf
              next => exact wf
            next => exact wf
          next => exact wf
        next => exact wf
    · dsimp only [failedTarget]; split <;> exact wf
    · exact wf
  · dsimp only [failedTarget]; split <;> exact wf
  · exact wf

theorem run_wellFormed_all_raw {g : Given} {st : State} {inv : Invocation} {cmd : Command} {r : Step}
    (wf : WellFormed st) (_ungrouped : Ungrouped st) (counts : PaneCountsFit st)
    (step : runPlain g st inv cmd = some r) : WellFormed r.state := by
  by_cases same : r.state = st
  · rw [same]
    exact wf
  obtain ⟨exec, entry, _⟩ := run_finish step
  rcases executorName_cases entry with kept | split | kill | arrange | breaking | swap | join | move
  · exact (run_keeps_panes_preserves wf step kept).wf wf
  · exact (run_split_effect wf step split).valid
  · obtain ⟨exec, he, rfl⟩ := run_finish step
    rw [kill] at he
    cases he
    exact finish_property wf (killPane_wellFormed wf)
  · exact run_layout_selection_wf wf step arrange counts
  · obtain ⟨exec, he, rfl⟩ := run_finish step
    rw [breaking] at he
    cases he
    exact finish_property wf (breakPane_wellFormed _ _ _ wf _ungrouped)
  · obtain ⟨exec, he, rfl⟩ := run_finish step
    rw [swap] at he
    cases he
    exact finish_property wf (swapPane_wellFormed wf)
  · obtain ⟨exec, he, rfl⟩ := run_finish step
    rw [join] at he
    cases he
    exact finish_property wf (joinOrMove_wellFormed false _ _ _ wf)
  · obtain ⟨exec, he, rfl⟩ := run_finish step
    rw [move] at he
    cases he
    exact finish_property wf (joinOrMove_wellFormed true _ _ _ wf)

def PaneRegistryDelta (st out : State) (cmd : Command) : Prop :=
  (paneRegistry out).Perm (paneRegistry st) ∨
    (textOf (entryName cmd) = "split-window" ∧
      (paneRegistry out).Perm (st.nextPane :: paneRegistry st)) ∨
    (textOf (entryName cmd) = "kill-pane" ∧
      ((has cmd 'a' = false ∧ ∃ pane ∈ paneRegistry st,
          paneRegistry out = (paneRegistry st).filter (· != pane)) ∨
        (has cmd 'a' = true ∧ ∃ w ∈ st.windows, ∃ keep ∈ w.panes.map Pane.id,
          ∃ gone : List Nat, (∀ id ∈ gone, id ∈ w.panes.map Pane.id ∧ id ≠ keep) ∧
            paneRegistry out = (paneRegistry st).filter (fun id => !gone.contains id))))

theorem run_panes_changed_raw {g : Given} {st : State} {inv : Invocation} {cmd : Command} {r : Step}
    (wf : WellFormed st)
    (step : runPlain g st inv cmd = some r) :
    PaneRegistryDelta st r.state cmd := by
  unfold PaneRegistryDelta
  obtain ⟨exec, entry, _⟩ := run_finish step
  rcases executorName_cases entry with family | split | name | arrange | broken | swap | moving
  · exact .inl (run_keeps_panes_preserves wf step family).panes
  · exact (run_split_effect wf step split).panes.elim Or.inl (fun ids => .inr (.inl ⟨split, ids⟩))
  · cases a : has cmd 'a' with
    | false =>
      rcases run_single_kill_delta wf step name a with same | removed
      · exact .inl (same ▸ .refl _)
      · exact .inr (.inr ⟨name, .inl ⟨rfl, removed⟩⟩)
    | true =>
      rcases run_kill_a_result wf step name a with same | ⟨w, hw, keep, hk, effect⟩
      · exact .inl (same ▸ .refl _)
      · exact .inr (.inr ⟨name, .inr ⟨rfl, w, hw, keep, hk, effect.removed⟩⟩)
  · exact .inl (run_arrangement_registry wf step arrange)
  · exact .inl (run_break_registry wf step broken)
  · obtain ⟨exec, he, rfl⟩ := run_finish step
    rw [swap] at he
    cases he
    exact .inl (finish_property (P := fun out => (paneRegistry out).Perm (paneRegistry st))
      (.refl _) (swapPane_geometry_registry _ _ _ wf).2)

  · exact .inl (run_transfer_registry wf step moving)

theorem split_stepSafe_iff (l : Layout) (cmd : Command) (pane : Nat) (size : Option Size) :
    l.StepSafe (splitCommand cmd pane size) ↔ has cmd 'f' = false := by
  cases h : has cmd 'f' <;> simp [splitCommand, h, Layout.StepSafe, Cmd.mayBreakTiling]

theorem transfer_splitSafe_iff (cmd : Command) :
    TransferSplitSafe cmd ↔ has cmd 'f' = false := by
  constructor
  · intro h
    exact (split_stepSafe_iff (Layout.init 1 1) cmd 0 none).mp (h _ _ _)
  · intro h l pane size
    exact (split_stepSafe_iff l cmd pane size).mpr h

def LayoutCommandSafe (g : Given) (st : State) (inv : Invocation) (cmd : Command) : Prop :=
  let name := textOf (entryName cmd)
  (name = "select-layout" ∧ ArrangementSafe .select g st inv cmd) ∨
  (name = "next-layout" ∧ ArrangementSafe .next g st inv cmd) ∨
  (name = "previous-layout" ∧ ArrangementSafe .previous g st inv cmd)

theorem run_arrangement_geometry {g : Given} {st : State} {inv : Invocation} {cmd : Command}
    {r : Step} (wf : WellFormed st) (step : runPlain g st inv cmd = some r)
    (condition : LayoutCommandSafe g st inv cmd) : TilingKept st r.state := by
  obtain ⟨exec, he, rfl⟩ := run_finish step
  apply finish_property (P := TilingKept st) (Preserves.refl _).geometry
  rcases condition with ⟨name, safe⟩ | ⟨name, safe⟩ | ⟨name, safe⟩ <;> rw [name] at he <;> cases he
  · exact arrangeLayout_geometry .select _ _ _ wf safe
  · exact arrangeLayout_geometry .next _ _ _ wf safe
  · exact arrangeLayout_geometry .previous _ _ _ wf safe

def SurvivingTiling (before after : State) : Prop :=
  ∀ old ∈ before.windows, ∀ new ∈ after.windows,
    old.id = new.id → WF old.layout.root → WF new.layout.root

theorem TilingKept.surviving {st out : State} (h : TilingKept st out)
    (unique : (st.windows.map Window.id).Nodup) : SurvivingTiling st out := by
  intro old ho new hn key tilted
  obtain ⟨prior, hm, id, root⟩ := h new hn
  have eq := same_of_mem_nodup_map unique hm ho (id.trans key.symm)
  exact root (eq.symm ▸ tilted)

theorem breakExisting_tiling (g : Given) (original st : State) (inv : Invocation)
    (cmd : Command) (src dst : Session) (sourceIndex index : Nat) (w : Window)
    (p : Pane) (name : Option Bytes) (same : st.windows = original.windows)
    (mem : w ∈ original.windows) (wf : WellFormed original) :
    TilingKept original (breakExisting g original st inv cmd src dst sourceIndex index w p name).state := by
  let newDst := attachLink dst ⟨index, w.id⟩ (has cmd 'd')
  let synced := synchronizeGroup st newDst
  have syncedWindows : synced.windows = st.windows := synchronizeGroup_windows _ _
  have unchanged (mid : State) (eq : mid.windows = original.windows) : TilingKept original mid := by
    intro w h
    exact ⟨w, eq ▸ h, rfl, id⟩
  have renamed (nm : Bytes) :
      TilingKept original (replaceWindow original { w with name := nm }) :=
    replaceWindow_geometry (new := { w with name := nm }) wf.windowIds mem rfl id
  let retargeted := relinkPaneMark synced src.id newDst.id sourceIndex index
  have draft :
      TilingKept original (match name with
        | none => retargeted
        | some nm => setNumber (replaceWindow retargeted { w with name := nm })
            (.window w.id) "automatic-rename" 0) := by
    cases name with
    | none => exact unchanged _ (syncedWindows.trans same)
    | some nm =>
      intro new hn
      change new ∈ (synced.windows.map fun old => if old.id == w.id then { w with name := nm } else old) at hn
      rw [syncedWindows, same] at hn
      exact renamed nm new hn
  have finish (mid : State) (i : Nat) (h : TilingKept original mid) :
      TilingKept original (detachLink mid ((sessionById mid src.id).getD src) i) := by
    intro old ho
    rw [detachLink_windows] at ho
    exact h old ho
  unfold breakExisting
  simp only [Id.run, Pure.pure]
  repeat' first
    | exact unchanged _ same
    | exact finish _ _ draft
    | (apply printResult_property (P := TilingKept original) (Preserves.refl _).geometry;
        exact finish _ _ draft)
    | split

theorem breakNew_tiling (g : Given) (original st : State) (inv : Invocation)
    (cmd : Command) (dst : Session) (index : Nat) (w : Window) (p : Pane)
    (name : Option Bytes) (wf : WellFormed original) (same : st.windows = original.windows)
    (counter : st.nextWindow = original.nextWindow) (mem : w ∈ original.windows) :
    SurvivingTiling original (breakNew g original st inv cmd dst index w p name).state := by
  have unchanged (mid : State) (eq : mid.windows = original.windows) : SurvivingTiling original mid := by
    intro old ho new hn key tiled
    have same := same_of_mem_nodup_map wf.windowIds ho (eq ▸ hn) key
    exact same ▸ tiled
  have altered (remaining : Window) (h : removeTiledPane w p.id = some remaining)
      (new : Window) (id : new.id = st.nextWindow) :
      SurvivingTiling original (insertWindow (replaceWindow (clearPaneMark (freshWindow st).2 p.id) remaining) new) := by
    have previous := replaceWindow_geometry wf.windowIds mem (removeTiledPane_key h)
      (fun hw => removed_tiled_root hw h)
    have core := previous.surviving wf.windowIds
    intro old ho out hm key tiled
    have perm := insertOrdered_perm (fun a b : Window => a.id < b.id) new
      (replaceWindow (clearPaneMark (freshWindow st).2 p.id) remaining).windows
    rcases List.mem_cons.mp (perm.mem_iff.mp hm) with hnew | held
    · have impossible := wf.windowBound old ho
      rw [key, hnew, id, counter] at impossible
      exact (Nat.lt_irrefl _ impossible).elim
    · apply core old ho out _ key tiled
      change out ∈ (st.windows.map fun w => if w.id == remaining.id then remaining else w) at held
      rw [same] at held
      exact held
  unfold breakNew
  simp only [Id.run, Pure.pure]
  split
  · exact unchanged _ same
  · split
    next remaining h =>
      apply printResult_property (P := SurvivingTiling original) (unchanged _ rfl)
      rw [setCurrent_state]
      unfold SurvivingTiling
      simp only [success, synchronizeGroup_windows]
      split <;> exact altered remaining h _ rfl
    next => exact unchanged _ rfl

theorem breakIndex_counter {st : State} {s : Session} {src dst : Find.FindState}
    {cmd : Command} {mid : State} {next : Session} {old : Nat} {index : Int}
    (h : breakIndex st s src dst cmd = some (mid, next, old, index)) :
    mid.nextWindow = st.nextWindow := by
  dsimp only [breakIndex, Pure.pure] at h
  by_cases shift : (has cmd 'a' || has cmd 'b') = true
  · rw [ite_eq_left shift] at h
    let anchor := (dst.link.map Find.LinkRef.index).getD s.current
    let i := if has cmd 'b' then anchor else anchor + 1
    let free := firstFree s.links i
    by_cases big : (decide (Int.ofNat anchor >= intMax) || decide (Int.ofNat free >= intMax)) = true
    · rw [ite_eq_left big] at h
      contradiction
    · rw [ite_eq_right big] at h
      cases h
      rfl
  · rw [ite_eq_right shift] at h
    cases h
    rfl

theorem breakPane_tiling (g : Given) {st : State} (inv : Invocation)
    (cmd : Command) (wf : WellFormed st) :
    SurvivingTiling st (breakPane g st inv cmd).state := by
  have unchanged := (Preserves.refl st).geometry.surviving wf.windowIds
  apply withTarget_prop (P := SurvivingTiling st) unchanged
  intro src
  apply withTarget_prop (P := SurvivingTiling st) unchanged
  intro dst
  simp only [Id.run, Pure.pure]
  split
  · exact unchanged
  split
  next w hw =>
    split
    next p hp =>
      split
      next source hs =>
        split
        next target ht =>
          split
          · exact unchanged
          · split
            next mid dst' old i indexEq =>
              have windows := breakIndex_windows indexEq
              have counter := breakIndex_counter indexEq
              have mem := targetWindow_mem hw
              split
              · exact (breakExisting_tiling _ _ _ _ _ _ _ _ _ _ _ _ windows mem wf).surviving wf.windowIds
              · exact breakNew_tiling _ _ _ _ _ _ _ _ _ _ wf windows counter mem
            next => exact unchanged
        next => exact unchanged
      next => exact unchanged
    next => exact unchanged
  next => exact unchanged

def paneLayoutView (st : State) : List (Nat × Cell) :=
  st.windows.map fun w => (w.id, w.layout.root)

theorem same_layout_view {st out : State} (wf : WellFormed st)
    (h : paneLayoutView out = paneLayoutView st) : SurvivingTiling st out := by
  intro old ho new hn equality tiled
  have listed : (new.id, new.layout.root) ∈ paneLayoutView out := List.mem_map_of_mem hn
  rw [h] at listed
  obtain ⟨w, hw, look⟩ := List.mem_map.mp listed
  have key : w.id = new.id := congrArg Prod.fst look
  have same := same_of_mem_nodup_map wf.windowIds hw ho (key.trans equality.symm)
  subst w
  have roots : old.layout.root = new.layout.root := congrArg Prod.snd look
  rw [← roots]
  exact tiled

def PaneStepSafe_raw (g : Given) (st : State) (inv : Invocation) (cmd : Command) : Prop :=
  let name := textOf (entryName cmd)
  ((name = "split-window" ∨ name = "join-pane" ∨ name = "move-pane") → TransferSplitSafe cmd) ∧
    (LayoutCommand name → LayoutCommandSafe g st inv cmd)

theorem run_tiles_all_raw {g : Given} {st : State} {inv : Invocation} {cmd : Command} {r : Step}
    (wf : WellFormed st)
    (step : runPlain g st inv cmd = some r) (safe : PaneStepSafe_raw g st inv cmd) :
    SurvivingTiling st r.state := by
  have unchanged := (Preserves.refl st).geometry.surviving wf.windowIds
  obtain ⟨exec, entry, _⟩ := run_finish step
  rcases executorName_cases entry with kept | split | kill | arrange | breaking | swap | join | move
  · exact (run_keeps_panes_preserves wf step kept).geometry.surviving wf.windowIds
  · have ordinary := (split_stepSafe_iff (Layout.init 1 1) cmd 0 none).mp
      (safe.1 (.inl split) _ _ _)
    exact ((run_split_effect wf step split).geometry ordinary).surviving wf.windowIds
  · cases a : has cmd 'a' with
    | false =>
      exact (run_local_tiles wf step (.inr (.inl ⟨kill, a⟩))).surviving wf.windowIds
    | true =>
      rcases run_kill_a_result wf step kill a with same | ⟨_, _, _, _, effect⟩
      · rw [same]
        exact unchanged
      · exact effect.geometry.surviving wf.windowIds
  · exact (run_arrangement_geometry wf step (safe.2 arrange)).surviving wf.windowIds
  · obtain ⟨exec, he, rfl⟩ := run_finish step
    rw [breaking] at he
    cases he
    exact finish_property (P := SurvivingTiling st) unchanged (breakPane_tiling _ _ _ wf)
  · obtain ⟨exec, he, rfl⟩ := run_finish step
    rw [swap] at he
    cases he
    exact (finish_property (P := TilingKept st) (Preserves.refl _).geometry
      (swapPane_geometry _ _ _ wf)).surviving wf.windowIds
  · have fits := safe.1 (.inr (.inl join))
    obtain ⟨exec, he, rfl⟩ := run_finish step
    rw [join] at he
    cases he
    exact (finish_property (P := TilingKept st) (Preserves.refl _).geometry
      ((joinOrMove_effect false _ _ _ wf).2 fits)).surviving wf.windowIds
  · have fits := safe.1 (.inr (.inr move))
    obtain ⟨exec, he, rfl⟩ := run_finish step
    rw [move] at he
    cases he
    exact (finish_property (P := TilingKept st) (Preserves.refl _).geometry
      ((joinOrMove_effect true _ _ _ wf).2 fits)).surviving wf.windowIds

def singletonWithEmptyCell : State :=
  let w := (windowById fixtureState 0).getD default
  let layout := { w.layout with root := .node .lr 81 25 [.pane 0 81 25, .node .lr 0 25 []] }
  replaceWindow fixtureState { w with layout }

example :
    let g : Given := { fixtureGiven with find := { fixtureGiven.find with neighbor := fun _ _ _ => some 99 } }
    let cmd := ((directArgv ["kill-pane", "-a", "-t", "s:0.{left-of}"]).toOption.bind List.head?).getD default
    let step := (runPlain g singletonWithEmptyCell fixtureInv cmd).getD default
    WellFormed singletonWithEmptyCell ∧ Ungrouped singletonWithEmptyCell ∧
      step.status = .error ∧ WellFormed step.state := by
  simp only [Ungrouped]
  decide +kernel

def smallTiledState : State :=
  let w := (windowById fixtureState 0).getD default
  let layout := Layout.init 20 5
  replaceWindow fixtureState { w with layout, focus := Focus.init layout }

def beforeFullTilingLoss : State :=
  (sequenceWith directArgv
    [["split-window", "-fvd", "-l", "1"], ["split-window", "-hd", "-t", "%0"],
      ["split-window", "-vd", "-t", "%0"]] smallTiledState fixtureInv).state

def lastFullSplit : Command :=
  ((directArgv ["split-window", "-fhd", "-t", "%0"]).toOption.bind List.head?).getD default

theorem full_split_not_stepSafe : ¬ TransferSplitSafe lastFullSplit := by
  rw [transfer_splitSafe_iff]
  decide +kernel

theorem full_split_loses_tiling :
    let before := beforeFullTilingLoss
    let after := (runPlain fixtureGiven before fixtureInv lastFullSplit).getD default
    WellFormed before ∧
      WF ((windowById before 0).getD default).layout.root ∧ after.status = .ok ∧
      ¬ WF ((windowById after.state 0).getD default).layout.root := by
  decide +kernel

def singletonTransferSource : State :=
  let st := fixtureState
  let p := paneWithProcess fixtureGiven 1
  let root : Cell := .node .lr 81 25 [.pane 1 81 25, .node .lr 0 25 []]
  let window : Window := {
    id := 1
    name := bytes "source"
    layout := { Layout.init 81 25 with root, next := 2, paneOrder := some [1] }
    focus := ⟨1, []⟩
    panes := [p] }
  let session := (sessionById st 0).getD default
  let st := replaceSession (insertWindow st window) { session with links := session.links ++ [⟨4, 1⟩] }
  { st with
    nextWindow := 2
    nextPane := 2
    options := Options.addPane (Options.addWindow st.options 1) 1 1 }

example :
    let command := ((directArgv ["join-pane", "-ds", "%1", "-t", "%0"]).toOption.bind List.head?).getD default
    let step := (runPlain fixtureGiven singletonTransferSource fixtureInv command).getD default
    WellFormed singletonTransferSource ∧ step.status = .ok ∧
      (windowById step.state 1).isNone ∧ WellFormed step.state := by
  decide +kernel

def Plain_raw (st : State) (cmd : Command) : Prop :=
  textOf (entryName cmd) ≠ "swap-pane" ∨ st.marked = none ∨
    has cmd 'Z' = true ∨ has cmd 'D' = true ∨ has cmd 'U' = true

instance (st : State) (cmd : Command) : Decidable (Plain_raw st cmd) := by
  unfold Plain_raw
  infer_instance

theorem not_exceptional_of_raw {g : Given} {st : State} {inv : Invocation} {cmd : Command}
    (_plain : Plain_raw st cmd) : ¬ Exceptional_raw g st inv cmd := id

theorem run_wellFormed_of_plain_raw {g : Given} {st : State} {inv : Invocation} {cmd : Command} {r : Step}
    (wf : WellFormed st) (ungrouped : Ungrouped st) (counts : PaneCountsFit st)
    (step : runPlain g st inv cmd = some r) (_plain : Plain_raw st cmd) : WellFormed r.state :=
  run_wellFormed_all_raw wf ungrouped counts step

theorem run_panes_changed_of_plain_raw {g : Given} {st : State} {inv : Invocation}
    {cmd : Command} {r : Step}
    (wf : WellFormed st)
    (step : runPlain g st inv cmd = some r) (_plain : Plain_raw st cmd) :
    PaneRegistryDelta st r.state cmd :=
  run_panes_changed_raw wf step

theorem run_tiles_of_plain_raw {g : Given} {st : State} {inv : Invocation} {cmd : Command} {r : Step}
    (wf : WellFormed st)
    (step : runPlain g st inv cmd = some r) (_plain : Plain_raw st cmd) (safe : PaneStepSafe_raw g st inv cmd) :
    SurvivingTiling st r.state :=
  run_tiles_all_raw wf step safe

theorem run_panes_changed_or_exceptional_raw {g : Given} {st : State} {inv : Invocation}
    {cmd : Command} {r : Step}
    (wf : WellFormed st)
    (step : runPlain g st inv cmd = some r) :
    PaneRegistryDelta st r.state cmd ∨ Exceptional_raw g st inv cmd :=
  .inl (run_panes_changed_raw wf step)

theorem run_tiles_or_exceptional_raw {g : Given} {st : State} {inv : Invocation}
    {cmd : Command} {r : Step}
    (wf : WellFormed st)
    (step : runPlain g st inv cmd = some r) (safe : PaneStepSafe_raw g st inv cmd) :
    SurvivingTiling st r.state ∨ Exceptional_raw g st inv cmd :=
  .inl (run_tiles_all_raw wf step safe)

example :
    let st := { fixtureState with marked := some ⟨0, 0, 0⟩ }
    let r := sequenceWith directArgv [["break-pane", "-d", "-s", "%0", "-t", "s:4"]] st fixtureInv
    r.status = .ok ∧ r.state.marked = some ⟨0, 4, 0⟩ ∧
      (sessionById r.state 0).map (·.links) = some [⟨4, 0⟩] ∧
      (sessionById r.state 0).map (·.current) = some 4 ∧
      (sessionById r.state 0).map (·.lastWindows) = some [] ∧
      r.state.windows.map (fun w => (w.id, w.panes)) = st.windows.map (fun w => (w.id, w.panes)) ∧
      WellFormed r.state := by
  decide +kernel

example :
    let st := fixtureState
    let dst := workedSession 1 "other" 0 0 0
    let st := { insertSession st dst with
      nextSession := 2
      options := Options.addSession st.options 1
      marked := some ⟨0, 0, 0⟩ }
    let r := sequenceWith directArgv [["break-pane", "-s", "s:0.0", "-t", "other:4"]] st fixtureInv
    r.status = .ok ∧ r.state.marked = none ∧ (sessionById r.state 0).isNone ∧
      (sessionById r.state 1).map (·.links) = some [⟨0, 0⟩, ⟨4, 0⟩] ∧
      (sessionById r.state 1).map (·.current) = some 4 ∧
      (r.state.clients.head?.bind (·.session)) = some 1 ∧
      r.state.windows.map (fun w => (w.id, w.panes)) = st.windows.map (fun w => (w.id, w.panes)) ∧
      WellFormed r.state := by
  decide +kernel

def plainScene (st : State) (inv : Invocation) : List (List String) → Bool
  | [] => decide (WellFormed st)
  | argv :: rest =>
    match directArgv argv with
    | .ok [cmd] =>
      match runPlain fixtureGiven st inv cmd with
      | some r => decide (Plain_raw st cmd) && r.status == .ok && decide (WellFormed st) &&
          plainScene r.state { inv with current := r.current.getD inv.current } rest
      | none => false
    | _ => false

example : plainScene fixtureState fixtureInv
    [["split-window", "-hd"], ["split-window", "-vd", "-t", "%0"],
     ["swap-pane", "-s", "%0", "-t", "%1"], ["kill-pane", "-t", "%2"]] = true := by
  decide +kernel

example : plainScene fixtureState fixtureInv
    [["split-window", "-hd"], ["break-pane", "-ds", "%1", "-t", "s:4"],
     ["join-pane", "-ds", "%1", "-t", "%0"]] = true := by
  decide +kernel

example : plainScene fixtureState fixtureInv
    [["split-window", "-hd"], ["rotate-window", "-D"], ["select-layout", "tiled"]] = true := by
  decide +kernel

end Tmuxspec.Server.Panes
