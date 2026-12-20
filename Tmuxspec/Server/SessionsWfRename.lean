import Tmuxspec.Server.SessionsWfCommon

namespace Tmuxspec.Server.Sessions

theorem perm_cons_filter_key {xs : List α} (key : α → Nat) {a : α}
    (mem : a ∈ xs) (unique : (xs.map key).Nodup) :
    (a :: xs.filter (fun x => key x != key a)).Perm xs := by
  induction xs with
  | nil => simp at mem
  | cons b bs ih =>
    obtain ⟨notTail, tail⟩ := List.nodup_cons.mp unique
    rcases List.mem_cons.mp mem with rfl | inTail
    · have all : bs.filter (fun x => key x != key a) = bs := by
        apply List.filter_eq_self.mpr
        intro x hx
        have no : key x ≠ key a := fun eq =>
          notTail (eq ▸ List.mem_map_of_mem (f := key) hx)
        simp [no]
      simp [all]
    · have neg : key b ≠ key a := fun eq =>
        notTail (eq.symm ▸ List.mem_map_of_mem (f := key) inTail)
      simpa [neg] using (List.Perm.swap b a _).trans ((ih inTail tail).cons b)

theorem renameSessionRegistry_wellFormed {st : State} {s : Session} {name : Bytes}
    (wf : WellFormed st) (member : s ∈ st.sessions)
    (unused : sessionByName st name = none) :
    WellFormed (insertSession (removeSession st s.id) { s with name }) := by
  let renamed := { s with name }
  let result := insertSession (removeSession st s.id) renamed
  have perm : result.sessions.Perm (renamed :: (removeSession st s.id).sessions) :=
    insertOrdered_perm (fun a b : Session => List.Lex (· < ·) a.name b.name) _ _
  have old : (s :: (removeSession st s.id).sessions).Perm st.sessions :=
    perm_cons_filter_key Session.id member wf.sessionIds
  have ids : (result.sessions.map Session.id).Perm (st.sessions.map Session.id) :=
    (perm.map Session.id).trans (old.map Session.id)
  have keeps (a : Session) (ha : a ∈ st.sessions) :
      ∃ b ∈ result.sessions, b.id = a.id ∧ b.links = a.links := by
    by_cases h : a.id = s.id
    · have eq := registryId_inj Session.id wf.sessionIds ha member h
      subst a
      exact ⟨renamed, perm.mem_iff.mpr (by simp), rfl, rfl⟩
    · exact ⟨a, perm.mem_iff.mpr (List.mem_cons_of_mem _ (by simp [removeSession, ha, h])), rfl, rfl⟩
  have originates (b : Session) (hb : b ∈ result.sessions) :
      ∃ a ∈ st.sessions, a.id = b.id ∧ a.links = b.links := by
    rcases List.mem_cons.mp (perm.mem_iff.mp hb) with rfl | hb
    · exact ⟨s, member, rfl, rfl⟩
    · exact ⟨b, (List.mem_filter.mp hb).1, rfl, rfl⟩
  have registry : RegistryWF result := by
    apply insertSession_registry (removeSession_registry wf.toRegistryWF s.id)
    · simp [removeSession, List.mem_map, renamed]
    · exact wf.sessionBound s member
    · intro a ha
      exact find_none_key unused a (List.mem_filter.mp ha).1
    · exact { wf.sessionsValid s member with }
  refine ⟨registry, ?_, ⟨wf.optionsMatch.sessions.trans ids.symm, wf.optionsMatch.windows,
    wf.optionsMatch.panes⟩⟩
  constructor
  · intro b hb l hl
    obtain ⟨a, ha, _, links⟩ := originates b hb
    exact wf.linkWindows a ha l (links ▸ hl)
  · intro w hw
    obtain ⟨s, hs, l, hl, eq⟩ := wf.windowLinks w hw
    obtain ⟨a, ha, _, links⟩ := keeps s hs
    exact ⟨a, ha, l, links ▸ hl, eq⟩
  · intro c hc sid eq
    obtain ⟨s, hs, sidEq⟩ := wf.clientSessions c hc sid eq
    obtain ⟨a, ha, id, _⟩ := keeps s hs
    exact ⟨a, ha, id.trans sidEq⟩
  · intro m hm
    obtain ⟨s, hs, l, hl, w, hw, sid, idx, wid, pane⟩ := wf.markedPane m hm
    obtain ⟨a, ha, id, links⟩ := keeps s hs
    exact ⟨a, ha, l, links ▸ hl, w, hw, id.trans sid, idx, wid, pane⟩

theorem renameSession_preserved (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (wf : WellFormed st) : Preserved st cmd (renameSession g st inv cmd) := by
  unfold renameSession
  apply finish_preserved wf
  refine (resolve_outcomes ..).bind fun target _ => ?_
  refine (resolvedSession_outcomes st target).bind fun s mem => ?_
  refine (nameArgument_outcomes ..).bind fun name _ => ?_
  split
  · exact ok_preserved st cmd wf rfl
  · cases found : sessionByName st name with
    | some _ =>
      simp only [Option.isSome_some, ite_true]
      exact Or.inl ⟨_, _, rfl⟩
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, ite_false]
      exact ok_preserved st cmd (renameSessionRegistry_wellFormed wf mem found) rfl

theorem renameWindow_preserved (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (wf : WellFormed st) : Preserved st cmd (renameWindow g st inv cmd) := by
  unfold renameWindow
  apply finish_preserved wf
  refine (resolve_outcomes ..).bind fun target _ => ?_
  refine (resolvedWindow_outcomes st target).bind fun w mem => ?_
  refine (nameArgument_outcomes ..).bind fun name _ => ?_
  exact ok_preserved st cmd (renameWindowState_wellFormed wf mem name) rfl

end Tmuxspec.Server.Sessions
