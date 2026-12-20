import Tmuxspec.Server.SessionsWfCommon

namespace Tmuxspec.Server.Sessions

theorem nextIndex_link {s : Session} {prev alertsOnly : Bool} {i : Nat}
    (eq : nextIndex s prev alertsOnly = some i) : ∃ l ∈ s.links, l.index = i := by
  unfold nextIndex at eq
  let ordered := if prev then s.links.reverse else s.links
  let links := if alertsOnly then ordered.filter (fun link =>
    ((s.linkAlerts.lookup link.index).getD 0 &&& 7) != 0) else ordered
  change ((_ : Option Winlink).orElse (fun () => links.head?)).map Winlink.index = some i at eq
  have member : ∀ w ∈ links, w ∈ s.links := by
    intro w h
    have orderedMember : w ∈ ordered := by
      cases alertsOnly with
      | false => exact h
      | true => exact (List.mem_filter.mp h).1
    cases prev <;> simpa [ordered] using orderedMember
  generalize hitEq : links.find? (fun l =>
    if prev then l.index < s.current else s.current < l.index) = hit at eq
  cases hit with
  | some l =>
    exact ⟨l, member l (List.mem_of_find?_eq_some hitEq), Option.some.inj eq⟩
  | none =>
    cases head : links.head? with
    | none => simp [head] at eq
    | some l => exact ⟨l, member l (List.mem_of_head? head), by simpa [head] using eq⟩

theorem lastIndex_link {s : Session} {i : Nat} (valid : s.Valid)
    (eq : lastIndex s = some i) : ∃ l ∈ s.links, l.index = i := by
  have head : s.lastWindows.head? = some i := (Option.filter_eq_some_iff.mp eq).1
  exact valid.lastWindows.2 i (List.mem_of_head? head)

theorem navigationRaw_preserved (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (name : Bytes) (wf : WellFormed st) : Preserved st cmd (navigationRaw g st inv cmd name) := by
  unfold navigationRaw
  apply finish_preserved wf
  refine (resolve_outcomes ..).bind fun target _ => ?_
  refine (resolvedSession_outcomes st target).bind fun s mem => ?_
  have valid := wf.sessionsValid s mem
  let next := name == Parse.bytes "next-window" || has cmd 'n'
  let prev := name == Parse.bytes "previous-window" || has cmd 'p'
  let last := name == Parse.bytes "last-window" || has cmd 'l'
  let i := if next || prev then nextIndex s (!next) (has cmd 'a') else lastIndex s
  have eqN : (name == Parse.bytes "next-window" || has cmd 'n') = next := rfl
  have eqP : (name == Parse.bytes "previous-window" || has cmd 'p') = prev := rfl
  have eqL : (name == Parse.bytes "last-window" || has cmd 'l') = last := rfl
  dsimp only
  rw [eqN, eqP, eqL]
  by_cases travel : (next || prev || last) = true
  · simp only [travel, ite_true]
    have eqI : (if next || prev then nextIndex s (!next) (has cmd 'a')
      else lastIndex s) = i := rfl
    rw [eqI]
    cases found : i.filter (· != s.current) with
    | none => exact Or.inl ⟨_, _, rfl⟩
    | some idx =>
      have eq := (Option.filter_eq_some_iff.mp found).1
      have hit : ∃ l ∈ s.links, l.index = idx := by
        dsimp only [i] at eq
        split at eq
        · exact nextIndex_link eq
        · exact lastIndex_link valid eq
      exact ok_preserved st cmd (select_wellFormed wf mem hit) rfl
  · simp only [travel]
    refine (resolvedLink_outcomes st s target).bind fun l hl => ?_
    by_cases toggle : (has cmd 'T' && l.index == s.current) = true
    · simp only [toggle, ite_true]
      cases last : lastIndex s with
      | none => exact Or.inl ⟨_, _, rfl⟩
      | some idx => exact ok_preserved st cmd (select_wellFormed wf mem (lastIndex_link valid last)) rfl
    · simp only [toggle]
      exact ok_preserved st cmd (select_wellFormed wf mem ⟨l, hl, rfl⟩) rfl

theorem navigation_preserved (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (name : Bytes) (wf : WellFormed st) : Preserved st cmd (navigation g st inv cmd name) := by
  unfold navigation
  apply recalculateSizes_preserved
  have raw := navigationRaw_preserved g st inv cmd name wf
  unfold navigationAlerts
  split
  · rename_i success
    refine ok_preserved st cmd ?_ ?_
    · cases ((navigationRaw g st inv cmd name).current.bind (·.window)) with
      | none => exact raw.1
      | some wid =>
        exact Clients.mapSessions_wellFormed raw.1 _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
          (fun row h => let v := raw.1.sessionsValid row h; ⟨v.linkOrder, v.currentLink, v.lastWindows⟩)
    · exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp success).1
  · exact raw

theorem selectWindow_preserved (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (wf : WellFormed st) : Preserved st cmd (selectWindow g st inv cmd) :=
  navigation_preserved g st inv cmd _ wf

theorem nextWindow_preserved (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (wf : WellFormed st) : Preserved st cmd (nextWindow g st inv cmd) :=
  navigation_preserved g st inv cmd _ wf

theorem previousWindow_preserved (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (wf : WellFormed st) : Preserved st cmd (previousWindow g st inv cmd) :=
  navigation_preserved g st inv cmd _ wf

theorem lastWindow_preserved (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (wf : WellFormed st) : Preserved st cmd (lastWindow g st inv cmd) :=
  navigation_preserved g st inv cmd _ wf

end Tmuxspec.Server.Sessions
