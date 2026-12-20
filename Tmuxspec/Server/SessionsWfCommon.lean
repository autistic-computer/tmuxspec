import Tmuxspec.Server.SessionsThm

namespace Tmuxspec.Server.Sessions

open Parse (bytes)

def Outcomes (x : CommandM α) (success : α → Prop) (fail : Step → Prop) : Prop :=
  match x with
  | .ok a => success a
  | .error e => fail e

theorem Outcomes.bind {x : CommandM α} {f : α → CommandM β} {P : α → Prop}
    {Q : β → Prop} {E : Step → Prop} (hx : Outcomes x P E)
    (hf : ∀ a, P a → Outcomes (f a) Q E) : Outcomes (x >>= f) Q E := by
  cases x with
  | error e => exact hx
  | ok a => exact hf a hx

theorem Outcomes.bind_eq {x : CommandM α} {f : α → CommandM β} {P : α → Prop}
    {Q : β → Prop} {E : Step → Prop} (hx : Outcomes x P E)
    (hf : ∀ a, x = .ok a → P a → Outcomes (f a) Q E) : Outcomes (x >>= f) Q E := by
  cases x with
  | error e => exact hx
  | ok a => exact hf a rfl hx

theorem Outcomes.map {x : CommandM α} {f : α → β} {P : α → Prop}
    {Q : β → Prop} {E : Step → Prop} (hx : Outcomes x P E) (hf : ∀ a, P a → Q (f a)) :
    Outcomes (x.map f) Q E := by
  cases x with
  | error e => exact hx
  | ok a => exact hf a hx

theorem Outcomes.mono {x : CommandM α} {P Q : α → Prop} {E F : Step → Prop}
    (hx : Outcomes x P E) (hp : ∀ a, P a → Q a) (he : ∀ e, E e → F e) :
    Outcomes x Q F := by
  cases x with
  | error e => exact he e hx
  | ok a => exact hp a hx

theorem finish_outcomes {x : CommandM Step} {P : Step → Prop}
    (h : Outcomes x P P) : P (finish x) := by cases x <;> exact h

def OrdinaryFailure (st : State) (e : Step) : Prop :=
  (∃ msg events, e = failure st msg events) ∨ (∃ reason, e = outside st reason)

def Preserved (st : State) (cmd : Parse.Cmd) (e : Step) : Prop :=
  WellFormed e.state ∧ commandBoundary st cmd e = e

theorem ordinary_preserved {st : State} {cmd : Parse.Cmd} (wf : WellFormed st)
    {e : Step} (err : OrdinaryFailure st e) : Preserved st cmd e := by
  rcases err with ⟨msg, events, rfl⟩ | ⟨reason, rfl⟩
  · exact ⟨wf, by simp [commandBoundary, failure]⟩
  · exact ⟨wf, rfl⟩

theorem ok_preserved (st : State) (cmd : Parse.Cmd) {e : Step}
    (wf : WellFormed e.state) (status : e.status = .ok) : Preserved st cmd e := by
  exact ⟨wf, by simp [commandBoundary, status]⟩

theorem recalculateSizes_effect (g : Given) (step : Step) (wf : WellFormed step.state) :
    (recalculateSizes g step).status = step.status ∧
      WellFormed (recalculateSizes g step).state := by
  unfold recalculateSizes
  split
  · have loop (ids : List Nat) (step : Step) (wf : WellFormed step.state) :
        (ids.foldl (recalculateWindow g) step).status = step.status ∧
          WellFormed (ids.foldl (recalculateWindow g) step).state := by
      induction ids generalizing step with
      | nil => exact ⟨rfl, wf⟩
      | cons id rest ih =>
        obtain ⟨status, wf⟩ := ih _ (recalculateWindow_wellFormed g step id wf)
        exact ⟨status.trans (recalculateWindow_status g step id), wf⟩
    exact loop _ step wf
  · exact ⟨rfl, wf⟩

theorem recalculateSizes_preserved {g : Given} {st : State} {cmd : Parse.Cmd} {step : Step}
    (preserved : Preserved st cmd step) : Preserved st cmd (recalculateSizes g step) := by
  have result := recalculateSizes_effect g step preserved.1
  by_cases status : (step.status == .ok) = true
  · exact ok_preserved st cmd result.2 (result.1.trans (beq_iff_eq.mp status))
  · simpa [recalculateSizes, status, Bool.and_false] using preserved

theorem resolve_outcomes (g : Given) (st : State) (inv : Invocation) (text : Option Bytes)
    (type : Find.FindType) (flags : Find.Flags := {}) :
    Outcomes (resolve g st inv text type flags) (fun _ => True) (OrdinaryFailure st) := by
  unfold resolve
  split
  · trivial
  · split
    · trivial
    · exact Or.inl ⟨_, _, rfl⟩
  · exact Or.inr ⟨_, rfl⟩

theorem require_outcomes (st : State) (x : Option α) :
    Outcomes (require st x) (fun a => x = some a) (OrdinaryFailure st) := by
  cases x
  · exact Or.inr ⟨_, rfl⟩
  · rfl

theorem find_some_key {xs : List α} {key : α → β} [BEq β] [LawfulBEq β]
    {k : β} {x : α} (found : xs.find? (fun a => key a == k) = some x) :
    x ∈ xs ∧ key x = k := by
  refine ⟨List.mem_of_find?_eq_some found, ?_⟩
  have hit : (key x == k) = true := List.find?_some (p := fun a => key a == k) (a := x) found
  exact beq_iff_eq.mp hit

theorem find_none_key {xs : List α} {key : α → β} [BEq β] [LawfulBEq β]
    {k : β} (absent : xs.find? (fun a => key a == k) = none) :
    ∀ x ∈ xs, key x ≠ k := by
  simpa [List.find?_eq_none] using absent

theorem find_key_exists {xs : List α} {key : α → β} [BEq β] [LawfulBEq β]
    {k : β} (present : ∃ x ∈ xs, key x = k) :
    ∃ x, xs.find? (fun a => key a == k) = some x := by
  cases eq : xs.find? (fun a => key a == k) with
  | some a => exact ⟨a, rfl⟩
  | none =>
    obtain ⟨a, ha, keyEq⟩ := present
    exact (find_none_key eq a ha keyEq).elim

theorem session_lookup {st : State} {sid : Nat} {s : Session} (h : sessionById st sid = some s) :
    s ∈ st.sessions ∧ s.id = sid := find_some_key h

theorem link_lookup {s : Session} {i : Nat} {l : Winlink} (h : linkAt s i = some l) :
    l ∈ s.links ∧ l.index = i := find_some_key h

theorem window_lookup {st : State} {wid : Nat} {w : Window} (h : windowById st wid = some w) :
    w ∈ st.windows ∧ w.id = wid := find_some_key h

theorem visibleMark_valid {st : State} {mark : TrackedMark} {m : Mark}
    (found : visibleMark st mark = some m) : MarkValid st.sessions st.windows m := by
  unfold visibleMark at found
  by_cases same : mark.origin = mark.link.session
  · simp only [same, bne_self_eq_false, Bool.false_eq_true, ite_false] at found
    cases hs : sessionById st mark.link.session with
    | none => simp [hs, bind, Option.bind] at found
    | some s =>
      cases hl : linkAt s mark.link.index with
      | none => simp [hs, hl, bind, Option.bind] at found
      | some l =>
        by_cases hw : l.window = mark.window
        · cases hv : windowById st mark.window with
          | none => simp [hs, hl, hv, bind, Option.bind] at found
          | some w =>
            cases hp : paneIn w mark.pane with
            | none => simp [hs, hl, hv, hp, bind, Option.bind] at found
            | some pane =>
              simp [hs, hl, hv, hp, bind, Option.bind] at found
              obtain ⟨_, rfl⟩ := found
              obtain ⟨smem, sid⟩ := session_lookup hs
              obtain ⟨lmem, index⟩ := link_lookup hl
              obtain ⟨wmem, wid⟩ := window_lookup hv
              obtain ⟨pmem, pid⟩ := find_some_key (key := Pane.id) hp
              exact ⟨s, smem, l, lmem, w, wmem, sid, index, wid.trans hw.symm,
                pid ▸ List.mem_map_of_mem pmem⟩
        · simp [hs, hl, hw, bind, Option.bind] at found
  · simp [same] at found

theorem installMark_wf {st : State} (wf : WellFormed st) (mark : Option TrackedMark) :
    WellFormed (installMark st mark) := by
  cases mark with
  | none => exact wf
  | some mark =>
    let visible := visibleMark st mark
    let dormant := if visible.isNone then some (mark.link, mark.window, mark.pane) else none
    let marked := { st with marked := visible }
    let displaced := dormant.bind fun (ref, wid, pane) => saveDisplacedLink marked mark.origin ref wid pane
    let saved := { marked with displacedMark := displaced }
    let stored := if displaced.isSome then none else dormant
    have valid : WellFormed saved :=
      ⟨{ wf.toRegistryWF with },
        { wf.toReferencesMatch with markedPane := fun _ hm => visibleMark_valid hm },
        { wf.optionsMatch with }⟩
    change WellFormed (match sessionById st mark.origin with
      | some s => replaceSession saved { s with dormantMark := stored }
      | none => saved)
    split
    · rename_i s lookup
      obtain ⟨member, _⟩ := session_lookup lookup
      have oldValid := wf.sessionsValid s member
      apply replaceSession_sameLinks (s := { s with dormantMark := stored }) valid _
        ⟨oldValid.linkOrder, oldValid.currentLink, oldValid.lastWindows⟩
      intro old mem eq
      have same := registryId_inj Session.id wf.sessionIds mem member eq
      change old.name = s.name ∧ old.links = s.links
      rw [same]
      exact ⟨rfl, rfl⟩
    · exact valid

theorem resolvedSession_outcomes (st : State) (target : Find.FindState) :
    Outcomes (resolvedSession st target) (fun s => s ∈ st.sessions) (OrdinaryFailure st) := by
  unfold resolvedSession
  refine (require_outcomes _ _).mono (fun s h => ?_) (fun _ h => h)
  cases sid : target.session with
  | none => simp [sid] at h
  | some id => exact (session_lookup (by simpa [sid] using h)).1

theorem resolvedLink_outcomes (st : State) (s : Session) (target : Find.FindState) :
    Outcomes (resolvedLink st s target) (fun l => l ∈ s.links) (OrdinaryFailure st) := by
  unfold resolvedLink
  refine (require_outcomes _ _).mono (fun l h => ?_) (fun _ h => h)
  cases tid : target.link with
  | none => simp [tid] at h
  | some link => exact (link_lookup (by simpa [tid] using h)).1

theorem resolvedWindow_outcomes (st : State) (target : Find.FindState) :
    Outcomes (require st (target.window.bind (windowById st)))
      (fun w => w ∈ st.windows) (OrdinaryFailure st) := by
  refine (require_outcomes _ _).mono (fun w h => ?_) (fun _ h => h)
  cases wid : target.window with
  | none => simp [wid] at h
  | some id => exact (window_lookup (by simpa [wid] using h)).1

theorem expand_outcomes (g : Given) (st : State) (inv : Invocation) (target : Find.FindState)
    (raw : Bytes) :
    Outcomes (expand g st inv target raw) (fun _ => True) (OrdinaryFailure st) := by
  unfold expand
  split
  · trivial
  · exact Or.inr ⟨_, rfl⟩

theorem nameArgument_outcomes (g : Given) (st : State) (inv : Invocation) (target : Find.FindState)
    (raw : Bytes) (kind : String) :
    Outcomes (nameArgument g st inv target raw kind) (fun _ => True) (OrdinaryFailure st) := by
  unfold nameArgument
  refine (expand_outcomes ..).bind fun name _ => ?_
  dsimp only
  split
  · exact Or.inl ⟨_, _, rfl⟩
  · trivial

theorem matchesFilter_outcomes (g : Given) (st : State) (inv : Invocation)
    (target : Find.FindState) (text : Option Bytes) :
    Outcomes (matchesFilter g st inv target text) (fun _ => True) (OrdinaryFailure st) := by
  cases text
  · trivial
  · exact (expand_outcomes ..).map (fun _ _ => trivial)

theorem finish_preserved {x : CommandM Step} {st : State} {cmd : Parse.Cmd}
    (wf : WellFormed st) (h : Outcomes x (Preserved st cmd) (OrdinaryFailure st)) :
    Preserved st cmd (finish x) :=
  finish_outcomes (h.mono (fun _ h => h) (fun _ h => ordinary_preserved wf h))

theorem wellFormed_no_fault {step : Step} (wf : WellFormed step.state) :
    boundaryFault step = false := by
  have history : step.state.sessions.any (fun s => !decide s.lastWindows.Nodup) = false := by
    cases eq : step.state.sessions.any (fun s => !decide s.lastWindows.Nodup) with
    | false => rfl
    | true =>
      obtain ⟨s, hs, dup⟩ := List.any_eq_true.mp eq
      simp [(wf.sessionsValid s hs).lastWindows.1] at dup
  have current : step.state.sessions.any (fun s => (linkAt s s.current).isNone) = false := by
    cases eq : step.state.sessions.any (fun s => (linkAt s s.current).isNone) with
    | false => rfl
    | true =>
      obtain ⟨s, hs, missing⟩ := List.any_eq_true.mp eq
      obtain ⟨l, hl⟩ := find_key_exists (wf.sessionsValid s hs).currentLink
      simp [linkAt, hl] at missing
  simp [boundaryFault, history, current]

theorem preserved_checkedStep {st : State} {cmd : Parse.Cmd} {raw : Step}
    (h : Preserved st cmd raw) : checkedStep st cmd raw = raw := by
  simp [checkedStep_eq, h.2, h.1]

end Tmuxspec.Server.Sessions
