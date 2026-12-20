import Tmuxspec.Server.SessionsWfPlainState
import Tmuxspec.Server.SessionsWfRelocation

namespace Tmuxspec.Server.Sessions

theorem prepareSlot_retains (st : State) (s : Session) (i : Nat) :
    SessionTreesRetained st.options (prepareSlot st s i).1.options := by
  unfold prepareSlot
  cases linkAt s i with
  | none => exact .refl _
  | some l => exact dropLink_retains st s l none

theorem attachLink_options (st : State) (s : Session) (l : Winlink) (detached force : Bool) :
    (attachLink st s l detached force).1.options = st.options := by
  unfold attachLink
  split
  · rfl
  · split
    · rfl
    · exact select_options _ _ _

theorem relocateBindings_retains (st : State) (src dst : Session) (l : Winlink) (i : Nat)
    (cmd : Parse.Cmd) : SessionTreesRetained st.options (relocateBindings st src dst l i cmd).1.options := by
  unfold relocateBindings
  have keep := prepareSlot_retains st dst i
  cases prepared : prepareSlot st dst i with
  | mk ready rest =>
    rcases rest with ⟨dest, removed⟩
    rw [prepared] at keep
    dsimp only
    let force := (linkAt dst i).isSome && dst.current == i
    have options := attachLink_options ready dest ⟨i, l.window⟩ (has cmd 'd') force
    cases attached : attachLink ready dest ⟨i, l.window⟩ (has cmd 'd') force with
    | mk after rest =>
      rcases rest with ⟨selectedSession, selected⟩
      rw [attached] at options
      change after.options = ready.options at options
      change SessionTreesRetained st.options (transferMark after src l dest i).options
      rw [transferMark_options]
      rw [options]
      exact keep

theorem afterRelocation_retains (st : State) (src : Session) (l : Winlink) (move : Bool) :
    Outcomes (afterRelocation st src l move)
      (fun out => SessionTreesRetained st.options out.1.options) (fun _ => True) := by
  unfold afterRelocation
  cases move
  · exact .refl _
  · simp only [ite_true]
    cases got : require st (sessionById st src.id) with
    | error e => simp [bind, Except.bind, Outcomes]
    | ok s =>
      simp only [bind, Except.bind]
      by_cases disposition : (s.links.length == 1 && dispositionNeeded st s) = true
      · simp only [disposition, ite_true]
        trivial
      · simp only [disposition]
        exact detach_retains st s l none

theorem relocationSlot_options {st : State} {src dst : Session} {l : Winlink}
    (target : Find.FindState) (cmd : Parse.Cmd) (wf : WellFormed st) (member : dst ∈ st.sessions) :
    Outcomes (relocationSlot st src dst l target cmd) (fun out => out.1.options = st.options) (fun _ => True) := by
  unfold relocationSlot
  split
  · let anchor := (target.link.bind fun l => linkAt dst l.index).orElse fun () => linkAt dst dst.current
    change Outcomes (match shuffle st dst anchor (has cmd 'b') with
      | some (state, shifted, i, key) =>
        pure (state, shifted, some i, if src.id == dst.id then { l with index := key l.index } else l)
      | _ => throw (failure st none)) _ _
    cases shuffled : shuffle st dst anchor (has cmd 'b') with
    | none => trivial
    | some out =>
      rcases out with ⟨state, shifted, i, key⟩
      have sh := shuffle_spec wf member shuffled
      change state.options = st.options
      rw [sh.state]
      rfl
  · rfl

theorem relocationBody_retains (g : Given) (st : State) (cmd : Parse.Cmd) (move : Bool)
    (src dst : Session) (l : Winlink) (target : Find.FindState)
    (wf : WellFormed st) (member : dst ∈ st.sessions) :
    Outcomes (relocationBody g st cmd move src dst l target)
      (fun out => SessionTreesRetained st.options out.1.options) (fun _ => True) := by
  unfold relocationBody
  refine (relocationSlot_options (l := l) target cmd wf member).bind fun ⟨state, t, idx, link⟩ tree => ?_
  by_cases grouped : sameGroup src t = true
  · simp only [grouped, ite_true]
    trivial
  · simp only [grouped]
    cases pick : idx.orElse (fun () => vacancy t (baseIndex g state t) true) with
    | none => trivial
    | some i =>
      by_cases same : (linkAt t i).any (·.window == link.window) = true
      · simp only [same, ite_true]
        trivial
      · simp only [same]
        by_cases occupied : ((linkAt t i).isSome && !has cmd 'k') = true
        · simp only [occupied, ite_true]
          trivial
        · simp only [occupied]
          by_cases groups : (t.group.isSome || (move && src.group.isSome)) = true
          · simp only [groups, ite_true]
            trivial
          · simp only [groups]
            have kept := relocateBindings_retains state src t link i cmd
            cases placed : relocateBindings state src t link i cmd with
            | mk next rest =>
              rcases rest with ⟨_, _⟩
              rw [placed] at kept
              have pre : SessionTreesRetained st.options next.options :=
                (SessionTreesRetained.same (congrArg Options.World.globalSession tree)
                  (congrArg Options.World.sessions tree)).trans kept
              exact (afterRelocation_retains next src link move).bind
                fun ⟨_, _⟩ post => pre.trans post

theorem implicitRelocationCollision_plain (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (move : Bool) (wf : WellFormed st)
    (plain : (has cmd 's' || (move && has cmd 'r')) = false → AutomaticRenumberOff g st) :
    implicitRelocationCollision g st inv cmd move = false := by
  unfold implicitRelocationCollision
  by_cases skip : (has cmd 's' || (move && has cmd 'r')) = true
  · simp [skip, pure, Except.pure, Except.toOption]
  · simp only [skip]
    cases found : resolve g st inv (flag cmd 's') .window with
    | error e => simp [bind, Except.bind, Except.toOption]
    | ok source =>
      simp only [bind, Except.bind]
      cases found : resolvedSession st source with
      | error e => simp [Except.toOption]
      | ok src =>
        have mSrc := resolvedSession_outcomes st source
        rw [found] at mSrc
        simp only
        cases found : resolvedLink st src source with
        | error e => simp [Except.toOption]
        | ok l =>
          have mLink := resolvedLink_outcomes st src source
          rw [found] at mLink
          simp only
          cases found : resolve g st inv (flag cmd 't') .window { windowIndex := true } with
          | error e => simp [Except.toOption]
          | ok target =>
            simp only
            cases found : resolvedSession st target with
            | error e => simp [Except.toOption]
            | ok dst =>
              simp only
              have member := resolvedSession_outcomes st target
              rw [found] at member
              have valid := relocationBody_outcomes g cmd move target wf mSrc member mLink
              have retained := relocationBody_retains g st cmd move src dst l target wf member
              cases result : relocationBody g st cmd move src dst l target with
              | error e => simp [Except.toOption]
              | ok out =>
                rcases out with ⟨state, events⟩
                simp only [pure, Except.pure, Except.toOption]
                rw [result] at retained valid
                have options := (show WellFormed state from valid).optionsMatch
                exact renumberIfCollision_inactive ((plain (Bool.eq_false_iff.mpr skip)).retained retained) options

end Tmuxspec.Server.Sessions
