import Tmuxspec.Server.EventsSessions
import Tmuxspec.Server.SessionsWfCommon

namespace Tmuxspec.Server.Events

abbrev Holds {α : Type} (P : State → Prop) (Q : α → Prop) (out : State × List α) : Prop :=
  P out.1 ∧ ∀ e ∈ out.2, Q e

def Moved (c n : Client) : Prop :=
  ∃ id, n = { c with session := some id, lastSession := none, focused := true }

structure VisitSteps {α : Type} (rules : Sweep α) (P : State → Prop) (Q : α → Prop) : Prop where
  dispose : ∀ st sid c n, c.session = some sid → rules.dispose st sid c = some n → Moved c n
  clear : ∀ st sid, P st → P (clearLastSession st sid)
  move : ∀ st i c id, st.clients[i]? = some c → (sessionById st id).isSome = true → P st →
    P (Clients.touchDispositionSession (Clients.recount
      { st with clients := st.clients.set i { c with session := some id, lastSession := none, focused := true } }) id)
  detach : ∀ st i c, st.clients[i]? = some c → P st →
    P { st with clients := st.clients.set i (leaveSession c) }
  exit : ∀ st i c, st.clients[i]? = some c → P st →
    P { st with clients := st.clients.set i (Clients.sessionExit c) }
  recount : ∀ st, P st → P (Clients.recount st)
  close : ∀ st s, s ∈ st.sessions → Sessions.dispositionNeeded st s = false → P st →
    Holds P Q (rules.close st s)
  moved : ∀ st i id, ∀ e ∈ rules.moved st i id, Q e
  marker : ∀ e ∈ rules.marker, Q e

theorem sessionDisposer_moved (g : Given) (st : State) (sid : Nat) (c n : Client)
    (attached : c.session = some sid) (edit : Clients.sessionDisposer g st sid c = some n) : Moved c n := by
  unfold Clients.sessionDisposer at edit
  generalize Clients.sessionDisposition g st sid = targets at edit
  obtain ⟨primary, fallback⟩ := targets
  dsimp only [Clients.disposeClient] at edit
  have cond : (c.session == some sid) = true := by simp [attached]
  simp only [cond, ↓reduceIte] at edit
  obtain ⟨id, _, rfl⟩ := Option.map_eq_some_iff.mp edit
  exact ⟨id, rfl⟩

theorem all_append {α : Type} {Q : α → Prop} {a b : List α} (ha : ∀ e ∈ a, Q e) (hb : ∀ e ∈ b, Q e) :
    ∀ e ∈ a ++ b, Q e := by
  intro e mem
  rcases List.mem_append.mp mem with h | h
  · exact ha e h
  · exact hb e h

theorem turnState_holds {α : Type} {rules : Sweep α} {P : State → Prop} {Q : α → Prop}
    (steps : VisitSteps rules P Q) {st : State} {i : Nat} {c : Client} {next : Option Client}
    (here : st.clients[i]? = some c) (shape : ∀ n, next = some n → Moved c n) (before : P st) :
    P (turnState st i c next) ∧ ∀ e ∈ turnEvents rules st (turnState st i c next) i next, Q e := by
  cases next with
  | none => exact ⟨steps.detach st i c here before, by simp [turnEvents]⟩
  | some n =>
    obtain ⟨id, rfl⟩ := shape n rfl
    by_cases live : (sessionById st id).isSome = true
    · have state : turnState st i c (some { c with session := some id, lastSession := none, focused := true }) =
          Clients.touchDispositionSession (Clients.recount
            { st with clients := st.clients.set i { c with session := some id, lastSession := none, focused := true } }) id := by
        simp only [turnState, Option.bind_some, live, ite_true, Option.getD_some]
      refine ⟨by rw [state]; exact steps.move st i c id here live before, ?_⟩
      simp only [turnEvents, Option.bind_some, live, ite_true]
      exact steps.moved _ _ _
    · have state : turnState st i c (some { c with session := some id, lastSession := none, focused := true }) =
          { st with clients := st.clients.set i (leaveSession c) } := by
        simp only [turnState, Option.bind_some, live, Bool.false_eq_true, ite_false]
      refine ⟨by rw [state]; exact steps.detach st i c here before, ?_⟩
      simp only [turnEvents, Option.bind_some, live, Bool.false_eq_true, ite_false]
      exact steps.marker

theorem exitAt_holds {α : Type} {rules : Sweep α} {P : State → Prop} {Q : α → Prop}
    (steps : VisitSteps rules P Q) (st : State) (i : Nat) (before : P st) : P (exitAt st i) := by
  unfold exitAt
  split
  · rename_i c here
    exact steps.exit st i c here before
  · exact before

theorem turnExit_holds {α : Type} {rules : Sweep α} {P : State → Prop} {Q : α → Prop}
    (steps : VisitSteps rules P Q) (st : State) (i : Nat) (next : Option Client) (after : State)
    (before : P after) : P (turnExit st i next after) := by
  unfold turnExit
  split
  · split
    · exact before
    · exact exitAt_holds steps after i before
  · exact exitAt_holds steps after i before

theorem closeSwept_holds {α : Type} {rules : Sweep α} {P : State → Prop} {Q : α → Prop}
    (steps : VisitSteps rules P Q) (st : State) (id : Nat) (before : P st) :
    Holds P Q (closeSwept rules st id) := by
  unfold closeSwept
  split
  · exact ⟨before, by simp⟩
  · rename_i live found
    split
    · exact ⟨before, steps.marker⟩
    · rename_i free
      exact steps.close st live (Sessions.session_lookup found).1 (by simpa using free) before

theorem closeSwept_blocks {α : Type} (rules : Sweep α) {st : State} {id : Nat} {s : Session}
    (found : sessionById st id = some s) (named : Sessions.dispositionNeeded st s = true) :
    closeSwept rules st id = (st, rules.marker) := by
  simp [closeSwept, found, named]

theorem sweepNested_holds {α : Type} {rules : Sweep α} {P : State → Prop} {Q : α → Prop}
    (steps : VisitSteps rules P Q) (free : List Nat) (frame : Nat)
    (inner : Nat → State → State × List α) (reenter : State → State × List α)
    (hinner : ∀ id st, P st → Holds P Q (inner id st)) (hreenter : ∀ st, P st → Holds P Q (reenter st))
    (id : Nat) (st : State) (before : P st) : Holds P Q (sweepNested free frame inner reenter id st) := by
  unfold sweepNested
  split
  · exact hinner id st before
  · split
    · exact hreenter st before
    · exact ⟨steps.recount st before, by simp⟩

theorem sweepTurns_holds {α : Type} {rules : Sweep α} {P : State → Prop} {Q : α → Prop}
    (steps : VisitSteps rules P Q) (free : List Nat) (frame : Nat)
    (inner : Nat → State → State × List α) (reenter : State → State × List α)
    (hinner : ∀ id st, P st → Holds P Q (inner id st)) (hreenter : ∀ st, P st → Holds P Q (reenter st)) :
    ∀ (ids : List Nat) (st : State), P st → Holds P Q (sweepTurns rules free frame inner reenter ids st)
  | [], st, before => ⟨before, by simp [sweepTurns]⟩
  | id :: rest, st, before => by
    rw [sweepTurns]
    rcases found : sessionById st id with _ | s
    · dsimp only
      exact sweepTurns_holds steps free frame inner reenter hinner hreenter rest st before
    · dsimp only
      by_cases doomed : rules.doomed st s = true
      · simp only [doomed, ite_true]
        have nested := sweepNested_holds steps free frame inner reenter hinner hreenter id st before
        rcases first : sweepNested free frame inner reenter id st with ⟨mid, early⟩
        rw [first] at nested
        dsimp only
        have closed := closeSwept_holds steps mid id nested.1
        rcases second : closeSwept rules mid id with ⟨shut, gone⟩
        rw [second] at closed
        dsimp only
        have later := sweepTurns_holds steps free frame inner reenter hinner hreenter rest shut closed.1
        rcases third : sweepTurns rules free frame inner reenter rest shut with ⟨final, tail⟩
        rw [third] at later
        exact ⟨later.1, all_append (all_append nested.2 closed.2) later.2⟩
      · simp only [doomed, Bool.false_eq_true, ite_false]
        exact sweepTurns_holds steps free frame inner reenter hinner hreenter rest st before

theorem reenterWith_holds {α : Type} {rules : Sweep α} {P : State → Prop} {Q : α → Prop}
    (steps : VisitSteps rules P Q) (sid : Nat) (run : (Client → Option Client) → State → State × List α)
    (hrun : ∀ edit st, (∀ c n, c.session = some sid → edit c = some n → Moved c n) → P st →
      Holds P Q (run edit st))
    (st : State) (before : P st) : Holds P Q (reenterWith rules sid run st) := by
  have ran := hrun (rules.dispose st sid) st (fun c n a e => steps.dispose st sid c n a e) before
  unfold reenterWith
  rcases out : run (rules.dispose st sid) st with ⟨after, events⟩
  rw [out] at ran
  exact ⟨steps.recount after ran.1, ran.2⟩

theorem frameTurns_holds {α : Type} {rules : Sweep α} {P : State → Prop} {Q : α → Prop}
    (steps : VisitSteps rules P Q) (free : List Nat) (sid : Nat) (inner : Nat → State → State × List α)
    (hinner : ∀ id st, P st → Holds P Q (inner id st)) :
    ∀ (positions : List Nat) (edit : Client → Option Client) (st : State),
      (∀ c n, c.session = some sid → edit c = some n → Moved c n) → P st →
      Holds P Q (frameTurns rules free sid inner positions edit st)
  | [], _, st, _, before => ⟨before, by simp [frameTurns]⟩
  | i :: rest, edit, st, shape, before => by
    rw [frameTurns]
    rcases here : st.clients[i]? with _ | c
    · dsimp only
      exact frameTurns_holds steps free sid inner hinner rest edit st shape before
    · dsimp only
      by_cases attached : (c.session == some sid) = true
      · simp only [attached, ite_true]
        have turn := turnState_holds steps (next := edit c) here
          (fun n h => shape c n (beq_iff_eq.mp attached) h) before
        generalize turnState st i c (edit c) = next at turn ⊢
        have swept := sweepTurns_holds steps free sid inner
          (reenterWith rules sid (frameTurns rules free sid inner rest)) hinner
          (reenterWith_holds steps sid _ (frameTurns_holds steps free sid inner hinner rest))
          (next.sessions.map Session.id) next turn.1
        rcases first : sweepTurns rules free sid inner (reenterWith rules sid (frameTurns rules free sid inner rest))
          (next.sessions.map Session.id) next with ⟨mid, nested⟩
        rw [first] at swept
        dsimp only
        have later := frameTurns_holds steps free sid inner hinner rest edit _ shape
          (turnExit_holds steps st i (edit c) mid swept.1)
        rcases second : frameTurns rules free sid inner rest edit (turnExit st i (edit c) mid) with ⟨after, tail⟩
        rw [second] at later
        exact ⟨later.1, all_append (all_append turn.2 swept.2) later.2⟩
      · simp only [attached, Bool.false_eq_true, ite_false]
        exact frameTurns_holds steps free sid inner hinner rest edit st shape before

theorem visitFrame_holds {α : Type} {rules : Sweep α} {P : State → Prop} {Q : α → Prop}
    (steps : VisitSteps rules P Q) (inner : Nat → State → State × List α)
    (hinner : ∀ id st, P st → Holds P Q (inner id st)) (free : List Nat) (sid : Nat) (st : State)
    (start : P (clearLastSession st sid)) : Holds P Q (visitFrame rules inner free sid st) := by
  have ran := frameTurns_holds steps free sid inner hinner (List.range st.clients.length)
    (rules.dispose st sid) (clearLastSession st sid) (fun c n a e => steps.dispose st sid c n a e) start
  unfold visitFrame
  rcases out : frameTurns rules free sid inner (List.range st.clients.length) (rules.dispose st sid)
    (clearLastSession st sid) with ⟨after, events⟩
  rw [out] at ran
  exact ⟨steps.recount after ran.1, ran.2⟩

theorem visitAt_holds {α : Type} {rules : Sweep α} {P : State → Prop} {Q : α → Prop}
    (steps : VisitSteps rules P Q) :
    ∀ (depth : Nat) (free : List Nat) (sid : Nat) (st : State), P (clearLastSession st sid) →
      Holds P Q (visitAt rules depth free sid st)
  | 0, _, sid, st, start => by
    rw [visitAt]
    exact visitFrame_holds steps (fun _ st => (st, [])) (fun _ st before => ⟨before, by simp⟩) [] sid st start
  | depth + 1, free, sid, st, start => by
    rw [visitAt]
    exact visitFrame_holds steps (fun id st => visitAt rules depth (free.erase id) id st)
      (fun id st before => visitAt_holds steps depth (free.erase id) id st (steps.clear st id before))
      free sid st start

theorem visitSession_holds {α : Type} {rules : Sweep α} {P : State → Prop} {Q : α → Prop}
    (steps : VisitSteps rules P Q) (st : State) (sid : Nat) (start : P (clearLastSession st sid)) :
    Holds P Q (visitSession rules st sid) :=
  visitAt_holds steps _ _ sid st start

def sweptRounds {α : Type} (rules : Sweep α) (free : List Nat) (frame : Nat)
    (inner : Nat → State → State × List α) (reenter : State → State × List α) :
    List Nat → State → List (Nat × List α × List α)
  | [], _ => []
  | id :: rest, st =>
    match sessionById st id with
    | none => sweptRounds rules free frame inner reenter rest st
    | some s =>
      if rules.doomed st s then
        let (st, nested) := sweepNested free frame inner reenter id st
        let (st, closed) := closeSwept rules st id
        (id, nested, closed) :: sweptRounds rules free frame inner reenter rest st
      else sweptRounds rules free frame inner reenter rest st

def roundEvents {α : Type} (rounds : List (Nat × List α × List α)) : List α :=
  rounds.flatMap fun (_, nested, closed) => nested ++ closed

theorem sweepTurns_order {α : Type} (rules : Sweep α) (free : List Nat) (frame : Nat)
    (inner : Nat → State → State × List α) (reenter : State → State × List α) :
    ∀ (ids : List Nat) (st : State),
      (sweepTurns rules free frame inner reenter ids st).2 =
        roundEvents (sweptRounds rules free frame inner reenter ids st) ∧
      ((sweptRounds rules free frame inner reenter ids st).map Prod.fst).Sublist ids
  | [], _ => ⟨rfl, List.Sublist.slnil⟩
  | id :: rest, st => by
    rw [sweepTurns, sweptRounds]
    rcases found : sessionById st id with _ | s
    · dsimp only
      have tail := sweepTurns_order rules free frame inner reenter rest st
      exact ⟨tail.1, tail.2.cons id⟩
    · dsimp only
      by_cases doomed : rules.doomed st s = true
      · simp only [doomed, ite_true]
        rcases first : sweepNested free frame inner reenter id st with ⟨mid, nested⟩
        dsimp only
        rcases second : closeSwept rules mid id with ⟨shut, closed⟩
        dsimp only
        have tail := sweepTurns_order rules free frame inner reenter rest shut
        rcases third : sweepTurns rules free frame inner reenter rest shut with ⟨final, later⟩
        rw [third] at tail
        dsimp only at tail ⊢
        refine ⟨?_, tail.2.cons_cons id⟩
        rw [tail.1]
        simp only [roundEvents, List.flatMap_cons, List.append_assoc]
      · simp only [doomed, Bool.false_eq_true, ite_false]
        have tail := sweepTurns_order rules free frame inner reenter rest st
        exact ⟨tail.1, tail.2.cons id⟩

def turnRounds {α : Type} (rules : Sweep α) (free : List Nat) (sid : Nat)
    (inner : Nat → State → State × List α) :
    List Nat → (Client → Option Client) → State → List (Nat × List α × List (Nat × List α × List α))
  | [], _, _ => []
  | i :: rest, edit, st =>
    match st.clients[i]? with
    | some c =>
      if c.session == some sid then
        let next := turnState st i c (edit c)
        let reenter := reenterWith rules sid (frameTurns rules free sid inner rest)
        let ids := next.sessions.map Session.id
        (i, turnEvents rules st next i (edit c), sweptRounds rules free sid inner reenter ids next) ::
          turnRounds rules free sid inner rest edit
            (turnExit st i (edit c) (sweepTurns rules free sid inner reenter ids next).1)
      else turnRounds rules free sid inner rest edit st
    | none => turnRounds rules free sid inner rest edit st

def turnEventsOf {α : Type} (rounds : List (Nat × List α × List (Nat × List α × List α))) : List α :=
  rounds.flatMap fun (_, moved, swept) => moved ++ roundEvents swept

theorem frameTurns_order {α : Type} (rules : Sweep α) (free : List Nat) (sid : Nat)
    (inner : Nat → State → State × List α) :
    ∀ (positions : List Nat) (edit : Client → Option Client) (st : State),
      (frameTurns rules free sid inner positions edit st).2 =
        turnEventsOf (turnRounds rules free sid inner positions edit st) ∧
      ((turnRounds rules free sid inner positions edit st).map Prod.fst).Sublist positions
  | [], _, _ => ⟨rfl, List.Sublist.slnil⟩
  | i :: rest, edit, st => by
    rw [frameTurns, turnRounds]
    rcases here : st.clients[i]? with _ | c
    · dsimp only
      have tail := frameTurns_order rules free sid inner rest edit st
      exact ⟨tail.1, tail.2.cons i⟩
    · dsimp only
      by_cases attached : (c.session == some sid) = true
      · simp only [attached, ite_true]
        generalize turnState st i c (edit c) = next
        generalize turnExit st i (edit c) = finish
        have swept := sweepTurns_order rules free sid inner
          (reenterWith rules sid (frameTurns rules free sid inner rest)) (next.sessions.map Session.id) next
        rcases first : sweepTurns rules free sid inner (reenterWith rules sid (frameTurns rules free sid inner rest))
          (next.sessions.map Session.id) next with ⟨mid, nested⟩
        rw [first] at swept
        dsimp only at swept ⊢
        have tail := frameTurns_order rules free sid inner rest edit (finish mid)
        rcases second : frameTurns rules free sid inner rest edit (finish mid) with ⟨after, later⟩
        rw [second] at tail
        dsimp only at tail ⊢
        refine ⟨?_, tail.2.cons_cons i⟩
        rw [swept.1, tail.1]
        simp only [turnEventsOf, List.flatMap_cons, List.append_assoc]
      · simp only [attached, Bool.false_eq_true, ite_false]
        have tail := frameTurns_order rules free sid inner rest edit st
        exact ⟨tail.1, tail.2.cons i⟩

theorem visitFrame_order {α : Type} (rules : Sweep α) (inner : Nat → State → State × List α)
    (free : List Nat) (sid : Nat) (st : State) :
    let rounds := turnRounds rules free sid inner (List.range st.clients.length) (rules.dispose st sid)
      (clearLastSession st sid)
    (visitFrame rules inner free sid st).2 = turnEventsOf rounds ∧
      (rounds.map Prod.fst).Sublist (List.range st.clients.length) := by
  have order := frameTurns_order rules free sid inner (List.range st.clients.length) (rules.dispose st sid)
    (clearLastSession st sid)
  unfold visitFrame
  rcases out : frameTurns rules free sid inner (List.range st.clients.length) (rules.dispose st sid)
    (clearLastSession st sid) with ⟨after, events⟩
  rw [out] at order
  exact order

theorem sweptRounds_all {α : Type} (rules : Sweep α) (free : List Nat) (frame : Nat)
    (inner : Nat → State → State × List α) (reenter : State → State × List α) (C : List α → Prop)
    (closed : ∀ st id, C (closeSwept rules st id).2) :
    ∀ (ids : List Nat) (st : State), ∀ r ∈ sweptRounds rules free frame inner reenter ids st, C r.2.2
  | [], _ => by simp [sweptRounds]
  | id :: rest, st => by
    rw [sweptRounds]
    rcases found : sessionById st id with _ | s
    · dsimp only
      exact sweptRounds_all rules free frame inner reenter C closed rest st
    · dsimp only
      by_cases doomed : rules.doomed st s = true
      · simp only [doomed, ite_true]
        rcases first : sweepNested free frame inner reenter id st with ⟨mid, nested⟩
        dsimp only
        have shut := closed mid id
        rcases second : closeSwept rules mid id with ⟨after, gone⟩
        rw [second] at shut
        dsimp only
        intro r mem
        rcases List.mem_cons.mp mem with rfl | later
        · exact shut
        · exact sweptRounds_all rules free frame inner reenter C closed rest after r later
      · simp only [doomed, Bool.false_eq_true, ite_false]
        exact sweptRounds_all rules free frame inner reenter C closed rest st

theorem turnRounds_all {α : Type} (rules : Sweep α) (free : List Nat) (sid : Nat)
    (inner : Nat → State → State × List α) (M C : List α → Prop)
    (moved : ∀ st after i next, M (turnEvents rules st after i next))
    (closed : ∀ st id, C (closeSwept rules st id).2) :
    ∀ (positions : List Nat) (edit : Client → Option Client) (st : State),
      ∀ r ∈ turnRounds rules free sid inner positions edit st, M r.2.1 ∧ ∀ swept ∈ r.2.2, C swept.2.2
  | [], _, _ => by simp [turnRounds]
  | i :: rest, edit, st => by
    rw [turnRounds]
    rcases here : st.clients[i]? with _ | c
    · dsimp only
      exact turnRounds_all rules free sid inner M C moved closed rest edit st
    · dsimp only
      by_cases attached : (c.session == some sid) = true
      · simp only [attached, ite_true]
        intro r mem
        rcases List.mem_cons.mp mem with rfl | later
        · exact ⟨moved _ _ _ _, sweptRounds_all rules free sid inner _ C closed _ _⟩
        · exact turnRounds_all rules free sid inner M C moved closed rest edit _ r later
      · simp only [attached, Bool.false_eq_true, ite_false]
        exact turnRounds_all rules free sid inner M C moved closed rest edit st

theorem map_set_of_getElem? {β : Type} (f : Client → β) :
    ∀ (l : List Client) (i : Nat) (c x : Client), l[i]? = some c → f x = f c → (l.set i x).map f = l.map f
  | [], _, _, _, here, _ => by simp at here
  | a :: l, 0, c, x, here, same => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at here
    subst here
    simp [same]
  | a :: l, i + 1, c, x, here, same => by
    simp only [List.getElem?_cons_succ] at here
    simp [map_set_of_getElem? f l i c x here same]

theorem retireClients_sublist (deferExit : Bool) (before after : List Client) :
    (retireClients deferExit before after).Sublist after := by
  unfold retireClients
  split
  · exact List.Sublist.refl _
  · induction before generalizing after with
    | nil => simp
    | cons old rest ih =>
      cases after with
      | nil => simp
      | cons new tail =>
        simp only [List.zip_cons_cons, List.filterMap_cons]
        by_cases h : (old.session.isSome && new.session.isNone) = true
        · simp only [h, ↓reduceIte]
          exact (ih tail).cons new
        · simp only [h]
          exact (ih tail).cons_cons new

end Tmuxspec.Server.Events
