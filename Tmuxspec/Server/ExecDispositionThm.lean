import Tmuxspec.Server.ExecCheckedPaneThm
import Tmuxspec.Server.ClientsDispositionThm
import Tmuxspec.Server.EventsVisitThm

namespace Tmuxspec.Server.Exec

open Parse (bytes)
open Sessions (entryName has flag)

theorem appendClient_identityWF (full : Full) (name : Bytes) (session : Option Nat) (utf8 : Bool)
    (peer : Peer) (before : Clients.ClientIdentityWF full.state) :
    Clients.ClientIdentityWF (appendClient full name session utf8 peer).state := by
  change Clients.ClientIdentityWF { full.state with
    sessions := full.state.sessions.map (noteAttachment (full.state.clock + 1) session)
    clock := full.state.clock + 1
    clients := full.state.clients ++ [newClient full.state name session utf8 peer] }
  have fresh : (newClient full.state name session utf8 peer).created = full.state.clock + 1 := by
    have admit (c : Client) : (Access.admit full.state c).created = c.created := by
      unfold Access.admit
      split
      · rfl
      · split <;> rfl
    simp only [newClient, admit]
  refine ⟨?_, ?_⟩
  · simp only [List.map_append, List.map_cons, List.map_nil, fresh, List.nodup_append]
    refine ⟨before.distinct, by simp, ?_⟩
    intro id old other new
    obtain ⟨c, mem, rfl⟩ := List.mem_map.mp old
    have bound := before.bounded c mem
    simp only [List.mem_singleton] at new
    omega
  · intro c hc
    rcases List.mem_append.mp hc with old | new
    · exact Nat.le_trans (before.bounded c old) (Nat.le_succ _)
    · rw [List.mem_singleton.mp new, fresh]
      exact Nat.le_refl _

theorem sameDispositionClient_originalIndex {st : State} {old new target : Client} {i j : Nat}
    (identity : Clients.ClientIdentityWF st) (first : st.clients[i]? = some old)
    (second : st.clients[j]? = some new)
    (a : sameDispositionClient old target = true) (b : sameDispositionClient new target = true) :
    i = j := by
  simp only [sameDispositionClient, Bool.and_eq_true, beq_iff_eq] at a b
  have created : old.created = new.created := a.1.trans b.1.symm
  have valid : i < (st.clients.map Client.created).length := by
    simpa only [List.length_map, List.getElem?_eq_some_iff] using
      (List.getElem?_eq_some_iff.mp first).1
  have left : (st.clients.map Client.created)[i]? = some old.created := by simp [List.getElem?_map, first]
  have right : (st.clients.map Client.created)[j]? = some new.created := by simp [List.getElem?_map, second]
  exact (List.Nodup.getElem?_inj valid identity.distinct).mp (left.trans ((congrArg some created).trans right.symm))

abbrev clientKey (c : Client) : Nat × Bytes := (c.created, c.name)

theorem clients_dispositionFrame (st : State) (clients : List Client) {pin : Option Nat} :
    Groups.DispositionFrame pin st { st with clients } := by
  refine .metadata id ?_ (fun _ => rfl)
  cases st
  simp only [List.map_id]

theorem touch_recount_ids (st : State) (id : Nat) :
    (Clients.touchDispositionSession (Clients.recount st) id).sessions.map Session.id =
      st.sessions.map Session.id := by
  simp only [Clients.touchDispositionSession, Clients.recount, List.map_map]
  apply List.map_congr_left
  intro s _
  by_cases same : s.id = id <;> simp [Function.comp_def, same]

private theorem frameSteps (g : Given) (pin : Option Nat) (st0 : State) :
    Events.VisitSteps (Events.groupsSweep g pin) (Groups.DispositionFrame pin st0) (fun _ => True) where
  dispose st sid c n a e := Events.sessionDisposer_moved g st sid c n a e
  clear st _ before := before.trans (clients_dispositionFrame st _)
  move st _ _ id _ _ before :=
    before.trans ((Clients.recount_dispositionFrame st _).trans (Clients.touchDispositionSession_frame _ id))
  detach st _ _ _ before := before.trans (clients_dispositionFrame st _)
  exit st _ _ _ before := before.trans (clients_dispositionFrame st _)
  recount st before := before.trans (Clients.recount_dispositionFrame st st.clients)
  close _ _ live free before := ⟨before.trans (.prune live free), fun _ _ => trivial⟩
  moved _ _ _ _ _ := trivial
  marker _ _ := trivial

private theorem refsSteps (g : Given) (pin : Option Nat) :
    Events.VisitSteps (Events.groupsSweep g pin) Groups.DispositionRefs (fun _ => True) where
  dispose st sid c n a e := Events.sessionDisposer_moved g st sid c n a e
  clear st sid before := by
    intro c hc id ref
    obtain ⟨old, mem, rfl⟩ := List.mem_map.mp hc
    exact before old mem id ref
  move st i c id _ live before := by
    intro c' hc id' ref
    change c' ∈ st.clients.set i _ at hc
    have target : id' ∈ st.sessions.map Session.id := by
      rcases List.mem_or_eq_of_mem_set hc with old | rfl
      · obtain ⟨s, hs, key⟩ := before c' old id' ref
        exact List.mem_map.mpr ⟨s, hs, key⟩
      · simp only [Option.some.injEq] at ref
        subst ref
        obtain ⟨s, found⟩ := Option.isSome_iff_exists.mp live
        exact List.mem_map.mpr ⟨s, (Sessions.session_lookup found).1, (Sessions.session_lookup found).2⟩
    have ids := touch_recount_ids
      { st with clients := st.clients.set i { c with session := some id, lastSession := none, focused := true } } id
    rw [← ids] at target
    exact List.mem_map.mp target
  detach st i c _ before := by
    intro c' hc id ref
    change c' ∈ st.clients.set i _ at hc
    rcases List.mem_or_eq_of_mem_set hc with old | rfl
    · exact before c' old id ref
    · simp [Events.leaveSession] at ref
  exit st i c _ before := by
    intro c' hc id ref
    change c' ∈ st.clients.set i _ at hc
    rcases List.mem_or_eq_of_mem_set hc with old | rfl
    · exact before c' old id ref
    · simp [Clients.sessionExit] at ref
  recount st before := by
    intro c hc id ref
    obtain ⟨s, hs, key⟩ := before c hc id ref
    exact ⟨_, List.mem_map_of_mem hs, key⟩
  close st s live free before := by
    refine ⟨?_, fun _ _ => trivial⟩
    intro c hc id ref
    have hc' : c ∈ (Groups.destroyMember st s pin).1.clients := hc
    rw [Groups.destroyMember_clients] at hc'
    obtain ⟨old, mem, key⟩ := before c hc' id ref
    have different : old.id ≠ s.id := by
      intro h
      have attached : st.clients.any (·.session == some s.id) = true :=
        List.any_eq_true.mpr ⟨c, hc', beq_iff_eq.mpr (ref.trans (congrArg some (key.symm.trans h)))⟩
      rw [Sessions.dispositionNeeded, attached] at free
      contradiction
    refine ⟨{ old with dormantMark := old.dormantMark.filter (·.1.session != s.id) }, ?_, key⟩
    change _ ∈ (Groups.destroyMember st s pin).1.sessions
    rw [Groups.destroyMember_sessions]
    exact List.mem_map_of_mem (List.mem_filter.mpr ⟨mem, by simp [different]⟩)
  moved _ _ _ _ _ := trivial
  marker _ _ := trivial

private theorem clearedSteps (g : Given) (pin : Option Nat) (sid : Nat) :
    Events.VisitSteps (Events.groupsSweep g pin)
      (fun st => ∀ c ∈ st.clients, c.lastSession ≠ some sid) (fun _ => True) where
  dispose st other c n a e := Events.sessionDisposer_moved g st other c n a e
  clear st _ before := by
    intro c hc ref
    obtain ⟨old, mem, rfl⟩ := List.mem_map.mp hc
    exact before old mem (Option.filter_eq_some_iff.mp ref).1
  move st i _ _ _ _ before := by
    intro c' hc ref
    change c' ∈ st.clients.set i _ at hc
    rcases List.mem_or_eq_of_mem_set hc with old | rfl
    · exact before c' old ref
    · simp at ref
  detach st i _ _ before := by
    intro c' hc ref
    change c' ∈ st.clients.set i _ at hc
    rcases List.mem_or_eq_of_mem_set hc with old | rfl
    · exact before c' old ref
    · simp [Events.leaveSession] at ref
  exit st i _ _ before := by
    intro c' hc ref
    change c' ∈ st.clients.set i _ at hc
    rcases List.mem_or_eq_of_mem_set hc with old | rfl
    · exact before c' old ref
    · simp [Clients.sessionExit] at ref
  recount _ before := before
  close st s _ _ before := by
    refine ⟨fun c hc => ?_, fun _ _ => trivial⟩
    have hc' : c ∈ (Groups.destroyMember st s pin).1.clients := hc
    rw [Groups.destroyMember_clients] at hc'
    exact before c hc'
  moved _ _ _ _ _ := trivial
  marker _ _ := trivial

private theorem keySteps (g : Given) (pin : Option Nat) (st0 : State) :
    Events.VisitSteps (Events.groupsSweep g pin)
      (fun st => st.clients.map clientKey = st0.clients.map clientKey) (fun _ => True) where
  dispose st sid c n a e := Events.sessionDisposer_moved g st sid c n a e
  clear _ _ before := ((List.map_map ..).trans (List.map_congr_left fun _ _ => rfl)).trans before
  move st i c id here _ before := by
    change (st.clients.set i { c with session := some id, lastSession := none, focused := true }).map clientKey = _
    exact (Events.map_set_of_getElem? clientKey st.clients i c
      { c with session := some id, lastSession := none, focused := true } here rfl).trans before
  detach st i c here before := by
    change (st.clients.set i (Events.leaveSession c)).map clientKey = _
    exact (Events.map_set_of_getElem? clientKey st.clients i c (Events.leaveSession c) here rfl).trans before
  exit st i c here before := by
    change (st.clients.set i (Clients.sessionExit c)).map clientKey = _
    exact (Events.map_set_of_getElem? clientKey st.clients i c (Clients.sessionExit c) here rfl).trans before
  recount _ before := before
  close st s _ _ before :=
    ⟨(congrArg (List.map clientKey) (Groups.destroyMember_clients st s pin)).trans before, fun _ _ => trivial⟩
  moved _ _ _ _ _ := trivial
  marker _ _ := trivial

theorem windowDispositionSwept_frame (g : Given) (deferExit : Bool) (st : State) (sid : Nat)
    (pin : Option Nat) : Groups.DispositionFrame pin st (Events.windowDispositionSwept g deferExit st sid pin).1 := by
  have visited := (Events.visitSession_holds (frameSteps g pin st) st sid (clients_dispositionFrame st _)).1
  unfold Events.windowDispositionSwept
  rcases out : Events.visitSession (Events.groupsSweep g pin) st sid with ⟨after, events⟩
  rw [out] at visited
  exact visited.trans ((clients_dispositionFrame after (Events.strandClients after sid).clients).trans
    (clients_dispositionFrame (Events.strandClients after sid) _))

theorem windowDispositionSwept_refs (g : Given) (deferExit : Bool) (st : State) (sid : Nat)
    (pin : Option Nat) (refs : Groups.DispositionRefs st) :
    Groups.DispositionRefs (Events.windowDispositionSwept g deferExit st sid pin).1 ∧
      ∀ c ∈ (Events.windowDispositionSwept g deferExit st sid pin).1.clients, c.session ≠ some sid := by
  have visited := (Events.visitSession_holds (refsSteps g pin) st sid ((refsSteps g pin).clear st sid refs)).1
  unfold Events.windowDispositionSwept
  rcases out : Events.visitSession (Events.groupsSweep g pin) st sid with ⟨after, events⟩
  rw [out] at visited
  dsimp only at visited ⊢
  have stranded : ∀ c ∈ (Events.strandClients after sid).clients,
      (∀ id, c.session = some id → ∃ s ∈ after.sessions, s.id = id) ∧ c.session ≠ some sid := by
    intro c hc
    obtain ⟨old, mem, rfl⟩ := List.mem_map.mp hc
    by_cases here : (old.session == some sid) = true
    · simp only [here, ite_true]
      exact ⟨fun id ref => by simp [Clients.sessionExit] at ref, by simp [Clients.sessionExit]⟩
    · simp only [here, Bool.false_eq_true, ite_false]
      exact ⟨fun id ref => visited old mem id ref, fun eq => here (beq_iff_eq.mpr eq)⟩
  constructor
  · intro c hc id ref
    exact (stranded c ((Events.retireClients_sublist _ _ _).subset hc)).1 id ref
  · intro c hc
    exact (stranded c ((Events.retireClients_sublist _ _ _).subset hc)).2

theorem windowDispositionSwept_cleared (g : Given) (deferExit : Bool) (st : State) (sid : Nat)
    (pin : Option Nat) :
    ∀ c ∈ (Events.windowDispositionSwept g deferExit st sid pin).1.clients, c.lastSession ≠ some sid := by
  have start : ∀ c ∈ (Events.clearLastSession st sid).clients, c.lastSession ≠ some sid := by
    intro c hc ref
    obtain ⟨old, _, rfl⟩ := List.mem_map.mp hc
    simp at ref
  have visited := (Events.visitSession_holds (clearedSteps g pin sid) st sid start).1
  unfold Events.windowDispositionSwept
  rcases out : Events.visitSession (Events.groupsSweep g pin) st sid with ⟨after, events⟩
  rw [out] at visited
  dsimp only at visited ⊢
  intro c hc ref
  obtain ⟨old, mem, rfl⟩ := List.mem_map.mp ((Events.retireClients_sublist _ _ _).subset hc)
  by_cases here : (old.session == some sid) = true
  · simp [here, Clients.sessionExit] at ref
  · simp only [here, Bool.false_eq_true, ite_false] at ref
    exact visited old mem ref

theorem windowDispositionSwept_aligned (g : Given) (deferExit : Bool) (st : State) (sid : Nat)
    (pin : Option Nat) :
    ∃ zs : List Client, zs.map clientKey = st.clients.map clientKey ∧
      (Events.windowDispositionSwept g deferExit st sid pin).1.clients.Sublist zs := by
  have visited := (Events.visitSession_holds (keySteps g pin st) st sid
    ((List.map_map ..).trans (List.map_congr_left fun _ _ => rfl))).1
  unfold Events.windowDispositionSwept
  rcases out : Events.visitSession (Events.groupsSweep g pin) st sid with ⟨after, events⟩
  rw [out] at visited
  dsimp only at visited ⊢
  refine ⟨(Events.strandClients after sid).clients, ?_, Events.retireClients_sublist _ _ _⟩
  refine Eq.trans ?_ visited
  refine (List.map_map ..).trans (List.map_congr_left fun c _ => ?_)
  by_cases here : c.session = some sid <;> simp [Function.comp_def, here, Clients.sessionExit]

theorem windowDispositionSwept_contract (g : Given) (deferExit : Bool) (st : State) (sid : Nat)
    (pin : Option Nat) :
    let next := (windowSessionDispose g deferExit st sid pin).1
    Groups.DispositionFrame pin st next ∧
      (Groups.DispositionRefs st → Groups.DispositionRefs next ∧ ∀ c ∈ next.clients, c.session ≠ some sid) := by
  let swept := (Events.windowDispositionSwept g deferExit st sid pin).1
  refine ⟨(windowDispositionSwept_frame g deferExit st sid pin).trans (Clients.finishDisposition_frame swept), ?_⟩
  intro refs
  have sweptRefs := windowDispositionSwept_refs g deferExit st sid pin refs
  constructor
  · intro c hc id ref
    obtain ⟨old, oldMem, rfl⟩ := List.mem_map.mp hc
    obtain ⟨row, rowMem, key⟩ := sweptRefs.1 old oldMem id ref
    exact ⟨_, List.mem_map_of_mem rowMem, key⟩
  · intro c hc ref
    obtain ⟨old, oldMem, rfl⟩ := List.mem_map.mp hc
    exact sweptRefs.2 old oldMem ref

theorem windowSessionDispose_contract (g : Given) (deferExit : Bool) :
    Groups.DisposeContract (some (windowSessionDispose g deferExit)) :=
  fun st sid pin => windowDispositionSwept_contract g deferExit st sid pin

theorem windowSessionDispose_aligned (g : Given) (deferExit : Bool) (st : State) (sid : Nat)
    (pin : Option Nat) :
    ∃ zs : List Client, zs.map clientKey = st.clients.map clientKey ∧
      (windowSessionDispose g deferExit st sid pin).1.clients.Sublist zs := by
  obtain ⟨zs, keys, sub⟩ := windowDispositionSwept_aligned g deferExit st sid pin
  let swept := (Events.windowDispositionSwept g deferExit st sid pin).1
  let finish := fun c : Client =>
    { c with lastSession := c.lastSession.filter (swept.sessions.map Session.id).contains }
  have eq : (windowSessionDispose g deferExit st sid pin).1.clients = swept.clients.map finish := rfl
  refine ⟨zs.map finish, ?_, by rw [eq]; exact sub.map finish⟩
  rw [List.map_map, ← keys]
  exact List.map_congr_left fun _ _ => rfl

private theorem filterMap_congr_mem {f g : Client → Option Client} :
    ∀ (l : List Client), (∀ x ∈ l, f x = g x) → l.filterMap f = l.filterMap g
  | [], _ => rfl
  | x :: l, h => by
    have head : f x = g x := h x (List.mem_cons.mpr (Or.inl rfl))
    have rest := filterMap_congr_mem l (fun y m => h y (List.mem_cons.mpr (Or.inr m)))
    simp only [List.filterMap_cons, head, rest]

theorem aligned_lookup {xs zs ys : List Client} (keys : zs.map clientKey = xs.map clientKey)
    (sub : ys.Sublist zs) (distinct : (xs.map Client.created).Nodup) :
    ys = xs.filterMap fun c => ys.find? (sameDispositionClient c) := by
  induction sub generalizing xs with
  | slnil =>
    cases xs with
    | nil => rfl
    | cons _ _ => simp at keys
  | @cons kept rest z sub ih =>
    cases xs with
    | nil => simp at keys
    | cons x xs =>
      simp only [List.map_cons, List.cons.injEq] at keys
      simp only [List.map_cons, List.nodup_cons] at distinct
      have absent : kept.find? (sameDispositionClient x) = none := by
        rw [List.find?_eq_none]
        intro y mem same
        have stamp : y.created ∈ xs.map Client.created := by
          have key := List.mem_map_of_mem (f := clientKey) (sub.subset mem)
          rw [keys.2] at key
          obtain ⟨w, wm, wk⟩ := List.mem_map.mp key
          exact List.mem_map.mpr ⟨w, wm, congrArg Prod.fst wk⟩
        simp only [sameDispositionClient, Bool.and_eq_true, beq_iff_eq] at same
        exact distinct.1 (same.1 ▸ stamp)
      simp only [List.filterMap_cons, absent]
      exact ih keys.2 distinct.2
  | @cons_cons kept rest z sub ih =>
    cases xs with
    | nil => simp at keys
    | cons x xs =>
      simp only [List.map_cons, List.cons.injEq] at keys
      simp only [List.map_cons, List.nodup_cons] at distinct
      have created : z.created = x.created := congrArg Prod.fst keys.1
      have named : z.name = x.name := congrArg Prod.snd keys.1
      have head : (z :: kept).find? (sameDispositionClient x) = some z := by
        apply List.find?_cons_of_pos
        simp [sameDispositionClient, created, named]
      have tail : xs.filterMap (fun c => (z :: kept).find? (sameDispositionClient c)) =
          xs.filterMap (fun c => kept.find? (sameDispositionClient c)) := by
        apply filterMap_congr_mem
        intro c mem
        apply List.find?_cons_of_neg
        intro same
        simp only [sameDispositionClient, Bool.and_eq_true, beq_iff_eq] at same
        exact distinct.1 (by rw [← created, ← same.1]; exact List.mem_map_of_mem mem)
      simp only [List.filterMap_cons, head, tail]
      rw [← ih keys.2 distinct.2]

abbrev DispositionVisit := State × Session × Option Nat

def windowDispositionClient (g : Given) (deferExit : Bool) (visit : DispositionVisit)
    (c : Client) : Option Client :=
  let (st, s, pin) := visit
  (windowSessionDispose g deferExit st s.id pin).1.clients.find? (sameDispositionClient c)

theorem windowDispositionClient_same {g : Given} {deferExit : Bool} {visit : DispositionVisit}
    {c next : Client} (edit : windowDispositionClient g deferExit visit c = some next) :
    sameDispositionClient c next = true := by
  obtain ⟨st, s, pin⟩ := visit
  exact List.find?_some edit

theorem filterMap_created {f : Client → Option Client}
    (same : ∀ c next, f c = some next → sameDispositionClient c next = true) :
    ∀ clients : List Client, ((clients.filterMap f).map Client.created).Sublist (clients.map Client.created)
  | [] => .slnil
  | c :: rest => by
    cases edited : f c with
    | none => simpa [edited] using (filterMap_created same rest).cons c.created
    | some next =>
      have key := same c next edited
      simp only [sameDispositionClient, Bool.and_eq_true, beq_iff_eq] at key
      simpa [edited, ← key.1] using (filterMap_created same rest).cons_cons c.created

private theorem destroyMember_filters_moves (st : State) (s : Session) (pin : Option Nat) :
    (Groups.destroyMember st s pin).2.filter (·.name == "client-session-changed") = [] := by
  have drained (state : State) (links : List Winlink) :
      (Groups.drainLinks state s.id [] pin links).2.filter (·.name == "client-session-changed") = [] := by
    induction links generalizing state with
    | nil => rfl
    | cons link rest ih =>
      simp only [Groups.drainLinks, List.any_nil, Bool.false_eq_true, ite_false, List.filter_append, ih]
      split <;> simp [Groups.Event.name]
  unfold Groups.destroyMember
  dsimp only
  rw [List.filter_append, List.filter_append, drained]
  cases s.group <;> simp [Groups.Event.name]

theorem closeSwept_filters_moves (g : Given) (pin : Option Nat) (st : State) (id : Nat) :
    (Events.closeSwept (Events.groupsSweep g pin) st id).2.filter (·.name == "client-session-changed") = [] := by
  unfold Events.closeSwept
  split
  · rfl
  · split
    · exact (by decide +kernel :
        [Groups.Event.hook Groups.reentrySweepFailure].filter (·.name == "client-session-changed") = [])
    · show ((Groups.destroyMember st _ pin).2 ++ _).filter (·.name == "client-session-changed") = []
      rw [List.filter_append, destroyMember_filters_moves]
      split <;> decide +kernel

theorem turnEvents_groups (g : Given) (pin : Option Nat) (st after : State) (i : Nat) (next : Option Client) :
    let moved := Events.turnEvents (Events.groupsSweep g pin) st after i next
    moved = [.hook "client-session-changed"] ∨ moved = [.hook Groups.reentrySweepFailure] ∨ moved = [] := by
  unfold Events.turnEvents
  split
  · split
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

theorem windowVisit_order (g : Given) (pin : Option Nat) (inner : Nat → State → State × List Groups.Event)
    (free : List Nat) (sid : Nat) (st : State) :
    let rules := Events.groupsSweep g pin
    let rounds := Events.turnRounds rules free sid inner (List.range st.clients.length) (rules.dispose st sid)
      (Events.clearLastSession st sid)
    (Events.visitFrame rules inner free sid st).2 = Events.turnEventsOf rounds ∧
      (rounds.map Prod.fst).Sublist (List.range st.clients.length) ∧
      ∀ r ∈ rounds, (r.2.1 = [.hook "client-session-changed"] ∨ r.2.1 = [.hook Groups.reentrySweepFailure] ∨
        r.2.1 = []) ∧ ∀ swept ∈ r.2.2, swept.2.2.filter (·.name == "client-session-changed") = [] := by
  have order := Events.visitFrame_order (Events.groupsSweep g pin) inner free sid st
  refine ⟨order.1, order.2, ?_⟩
  exact Events.turnRounds_all (Events.groupsSweep g pin) free sid inner
    (fun moved => moved = [.hook "client-session-changed"] ∨ moved = [.hook Groups.reentrySweepFailure] ∨ moved = [])
    (fun closed => closed.filter (·.name == "client-session-changed") = [])
    (fun st after i next => turnEvents_groups g pin st after i next)
    (fun st id => closeSwept_filters_moves g pin st id) _ _ _

theorem windowSessionDispose_edits (g : Given) (st : State) (s : Session) (deferExit : Bool)
    (pin : Option Nat) (distinct : (st.clients.map Client.created).Nodup) :
    (windowSessionDispose g deferExit st s.id pin).1.clients =
      st.clients.filterMap (windowDispositionClient g deferExit (st, s, pin)) := by
  obtain ⟨zs, keys, sub⟩ := windowSessionDispose_aligned g deferExit st s.id pin
  exact aligned_lookup keys sub distinct

theorem completeDisposition_clients (state : State) (moved : List Groups.Event) (victim : Nat)
    (pin : Option Nat) : (Groups.completeDisposition state moved victim pin).1.clients = state.clients := by
  unfold Groups.completeDisposition
  split
  · rfl
  · exact Groups.destroyMember_clients _ _ _

private theorem drainLinks_clients (state : State) (sid : Nat) (kept : List Winlink) (pin : Option Nat)
    (links : List Winlink) : (Groups.drainLinks state sid kept pin links).1.clients = state.clients := by
  induction links generalizing state with
  | nil => rfl
  | cons link rest ih =>
    rw [Groups.drainLinks]
    dsimp only
    rw [ih]
    unfold Sessions.releaseWindow
    split <;> split <;> rfl

theorem destroyMember_clientsWF {st : State} (s : Session) (pin : Option Nat)
    (before : Clients.ClientsWF st)
    (cleared : ∀ c ∈ st.clients, c.lastSession ≠ some s.id) :
    Clients.ClientsWF (Groups.destroyMember st s pin).1 := by
  have drained (state : State) (links : List Winlink) :
      (Groups.drainLinks state s.id [] pin links).1.sessions = state.sessions := by
    induction links generalizing state with
    | nil => rfl
    | cons link rest ih =>
      rw [Groups.drainLinks]
      dsimp only
      rw [ih]
      unfold Sessions.releaseWindow
      split <;> split <;> rfl
  let after := (Groups.destroyMember st s pin).1
  have sessions : after.sessions =
      (st.sessions.filter (·.id != s.id)).map (fun row =>
        { row with dormantMark := row.dormantMark.filter (fun mark => mark.1.session != s.id) }) := by
    unfold after Groups.destroyMember
    dsimp only
    rw [drained]
    rfl
  have clients : after.clients = st.clients := by
    unfold after Groups.destroyMember
    dsimp only
    rw [drainLinks_clients]
    rfl
  refine ⟨?_, ?_⟩
  · intro c hc sid ref
    rw [clients] at hc
    obtain ⟨old, present, key⟩ := List.mem_map.mp (before.lastSessions c hc sid ref)
    have distinct : sid ≠ s.id := fun eq => cleared c hc (eq ▸ ref)
    rw [sessions, List.map_map]
    exact List.mem_map.mpr ⟨old, List.mem_filter.mpr ⟨present, by simp [key, distinct]⟩, key⟩
  · intro row mem
    rw [sessions] at mem
    obtain ⟨old, present, rfl⟩ := List.mem_map.mp mem
    rw [clients]
    exact before.counts old (List.mem_filter.mp present).1

theorem destroyGroup_rawClientsWF (g : Given) (st : State) (s : Session) (pin : Option Nat)
    (deferExit : Bool) (before : Clients.ClientsWF st) :
    Sessions.Outcomes (Groups.destroyGroup st s pin (some (windowSessionDispose g deferExit)))
      (fun out => Clients.ClientsWF out.1 ∧ Clients.finishDisposition out.1 = out.1) (fun _ => False) := by
  unfold Groups.destroyGroup
  generalize Groups.peers st s = candidates
  generalize ([] : List Groups.Event) = events
  induction candidates generalizing st events with
  | nil => exact ⟨before, Clients.finishDisposition_eq_self before⟩
  | cons candidate rest ih =>
    simp only [List.foldlM_cons]
    cases live : sessionById st candidate.id with
    | none =>
      simpa only [Groups.destroyCandidate, live, Bind.bind, Except.bind, Pure.pure, Except.pure, List.append_nil] using
        ih st before events
    | some victim =>
      let stage := windowSessionDispose g deferExit st victim.id pin
      have disposed : Clients.ClientsWF stage.1 := Clients.finishDisposition_clientsWF _
      have cleared : ∀ c ∈ stage.1.clients, c.lastSession ≠ some victim.id := by
        intro c hc ref
        obtain ⟨old, oldMem, rfl⟩ := List.mem_map.mp hc
        exact windowDispositionSwept_cleared g deferExit st victim.id pin old oldMem
          (Option.filter_eq_some_iff.mp ref).1
      have took : Groups.destroyCandidate pin st candidate.id (some (windowSessionDispose g deferExit)) =
          .ok (Groups.completeDisposition stage.1 stage.2 candidate.id pin) := by
        simp only [Groups.destroyCandidate, live] <;> rfl
      rw [took]
      simp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
      cases found : sessionById stage.1 candidate.id with
      | none =>
        have done : Groups.completeDisposition stage.1 stage.2 candidate.id pin = stage := by
          simp only [Groups.completeDisposition, found, Prod.eta]
        rw [done]
        exact ih stage.1 disposed (events ++ stage.2)
      | some member =>
        have key := (Sessions.session_lookup found).2.trans (Sessions.session_lookup live).2.symm
        have remains := destroyMember_clientsWF member pin disposed (by simpa only [key] using cleared)
        have done : Groups.completeDisposition stage.1 stage.2 candidate.id pin =
            ((Groups.destroyMember stage.1 member pin).1, stage.2 ++ (Groups.destroyMember stage.1 member pin).2) := by
          simp only [Groups.completeDisposition, found] <;> rfl
        rw [done]
        exact ih _ remains _

theorem destroyCandidate_disposition {g : Given} {st : State} {sid : Nat} {s : Session}
    (found : sessionById st sid = some s) (deferExit : Bool) (pin : Option Nat)
    (distinct : (st.clients.map Client.created).Nodup) :
    Sessions.Outcomes (Groups.destroyCandidate pin st sid (some (windowSessionDispose g deferExit)))
      (fun out => out.1.clients = st.clients.filterMap (windowDispositionClient g deferExit (st, s, pin)))
      (fun _ => False) := by
  have edits := windowSessionDispose_edits g st s deferExit pin distinct
  simp only [Groups.destroyCandidate, found, Pure.pure, Except.pure]
  exact (completeDisposition_clients _ _ _ _).trans edits

def groupDispositionVisits (g : Given) (deferExit : Bool) (pin : Option Nat) :
    List Session → State → State × List DispositionVisit
  | [], st => (st, [])
  | candidate :: rest, st =>
    match sessionById st candidate.id with
    | none => groupDispositionVisits g deferExit pin rest st
    | some s =>
      let stage := windowSessionDispose g deferExit st s.id pin
      let next := Groups.completeDisposition stage.1 stage.2 candidate.id pin
      let (after, visits) := groupDispositionVisits g deferExit pin rest next.1
      (after, (st, s, pin) :: visits)

def groupDispositionRoster (g : Given) (deferExit : Bool) (visits : List DispositionVisit)
    (original : List Client) : List Client :=
  visits.foldl (fun clients visit => clients.filterMap (windowDispositionClient g deferExit visit)) original

theorem groupDispositionRoster_created (g : Given) (deferExit : Bool) (visits : List DispositionVisit)
    (clients : List Client) :
    ((groupDispositionRoster g deferExit visits clients).map Client.created).Sublist
      (clients.map Client.created) := by
  induction visits generalizing clients with
  | nil => exact List.Sublist.refl _
  | cons visit rest ih =>
    exact (ih _).trans (filterMap_created (fun _ _ edit => windowDispositionClient_same edit) clients)

theorem destroyGroup_disposition (g : Given) (deferExit : Bool) (st : State)
    (s : Session) (pin : Option Nat) :
    Sessions.Outcomes (Groups.destroyGroup st s pin (some (windowSessionDispose g deferExit)))
      (fun out =>
        let view := groupDispositionVisits g deferExit pin (Groups.peers st s) st
        out.1 = view.1 ∧ ((st.clients.map Client.created).Nodup →
          out.1.clients = groupDispositionRoster g deferExit view.2 st.clients))
      (fun _ => False) := by
  unfold Groups.destroyGroup
  generalize Groups.peers st s = victims
  generalize ([] : List Groups.Event) = history
  induction victims generalizing st history with
  | nil => exact ⟨rfl, fun _ => rfl⟩
  | cons victim rest ih =>
    simp only [List.foldlM_cons]
    cases found : sessionById st victim.id with
    | none =>
      have skip : groupDispositionVisits g deferExit pin (victim :: rest) st =
          groupDispositionVisits g deferExit pin rest st := by
        simp only [groupDispositionVisits, found]
      simp only [Groups.destroyCandidate, found, Bind.bind, Except.bind, Pure.pure, Except.pure,
        List.append_nil, skip]
      exact ih st history
    | some member =>
      let stage := windowSessionDispose g deferExit st member.id pin
      let removed := Groups.completeDisposition stage.1 stage.2 victim.id pin
      have took : Groups.destroyCandidate pin st victim.id (some (windowSessionDispose g deferExit)) =
          .ok removed := by
        simp only [Groups.destroyCandidate, found] <;> rfl
      have visits : groupDispositionVisits g deferExit pin (victim :: rest) st =
          ((groupDispositionVisits g deferExit pin rest removed.1).1,
            (st, member, pin) :: (groupDispositionVisits g deferExit pin rest removed.1).2) := by
        simp only [groupDispositionVisits, found] <;> rfl
      rw [took]
      simp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
      refine (ih removed.1 (history ++ removed.2)).mono (fun out later => ?_) (fun _ impossible => impossible)
      dsimp only at later ⊢
      rw [visits]
      refine ⟨later.1, fun distinct => ?_⟩
      have edits : removed.1.clients = st.clients.filterMap (windowDispositionClient g deferExit (st, member, pin)) :=
        (completeDisposition_clients _ _ _ _).trans (windowSessionDispose_edits g st member deferExit pin distinct)
      have shrink : (removed.1.clients.map Client.created).Nodup := by
        rw [edits]
        exact (filterMap_created (fun _ _ edit => windowDispositionClient_same edit) st.clients).nodup distinct
      rw [later.2 shrink, edits]
      rfl

theorem detachLastLink_disposition (g : Given) (deferExit : Bool) (st : State)
    (s : Session) (link : Winlink) (pin : Option Nat) (last : s.links.length = 1) :
    Sessions.Outcomes (Groups.detachLink st s link pin (some (windowSessionDispose g deferExit)))
      (fun out =>
        let view := groupDispositionVisits g deferExit pin (Groups.peers st s) st
        out.1 = view.1 ∧ ((st.clients.map Client.created).Nodup →
          out.1.clients = groupDispositionRoster g deferExit view.2 st.clients))
      (fun _ => False) := by
  simpa only [Groups.detachLink, last, beq_self_eq_true, ite_true] using
    destroyGroup_disposition g deferExit st s pin

def WindowDispositionRoster (g : Given) (deferExit : Bool) (before after : State) : Prop :=
  ∃ visits, after.clients = groupDispositionRoster g deferExit visits before.clients

def linkDispositionView (g : Given) (deferExit : Bool) (st : State) (s : Session)
    (link : Winlink) (pin : Option Nat) : State × List DispositionVisit :=
  if s.links.length = 1 then groupDispositionVisits g deferExit pin (Groups.peers st s) st
  else ((Groups.syncFrom (Groups.detachedSlot st s link pin).1 s.id pin).1, [])

theorem detachLink_disposition (g : Given) (deferExit : Bool) (st : State)
    (s : Session) (link : Winlink) (pin : Option Nat) :
    Sessions.Outcomes (Groups.detachLink st s link pin (some (windowSessionDispose g deferExit)))
      (fun after =>
        let view := linkDispositionView g deferExit st s link pin
        after.1 = view.1 ∧ ((st.clients.map Client.created).Nodup →
          after.1.clients = groupDispositionRoster g deferExit view.2 st.clients))
      (fun _ => False) := by
  have selected (state : State) (receiver : Session) (target : Option Nat) :
      (target.elim (state, []) (Groups.selectSlot state receiver)).1.clients = state.clients := by
    cases target with
    | none => rfl
    | some slot =>
      change (Groups.selectSlot state receiver slot).1.clients = state.clients
      unfold Groups.selectSlot
      split
      · split
        · rfl
        · exact Sessions.select_clients state receiver slot
      · rfl
  have synced (state : State) (sid did : Nat) : (Groups.syncOne state sid did pin).1.clients = state.clients := by
    unfold Groups.syncOne
    split
    · rfl
    · split
      · rename_i sender receiver _ _
        split
        · rfl
        · dsimp only
          let prepared := (Groups.chooseOldCurrent sender receiver).elim (state, []) (Groups.selectSlot state receiver)
          have same : prepared.1.clients = state.clients := selected state receiver _
          split
          · unfold Groups.rebuildPeer
            split
            · exact same
            · rw [drainLinks_clients]
              exact same
          · exact same
      · rfl
  have syncedAll (state : State) (sid : Nat) : (Groups.syncFrom state sid pin).1.clients = state.clients := by
    have loop (xs : List Session) (a : State × List Groups.Event) :
        (xs.foldl (fun (state, history) p =>
          let (next, emitted) := Groups.syncOne state sid p.id pin
          (next, history ++ emitted)) a).1.clients = a.1.clients := by
      induction xs generalizing a with
      | nil => rfl
      | cons p rest ih => rw [List.foldl_cons, ih]; exact synced a.1 sid p.id
    unfold Groups.syncFrom
    split
    · rfl
    · exact loop _ _
  have slot : (Groups.detachedSlot st s link pin).1.clients = st.clients := by
    unfold Groups.detachedSlot
    dsimp only
    generalize (if (Sessions.detach st s link pin).2.contains "session-window-changed" then
        (sessionById (Sessions.detach st s link pin).1 s.id).bind
          (fun live => linkAt live live.current) else none) = current
    cases current <;> exact Sessions.detach_clients st s link pin
  by_cases last : s.links.length = 1
  · refine (detachLastLink_disposition g deferExit st s link pin last).mono (fun out group => ?_)
      (fun _ impossible => impossible)
    simpa only [linkDispositionView, last, ite_true] using group
  · have many : (s.links.length == 1) = false := by simpa using last
    simp only [Groups.detachLink, many, Bool.false_eq_true, ite_false]
    exact ⟨by simp only [linkDispositionView, last, ite_false],
      fun _ => by simpa only [linkDispositionView, last, ite_false, groupDispositionRoster, List.foldl_nil] using
        (syncedAll _ _).trans slot⟩

def hostedDispositionVisits (g : Given) (deferExit : Bool) (wid sid : Nat) (pin : Option Nat) :
    Nat → State → State × List DispositionVisit
  | 0, st => (st, [])
  | fuel + 1, st =>
    match sessionById st sid with
    | none => (st, [])
    | some s =>
      match s.links.find? (·.window == wid) with
      | none => (st, [])
      | some link =>
        let beforeNext := linkDispositionView g deferExit st s link pin
        let after := hostedDispositionVisits g deferExit wid sid pin fuel beforeNext.1
        (after.1, beforeNext.2 ++ after.2)

def windowDispositionVisit (g : Given) (deferExit : Bool) (wid : Nat) (rekey : Bool)
    (st : State) (sid : Nat) : State × List DispositionVisit :=
  match sessionById st sid with
  | none => (st, [])
  | some s =>
    if !s.links.any (·.window == wid) then (st, [])
    else
      let view := hostedDispositionVisits g deferExit wid s.id (some wid) s.links.length st
      (if rekey then Groups.renumberGroup g view.1 s.id else view.1, view.2)

def windowRemovalVisits (g : Given) (deferExit : Bool) (wid : Nat) (rekey : Bool) :
    List Nat → State → State × List DispositionVisit
  | [], st => (st, [])
  | sid :: rest, st =>
    let first := windowDispositionVisit g deferExit wid rekey st sid
    let later := windowRemovalVisits g deferExit wid rekey rest first.1
    (later.1, first.2 ++ later.2)

def killWindowRemovalTrace (g : Given) (deferExit : Bool) (st : State) (wid : Nat) (rekey : Bool) :
    List DispositionVisit :=
  (windowRemovalVisits g deferExit wid rekey (st.sessions.map Session.id) st).2

theorem killWindowId_disposition (g : Given) (deferExit : Bool) (st : State) (wid : Nat) (rekey : Bool) :
    Sessions.Outcomes (Groups.killWindowId g st wid rekey (some (windowSessionDispose g deferExit)))
      (fun after =>
        after.1 = (Sessions.releaseWindow
          (windowRemovalVisits g deferExit wid rekey (st.sessions.map Session.id) st).1 wid).1 ∧
        ((st.clients.map Client.created).Nodup → after.1.clients =
          groupDispositionRoster g deferExit (killWindowRemovalTrace g deferExit st wid rekey) st.clients))
      (fun _ => False) := by
  let dispose := some (windowSessionDispose g deferExit)
  let follows (before : State) (view : State × List DispositionVisit) (after : State) :=
    after = view.1 ∧ ((before.clients.map Client.created).Nodup →
      after.clients = groupDispositionRoster g deferExit view.2 before.clients)
  have compose {a b c : State} {seen later : List DispositionVisit}
      (first : (a.clients.map Client.created).Nodup →
        b.clients = groupDispositionRoster g deferExit seen a.clients)
      (next : (b.clients.map Client.created).Nodup →
        c.clients = groupDispositionRoster g deferExit later b.clients) :
      (a.clients.map Client.created).Nodup →
        c.clients = groupDispositionRoster g deferExit (seen ++ later) a.clients := by
    intro distinct
    have firstEq := first distinct
    have shrink : (b.clients.map Client.created).Nodup := by
      rw [firstEq]
      exact (groupDispositionRoster_created g deferExit seen a.clients).nodup distinct
    have nextEq := next shrink
    unfold groupDispositionRoster at firstEq nextEq ⊢
    rwa [List.foldl_append, ← firstEq]
  have renumbered (state : State) (sid : Nat) : (Groups.renumberGroup g state sid).clients = state.clients := by
    have one (state : State) (s : Session) : (Groups.renumberOne g state s).clients = state.clients := by
      have same : (Sessions.renumber g state s).clients = state.clients := by
        unfold Sessions.renumber
        dsimp only
        split <;> rfl
      unfold Groups.renumberOne
      dsimp only
      split
      · rfl
      · split <;> exact same
    have many (xs : List Session) (state : State) :
        (xs.foldl (Groups.renumberOne g) state).clients = state.clients := by
      induction xs generalizing state with
      | nil => rfl
      | cons s rest ih => rw [List.foldl_cons, ih, one]
    unfold Groups.renumberGroup
    split
    · rfl
    · split
      · rfl
      · exact many _ _
  have hosted (sid fuel : Nat) (state : State) :
      Sessions.Outcomes (Groups.killHosted wid sid (some wid) dispose fuel state)
        (fun next => follows state (hostedDispositionVisits g deferExit wid sid (some wid) fuel state) next.1)
        (fun _ => False) := by
    induction fuel generalizing state with
    | zero => exact ⟨rfl, fun _ => rfl⟩
    | succ fuel ih =>
      simp only [Groups.killHosted, hostedDispositionVisits]
      cases found : sessionById state sid with
      | none => exact ⟨rfl, fun _ => rfl⟩
      | some s =>
        dsimp only
        cases hit : s.links.find? (·.window == wid) with
        | none => exact ⟨rfl, fun _ => rfl⟩
        | some link =>
          refine (detachLink_disposition g deferExit state s link (some wid)).bind fun stage first =>
            (ih stage.1).map fun final later => ?_
          change follows state _ final.1
          unfold follows
          dsimp only
          rw [← first.1]
          exact ⟨later.1, compose first.2 later.2⟩
  have visit (acc : State × List Groups.Event) (row : Session) :
      Sessions.Outcomes (Groups.killWindowVisit wid acc row dispose)
        (fun next => follows acc.1 (windowDispositionVisit g deferExit wid rekey acc.1 row.id)
          (Groups.rekeyVisited g rekey next).1) (fun _ => False) := by
    obtain ⟨state, events⟩ := acc
    unfold Groups.killWindowVisit windowDispositionVisit
    dsimp only
    cases found : sessionById state row.id with
    | none => cases rekey <;> exact ⟨rfl, fun _ => rfl⟩
    | some s =>
      dsimp only
      split
      · cases rekey <;> exact ⟨rfl, fun _ => rfl⟩
      · refine (hosted s.id s.links.length state).map fun next edits => ?_
        unfold follows at edits ⊢
        dsimp only at edits ⊢
        cases rekey
        · exact edits
        · exact ⟨congrArg (fun st => Groups.renumberGroup g st s.id) edits.1,
            fun distinct => (renumbered next.1 s.id).trans (edits.2 distinct)⟩
  have loop (rows : List Session) (acc : State × List Groups.Event) :
      Sessions.Outcomes (rows.foldlM (fun a s =>
        (Groups.killWindowVisit wid a s dispose).map (Groups.rekeyVisited g rekey)) acc)
        (fun next => follows acc.1 (windowRemovalVisits g deferExit wid rekey (rows.map Session.id) acc.1)
          next.1) (fun _ => False) := by
    induction rows generalizing acc with
    | nil => exact ⟨rfl, fun _ => rfl⟩
    | cons head tail ih =>
      simp only [List.foldlM_cons, List.map_cons, windowRemovalVisits]
      exact ((visit acc head).map (Q := fun next : State × List Groups.Event =>
        follows acc.1 (windowDispositionVisit g deferExit wid rekey acc.1 head.id) next.1)
        fun _ edits => edits).bind fun stage first =>
        (ih stage).mono (fun final later => by
          change follows acc.1 _ final.1
          unfold follows
          dsimp only
          rw [← first.1]
          exact ⟨later.1, compose first.2 later.2⟩) (fun _ impossible => impossible)
  unfold Groups.killWindowId
  exact (loop st.sessions (st, [])).bind fun stage edits => by
    have released : (Sessions.releaseWindow stage.1 wid).1.clients = stage.1.clients := by
      unfold Sessions.releaseWindow
      split <;> rfl
    exact ⟨congrArg (fun st => (Sessions.releaseWindow st wid).1) edits.1,
      fun distinct => released.trans (edits.2 distinct)⟩

theorem killSession_disposition {g : Given} {st : State} {inv : Invocation} {cmd : Parse.Cmd}
    {target : Find.FindState} {s : Session}
    (targeted : Sessions.resolve g st inv (flag cmd 't') .session = .ok target)
    (live : target.session.bind (sessionById st) = some s)
    (flags : (has cmd 'f' && (!has cmd 'a' || has cmd 'C')) = false)
    (closing : has cmd 'C' = false) (ok : (Clients.killSession g st inv cmd).status = .ok) :
    let result := Clients.killSession g st inv cmd
    let original := st.clients.zipIdx.map Prod.swap
    ∃ visits, visits = Clients.killSessionVisits g st s cmd ∧
      (∀ v ∈ visits, sessionById v.1 v.2.id = some v.2) ∧
      let replay := Clients.replayDispositionVisits g visits original
      replay.1.map Prod.snd = result.change.state.clients ∧
      replay.2.1.IsPrefix result.events ∧ replay.2.2 = result.output := by
  have allowed : (has cmd 'f' && (!has cmd 'a' || false)) = false := by simpa only [closing] using flags
  simp only [Clients.killSession, targeted, live, allowed, closing, Bool.false_eq_true, ite_false,
    Id.run, Pure.pure] at ok
  let ids := if has cmd 'a' then (st.sessions.filter (·.id != s.id)).map Session.id
    else if has cmd 'g' && s.group.isSome then
      (Clients.sortBy (fun a b => a.groupPosition ≤ b.groupPosition)
        (st.sessions.filter (·.group == s.group))).map Session.id
    else [s.id]
  let original := st.clients.zipIdx.map Prod.swap
  have aligned : original.map Prod.snd = st.clients := by
    rw [show original = st.clients.zipIdx.map Prod.swap from rfl, List.map_map]
    exact List.zipIdx_map_fst 0 st.clients
  cases ran : Clients.killSelected g st (flag cmd 'f') ids original with
  | error reason =>
    change (match Clients.killSelected g st (flag cmd 'f') ids original with
      | .error reason => Clients.outside st reason
      | .ok (change, events, out) => Clients.settleKill g change events out).status = .ok at ok
    simp [ran, Clients.outside, Clients.failed, Sessions.outside] at ok
  | ok response =>
    obtain ⟨change, events, out⟩ := response
    obtain ⟨visits, exactVisits, _, liveVisits, roster, notices, exits⟩ := Clients.killSelected_disposition aligned ran
    let settle := Clients.settleKill g change events out
    have exactResult : Clients.killSession g st inv cmd = settle := by
      simp only [Clients.killSession, targeted, live, allowed, closing, Bool.false_eq_true, ite_false,
        Id.run, Pure.pure]
      change (match Clients.killSelected g st (flag cmd 'f') ids original with
        | .error reason => Clients.outside st reason
        | .ok (change, events, out) => Clients.settleKill g change events out) = settle
      rw [ran]
    have success : settle.status = .ok := by
      change (match Clients.killSelected g st (flag cmd 'f') ids original with
        | .error reason => Clients.outside st reason
        | .ok (change, events, out) => Clients.settleKill g change events out).status = .ok at ok
      simpa only [ran] using ok
    have adjusted : settle.change.state.clients = change.state.clients ∧
        events.IsPrefix settle.events ∧ settle.output = out := by
      cases cascade : Clients.autoDestroy g change.state with
      | true => simp [settle, Clients.settleKill, Clients.resizeSettled, cascade, Clients.outside, Clients.failed, Sessions.outside] at success
      | false =>
        cases deferred : g.deferWindowSizes with
        | true =>
          simp only [settle, Clients.settleKill, Clients.resizeSettled, cascade, deferred, Bool.false_eq_true, ite_false, ite_true]
          exact ⟨trivial, ⟨[], List.append_nil _⟩, trivial⟩
        | false =>
          cases sized : Sizes.planResize g change.state (change.state.windows.map Window.id) with
          | error reason =>
            simp [settle, Clients.settleKill, Clients.resizeSettled, cascade, deferred, sized, Clients.outside, Clients.failed,
              Sessions.outside] at success
          | ok plan =>
            simp only [settle, Clients.settleKill, Clients.resizeSettled, cascade, deferred, sized, Bool.false_eq_true, ite_false]
            exact ⟨applyResizePlan_clients _ _ _, ⟨_, rfl⟩, trivial⟩
    refine ⟨visits, exactVisits, liveVisits, ?_⟩
    change (Clients.replayDispositionVisits g visits original).1.map Prod.snd = _ ∧
      (Clients.replayDispositionVisits g visits original).2.1.IsPrefix _ ∧
      (Clients.replayDispositionVisits g visits original).2.2 = _
    rw [roster, notices, exits]
    rw [← exactResult] at adjusted
    exact ⟨adjusted.1.symm, adjusted.2.1, adjusted.2.2.symm⟩

theorem dispositionRenumberSafe_sound {g : Given} {st : State}
    (safe : dispositionRenumberSafe g st = true) : Groups.SafeGroupedKill g st := by
  unfold dispositionRenumberSafe at safe
  rcases Bool.or_eq_true_iff.mp safe with off | both
  · apply Or.inl
    intro id present
    obtain ⟨tree, mem, rfl⟩ := List.mem_map.mp present
    exact beq_iff_eq.mp (List.all_eq_true.mp off tree mem)
  · obtain ⟨distinct, bases⟩ := Bool.and_eq_true_iff.mp both
    refine Or.inr (Or.inl ⟨fun s mem => of_decide_eq_true (List.all_eq_true.mp distinct s mem), ?_⟩)
    intro a ha b hb grouped same
    have hit := List.all_eq_true.mp (List.all_eq_true.mp bases a ha) b hb
    cases h : a.group with
    | none => simp [h] at grouped
    | some key => simpa [← same, h] using hit

theorem dispositionBreakSameGroup_sound {g : Given} {st : State} {inv : Invocation} {cmd : Parse.Cmd}
    (safe : dispositionBreakSameGroup g st inv cmd = false) :
    ¬ ((Panes.has cmd 'a' = true ∨ Panes.has cmd 'b' = true) ∧ Panes.BreakSameGroup g st inv cmd) := by
  rintro ⟨flags, source, target, w, src, dst, hs, ht, hw, one, hsrc, hdst, group⟩
  have flagSet : (has cmd 'a' || has cmd 'b') = true :=
    Bool.or_eq_true_iff.mpr (by simpa only [panes_has_eq] using flags)
  change source.session.bind (sessionById st) = some src at hsrc
  change target.session.bind (sessionById st) = some dst at hdst
  simp [dispositionBreakSameGroup, flagSet, panes_flag_eq, hs, ht, hw, one, hsrc, hdst, group] at safe

theorem dispositionMoveWindowUnsafe_sound {g : Given} {st : State} {inv : Invocation} {cmd : Parse.Cmd}
    (safe : dispositionMoveWindowUnsafe g st inv cmd = false) :
    ¬ Groups.RelocationInputException g st inv cmd true := by
  have ren : has cmd 'r' = false := (Bool.or_eq_false_iff.mp safe).1
  simp only [Groups.RelocationInputException, ren, Bool.and_false, Bool.false_eq_true, ite_false]
  rintro (⟨flags, source, src, target, dst, hs, hsrc, ht, hdst, group⟩ | ⟨noSource, source, src, hs, hsrc, opt⟩)
  · have flagSet : (has cmd 'a' || has cmd 'b') = true := Bool.or_eq_true_iff.mpr flags
    simp [dispositionMoveWindowUnsafe, ren, hs, hsrc, flagSet, ht, hdst, group] at safe
  · simp [dispositionMoveWindowUnsafe, ren, hs, hsrc, noSource, opt] at safe

theorem dispositionInputGuard_renumber {g : Given} {st : State} {sid : Nat}
    (blocked : Groups.blockedRenumber g st sid = true) :
    ∃ s, sessionById st sid = some s ∧
      Sessions.optionNumber g st (.session sid) "renumber-windows" ≠ 0 ∧
      ∃ p ∈ Groups.peers st s, Sessions.renumberCollision g st p = true ∨
        Sessions.baseIndex g st p ≠ Sessions.baseIndex g st s := by
  unfold Groups.blockedRenumber at blocked
  have enabled := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp blocked).1).2
  cases found : sessionById st sid with
  | none => simp [found] at blocked
  | some s =>
    have conflict : Groups.renumberConflict g st s = true := by
      simpa [found] using (Bool.and_eq_true_iff.mp blocked).2
    obtain ⟨p, hp, bad⟩ := List.any_eq_true.mp conflict
    refine ⟨s, rfl, by simpa using enabled, p, hp, ?_⟩
    simpa using (Bool.or_eq_true_iff.mp bad)

theorem dispositionInputGuard_break {g : Given} {st : State} {inv : Invocation} {cmd : Parse.Cmd}
    (safe : dispositionInputGuard g st inv cmd = none) (name : Panes.textOf (entryName cmd) = "break-pane") :
    dispositionBreakSameGroup (Panes.paneRunArgs g st inv cmd).1 st inv (Panes.paneRunArgs g st inv cmd).2 = false ∧
    dispositionBreakSameGroup (Panes.floatingTargetGiven g st cmd) st inv
      (Panes.withoutFlags cmd [Parse.Args.ascii 'P']) = false := by
  have result : dispositionBreakUnsafe g st inv cmd = false := by
    cases h : dispositionBreakUnsafe g st inv cmd
    · rfl
    · simp [dispositionInputGuard, name, h] at safe
  exact Bool.or_eq_false_iff.mp result

theorem dispositionInputGuard_move {g : Given} {st : State} {inv : Invocation} {cmd : Parse.Cmd}
    (safe : dispositionInputGuard g st inv cmd = none) (name : Panes.textOf (entryName cmd) = "move-window") :
    ¬ Groups.RelocationInputException g st inv cmd true := by
  apply dispositionMoveWindowUnsafe_sound
  cases h : dispositionMoveWindowUnsafe g st inv cmd
  · rfl
  · simp [dispositionInputGuard, name, h] at safe

theorem windowDispositionCommand_names {cmd : Parse.Cmd}
    (isDisposition : windowDispositionCommand (entryName cmd) = true) :
    let name := Panes.textOf (entryName cmd)
    name = "kill-window" ∨ name = "unlink-window" ∨ name = "move-window" ∨
      name = "kill-pane" ∨ name = "break-pane" ∨ name = "join-pane" ∨ name = "move-pane" := by
  simp only [windowDispositionCommand, List.map_cons, List.map_nil, List.contains_iff_mem,
    List.mem_cons, List.not_mem_nil, or_false] at isDisposition
  dsimp only
  rcases isDisposition with name | name | name | name | name | name | name <;>
    rw [name] <;> decide +kernel

theorem paneTransition_disposition_preserves {g : Given} {st : State} {inv : Invocation}
    {cmd : Parse.Cmd} {execute : Panes.Executor} (before : Panes.GroupStateWF st)
    (body : Panes.GroupStateWF (execute (Panes.paneRunArgs g st inv cmd).1 st inv
      (Panes.paneRunArgs g st inv cmd).2).state) :
    Panes.GroupStateWF (Panes.paneTransition g st inv cmd execute).state := by
  unfold Panes.paneTransition
  split
  · exact Panes.finish_property before (Panes.runZoomToggle_groupStateWF before)
  · exact Panes.completePaneStep_groupStateWF
      (Panes.decoratePaneStep_groupStateWF before (Panes.finish_property before body))

set_option maxHeartbeats 2000000 in
theorem runWindowDispositionCore_preserves {g : Given} {st : State} {inv : Invocation}
    {cmd : Parse.Cmd} {step : Step} {deferExit floating : Bool}
    (before : Panes.GroupStateWF st) (nameOk : windowDispositionCommand (entryName cmd) = true)
    (guarded : g.guardGroupRenumber = true)
    (ran : runWindowDispositionCore g st inv cmd deferExit floating = some step) :
    Panes.GroupStateWF step.state := by
  let name := Panes.textOf (entryName cmd)
  let args := Panes.paneRunArgs g st inv cmd
  let dispose := some (windowSessionDispose g deferExit)
  have contract : Groups.DisposeContract dispose := windowSessionDispose_contract g deferExit
  have names := windowDispositionCommand_names nameOk
  change name = "kill-window" ∨ name = "unlink-window" ∨ name = "move-window" ∨
    name = "kill-pane" ∨ name = "break-pane" ∨ name = "join-pane" ∨ name = "move-pane" at names
  cases checked : dispositionInputGuard g st inv cmd with
  | some reason =>
    have eq : Sessions.outside st reason = step := by simpa [runWindowDispositionCore, checked] using ran
    rw [← eq]
    exact before
  | none =>
    have safeKill : Groups.SafeGroupedKill g st := Or.inr (Or.inr guarded)
    have safePaneKill (member : name = "kill-pane" ∨ name = "join-pane" ∨ name = "move-pane") :
        Groups.SafeGroupedKill g st := by
      exact safeKill
    have safeBreak (h : name = "break-pane") :
        ¬ ((Panes.has args.2 'a' = true ∨ Panes.has args.2 'b' = true) ∧
          Panes.BreakSameGroup args.1 st inv args.2) :=
      dispositionBreakSameGroup_sound (dispositionInputGuard_break checked h).1
    have sameArgsName : Panes.textOf (Panes.entryName args.2) = name :=
      congrArg Panes.textOf (Panes.paneRunArgs_entryName g st inv cmd)
    cases floating with
    | true =>
      cases guard : floatingUnsafeReason g st inv cmd with
      | some reason =>
        have eq : Sessions.outside st reason = step := by simpa [runWindowDispositionCore, checked, guard] using ran
        rw [← eq]
        exact before
      | none =>
        have ranFloat : Panes.runFloatingUnchecked g st inv cmd dispose = some step := by
          simpa [runWindowDispositionCore, checked, guard, dispose] using ran
        have ordinary : ¬ Panes.GroupedExceptional g st inv cmd := by
          have distinct : name ≠ "swap-pane" := by
            rcases names with n | n | n | n | n | n | n <;> simp [n]
          have rawSafe : ¬ Panes.Exceptional_raw args.1 st inv args.2 := by
            simp [Panes.Exceptional_raw, Panes.swapsMarkedAcross, sameArgsName, distinct]
          change ¬ Panes.GroupedExceptionalRaw args.1 st inv args.2
          unfold Panes.GroupedExceptionalRaw
          intro bad
          rcases bad with raw | ⟨_, kills | breaks⟩
          · exact rawSafe raw
          · rw [sameArgsName] at kills
            exact kills.2 ((Panes.safeGroupedKill_paneRunArgs g st inv cmd).mpr (safePaneKill kills.1))
          · rw [sameArgsName] at breaks
            exact safeBreak breaks.1 breaks.2
        have noBreak : ¬ Panes.FloatingBreakSameGroup g st inv cmd := by
          rintro ⟨_, _, hName, flags, bad⟩
          have guard := (dispositionInputGuard_break checked hName).2
          apply dispositionBreakSameGroup_sound guard
          have flags' : Panes.has (Panes.withoutFlags cmd [Parse.Args.ascii 'P']) 'a' = true ∨
              Panes.has (Panes.withoutFlags cmd [Parse.Args.ascii 'P']) 'b' = true := by
            rwa [Panes.has_withoutFlags_ne cmd 'a' _ (by decide +kernel),
              Panes.has_withoutFlags_ne cmd 'b' _ (by decide +kernel)]
          exact ⟨flags', bad⟩
        have shape := runFloatingUnchecked_wellFormed before.1 before.2.1 guard
          (dispose := dispose) (contract := contract) (safeDispose := fun _ _ => Or.inr guarded) ranFloat
        have groups := Panes.runFloatingUnchecked_groups before ordinary noBreak
          (dispose := dispose) (contract := contract) (safeDispose := fun _ => safePaneKill) ranFloat
        exact ⟨shape.1, groups⟩
    | false =>
      rcases names with kill | unlink | move | killPane | breakPane | joinPane | movePane
      · have eq : Sessions.killGroupedWindow g st inv cmd (dispose := dispose) = step := by
          simpa [runWindowDispositionCore, checked, (show Panes.textOf (entryName cmd) = "kill-window" from kill), dispose] using ran
        rw [← eq]
        exact (Groups.killGroupedWindow_preserves_sync g st inv cmd before.1 before.2.1 before.2.2
          dispose contract).resolve_right (fun bad => bad (safeKill))
      · have eq : Sessions.unlinkGroupedWindow g st inv cmd (dispose := dispose) = step := by
          simpa [runWindowDispositionCore, checked, (show Panes.textOf (entryName cmd) = "unlink-window" from unlink), dispose] using ran
        rw [← eq]
        have shape := Groups.unlinkGroupedWindow_preserves g st inv cmd before.1 before.2.1 dispose contract
        exact ⟨shape.1, shape.2,
          Groups.unlinkGroupedWindow_synchronizes g st inv cmd before.1 before.2.1 before.2.2 dispose contract⟩
      · have eq : Sessions.commandBoundary st cmd (Sessions.relocateGroupedWindow g st inv cmd true
            (dispose := dispose)) = step := by
          simpa [runWindowDispositionCore, checked, (show Panes.textOf (entryName cmd) = "move-window" from move), dispose] using ran
        rw [← eq]
        exact (commandBoundary_preserves_bundle before
          ((Groups.relocateGroupedWindow_preserves g st inv cmd true before.1 before.2.1 before.2.2
            dispose contract).resolve_right (dispositionInputGuard_move checked move))).1
      · have eq : Panes.paneTransition g st inv cmd (Panes.killPaneGrouped dispose) = step := by
          simpa [runWindowDispositionCore, checked, (show Panes.textOf (entryName cmd) = "kill-pane" from killPane), dispose] using ran
        rw [← eq]
        apply paneTransition_disposition_preserves before
        exact Panes.killPaneGrouped_preserves args.1 inv args.2 before
          ((Panes.safeGroupedKill_paneRunArgs g st inv cmd).mpr (safePaneKill (Or.inl killPane))) dispose contract
      · have eq : Panes.paneTransition g st inv cmd (Panes.breakPaneGrouped dispose) = step := by
          simpa [runWindowDispositionCore, checked, (show Panes.textOf (entryName cmd) = "break-pane" from breakPane), dispose] using ran
        rw [← eq]
        exact paneTransition_disposition_preserves before
          (Panes.breakPaneGrouped_preserves args.1 inv args.2 before (safeBreak breakPane) dispose contract)
      · have eq : Panes.paneTransition g st inv cmd (Panes.joinOrMoveGrouped false dispose) = step := by
          simpa [runWindowDispositionCore, checked, (show Panes.textOf (entryName cmd) = "join-pane" from joinPane), dispose] using ran
        rw [← eq]
        apply paneTransition_disposition_preserves before
        exact Panes.joinOrMoveGrouped_preserves false args.1 inv args.2 before
          ((Panes.safeGroupedKill_paneRunArgs g st inv cmd).mpr (safePaneKill (Or.inr (Or.inl joinPane))))
          dispose contract
      · have eq : Panes.paneTransition g st inv cmd (Panes.joinOrMoveGrouped true dispose) = step := by
          simpa [runWindowDispositionCore, checked, (show Panes.textOf (entryName cmd) = "move-pane" from movePane), dispose] using ran
        rw [← eq]
        apply paneTransition_disposition_preserves before
        exact Panes.joinOrMoveGrouped_preserves true args.1 inv args.2 before
          ((Panes.safeGroupedKill_paneRunArgs g st inv cmd).mpr (safePaneKill (Or.inr (Or.inr movePane))))
          dispose contract

theorem runWindowDisposition_preserves {g : Given} {st : State} {inv : Invocation}
    {cmd : Parse.Cmd} {step : Step} {deferExit floating : Bool}
    (before : Panes.GroupStateWF st) (nameOk : windowDispositionCommand (entryName cmd) = true)
    (ran : runWindowDisposition g st inv cmd deferExit floating = some step) :
    Panes.GroupStateWF step.state := by
  unfold runWindowDisposition at ran
  cases outcome : runWindowDispositionCore { g with guardGroupRenumber := true }
      st inv cmd deferExit floating with
  | none => simp [outcome] at ran
  | some candidate =>
    simp only [outcome, Option.map_some, Option.some.injEq] at ran
    split at ran
    · rw [← ran]; exact before
    · rw [← ran]; exact runWindowDispositionCore_preserves before nameOk rfl outcome

theorem windowDispositionStep_preserves {params : Params} {full : Full} {inv : Invocation}
    {cmd : Parse.Cmd} {step : Step} (before : Panes.GroupStateWF full.state)
    (ran : windowDispositionStep params full inv cmd = some step) :
    Panes.GroupStateWF step.state := by
  unfold windowDispositionStep at ran
  cases selected : windowDispositionTarget params full inv cmd with
  | none => simp [selected, bind, Option.bind] at ran
  | some floating =>
    have name : windowDispositionCommand (entryName cmd) = true := by
      cases cmdName : windowDispositionCommand (entryName cmd)
      · simp [windowDispositionTarget, cmdName] at selected
      · rfl
    simp only [selected, bind, Option.bind] at ran
    exact runWindowDisposition_preserves before name ran

theorem publishDisposition_unchecked_clientsWF {full : Full} {raw : Step} {result : Result}
    (ran : publishDisposition full raw false = .step result) :
    Clients.ClientsWF result.full.state ∧
      result.full.state.clients = raw.state.clients.map (fun c =>
        { c with lastSession := c.lastSession.filter (raw.state.sessions.map Session.id).contains }) ∧
      result.events = raw.events ++ (full.state.clients.zipIdx.filter (fun (c, _) =>
        c.session.isSome && !raw.state.clients.any (fun new =>
          sameDispositionClient c new && !Clients.pendingSessionExit new))).map (fun _ => bytes "client-closed") ∧
      result.controlOutput = full.state.clients.zipIdx.filterMap (fun (c, index) =>
        if c.control && c.session.isSome && !raw.state.clients.any (sameDispositionClient c)
        then some (index, bytes "%exit") else none) ∧
      (Clients.ClientsWF raw.state → result.full.state = raw.state) := by
  cases status : raw.status <;> simp only [publishDisposition, status, Bool.false_eq_true,
    ite_false, ite_true] at ran <;> cases ran
  all_goals
    refine ⟨Clients.finishDisposition_clientsWF raw.state, rfl, rfl, ?_, Clients.finishDisposition_eq_self⟩
    rw [List.filterMap_filter]
    apply congrArg (fun f => full.state.clients.zipIdx.filterMap f)
    funext row
    obtain ⟨c, index⟩ := row
    by_cases present : raw.state.clients.any (sameDispositionClient c) = true
    · simp [present]
    · have absent := Bool.eq_false_iff.mpr present
      have noLive : raw.state.clients.any (fun new =>
          sameDispositionClient c new && !Clients.pendingSessionExit new) = false :=
        List.any_eq_false.mpr fun new mem => by simp [List.any_eq_false.mp absent new mem]
      cases controls : c.control <;> cases attached : c.session <;> simp [absent, noLive, controls, attached]

theorem publishDisposition_without_net {full : Full} {step : Step}
    (wf : WellFormed full) (sound : Panes.GroupStateWF step.state) :
    publishDisposition full step = publishDisposition full step false ∧
      ValidFullOutcome (publishDisposition full step false) := by
  have good : @decide _ (decideDispositionPublication full.state step.state) = true :=
    @decide_eq_true _ (decideDispositionPublication full.state step.state)
      ⟨sound.1, dispositionGroups_of_invariants full.state sound.2.1 sound.2.2⟩
  have frame := Clients.finishDisposition_frame step.state (pin := none)
  refine ⟨?_, ?_⟩
  · cases status : step.status <;> simp [publishDisposition, status, good]
  · intro result ran
    cases status : step.status <;> simp only [publishDisposition, status, Bool.false_eq_true,
      ite_false, ite_true] at ran <;> cases ran
    all_goals exact ⟨⟨Clients.finishDisposition_wellFormed sound.1,
      reconcileEnvironment_matches _ _ _, wf.buffers, trivial⟩,
      Groups.dispositionFrame_groups frame sound.2.1, Groups.dispositionFrame_sync frame sound.2.2⟩

theorem windowDisposition_preserves {params : Params} {full : Full} {inv : Invocation}
    {cmd : Parse.Cmd} {raw : Step} {result : Result} {check : Bool}
    (before : FullInvariant full) (ran : windowDispositionStep params full inv cmd = some raw)
    (published : publishDisposition full raw check = .step result) :
    FullInvariant result.full ∧ Clients.ClientsWF result.full.state ∧
      (Clients.ClientsWF raw.state → result.full.state = raw.state) := by
  have structural := windowDispositionStep_preserves ⟨before.1.server, before.2.1, before.2.2⟩ ran
  obtain ⟨same, valid⟩ := publishDisposition_without_net before.1 structural
  have publishedUnchecked : publishDisposition full raw false = .step result := by
    cases check
    · exact published
    · exact same ▸ published
  have disposition := publishDisposition_unchecked_clientsWF publishedUnchecked
  exact ⟨valid result publishedUnchecked, disposition.1, disposition.2.2.2.2⟩

theorem publishDisposition_invariants {params : Params} {full : Full} {inv : Invocation}
    {cmd : Parse.Cmd} {raw : Step} {result : Result} {check : Bool}
    (before : FullInvariant full) (ran : windowDispositionStep params full inv cmd = some raw)
    (published : publishDisposition full raw check = .step result) :
    Server.WellFormed result.full.state ∧ Groups.GroupsOK result.full.state ∧
      Groups.Synchronized result.full.state ∧ Clients.ClientsWF result.full.state := by
  obtain ⟨valid, clients, _⟩ := windowDisposition_preserves before ran published
  exact ⟨valid.1.server, valid.2.1, valid.2.2, clients⟩

end Tmuxspec.Server.Exec
