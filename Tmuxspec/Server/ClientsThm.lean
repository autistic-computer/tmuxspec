import Tmuxspec.Server.ClientsUnattachedThm
import Tmuxspec.Server.ClientsExamples
import Tmuxspec.Parse.LookupSpec

namespace Tmuxspec.Server.Clients

theorem run_wellFormed {g : Given} {st : State} {inv : Invocation} {cmd : Parse.Cmd}
    {step : Step} (wf : WellFormed st) (ran : run g st inv cmd = some step) :
    WellFormed step.state := by
  unfold run at ran
  cases h : runDetailed g st inv cmd with
  | none => simp [h] at ran
  | some result =>
    simp [h] at ran
    subst step
    exact result.change.wellFormed wf

theorem run_clientsWF {g : Given} {st : State} {inv : Invocation} {cmd : Parse.Cmd}
    {step : Step} (wf : WellFormed st) (clients : ClientsWF st) (ran : run g st inv cmd = some step) :
    ClientsWF step.state := by
  unfold run at ran
  cases h : runDetailed g st inv cmd with
  | none => simp [h] at ran
  | some result =>
    simp [h] at ran
    subst step
    exact result.change.clientsWF wf clients

open Parse (bytes)
open Sessions (flag has positionals entryName)
open Find (FindState)

theorem touchKeyClient_activity (st : State) (i : Nat) (table : Option Bytes) :
    (touchKeyClient st i table).state.clock = st.clock + 1 ∧
    (touchKeyClient st i table).state.clients = st.clients.modify i (fun c =>
      { c with activity := st.clock + 1, keyTable := table.getD c.keyTable }) := by
  exact ⟨rfl, rfl⟩

theorem run_new_session_attach_dispatch {g : Given} {st : State} {inv : Invocation}
    {cmd : Parse.Cmd} (entry : entryName cmd = bytes "new-session") :
    run g st inv cmd = some ((if (callingClient st inv).any (fun c => !c.control && clientHas c "read-only")
      then fail st (bytes "client is read-only")
      else (Sessions.newSessionAttachTarget g st inv cmd).elim (outside st "new-session creation")
        (attachExisting g st inv cmd)).step inv) := by
  unfold run runDetailed
  rw [entry]
  have handled : handles (bytes "new-session") = true := by decide +kernel
  have decoded : (String.fromUTF8? (ByteArray.mk (bytes "new-session").toArray)).getD "" =
    "new-session" := by decide +kernel
  have notStart : (bytes "new-session" != bytes "start-server") = true := by decide +kernel
  have notReadOnly : readOnlyCommand (bytes "new-session") = false := by decide +kernel
  cases (callingClient st inv).any (fun c => !c.control && clientHas c "read-only") <;>
    simp [handled, decoded, notStart, notReadOnly]

theorem setSession_state (g : Given) (st : State) (i id : Nat) (attach : Bool)
    {s : Session} (session : sessionById st id = some s) :
    (setSession g st i id attach).state =
      recount { st with clients := (st.clients.modify i
        (fun c => { transferred c s.id attach with keyTable := defaultKeyTable g st s })) } := by
  unfold setSession
  split <;> simp_all [modifyClient, putClients]

theorem setSession_clients (g : Given) (st : State) (i id : Nat) (attach : Bool)
    {s : Session} (session : sessionById st id = some s) :
    (setSession g st i id attach).state.clients =
      st.clients.modify i (fun c => { transferred c s.id attach with keyTable := defaultKeyTable g st s }) := by
  rw [setSession_state g st i id attach session]
  rfl

theorem modify_switch_back (cs : List Client) (i a b : Nat) (k₁ k₂ : Bytes)
    (current : (cs[i]?).any (·.session == some a) = true) :
    (((cs.modify i (fun c => { transferred c b false with keyTable := k₁ })).modify i
      (fun c => { transferred c a false with keyTable := k₂ })).map countedSession) =
      cs.map countedSession := by
  induction cs generalizing i with
  | nil => simp at current
  | cons c cs ih =>
    cases i with
    | zero =>
      have session : c.session = some a := by simpa using current
      simp [transferred, session, countedSession]
    | succ i =>
      simp only [List.getElem?_cons_succ] at current
      simpa only [List.modify_succ_cons, List.map_cons] using congrArg (countedSession c :: ·) (ih i current)

theorem attachedCount_eq_of_sessions {xs ys : List Client}
    (same : xs.map countedSession = ys.map countedSession) (id : Nat) :
    attachedCount xs id = attachedCount ys id := by
  have counts : (xs.map countedSession).countP (· == some id) =
      (ys.map countedSession).countP (· == some id) := congrArg (List.countP (· == some id)) same
  simpa [attachedCount, List.countP_map, Function.comp_def] using counts

theorem advance_at (order : List Nat) (unique : order.Nodup) (i : Nat) (h : i < order.length) :
    advance order order[i] = order[(i + 1) % order.length]? := by
  have find : order.idxOf? order[i] = some i := by
    apply List.idxOf?_eq_some_iff.mpr
    refine ⟨h, rfl, ?_⟩
    intro j hj same
    exact (Nat.ne_of_lt hj) (unique.eq_of_getElem_eq (Nat.lt_trans hj h) h same)
  simp [advance, find]

theorem sortBy_perm (before : α → α → Bool) (rows : List α) : (sortBy before rows).Perm rows := by
  induction rows with
  | nil => exact .refl _
  | cons x xs ih =>
    exact (insertOrdered_perm (fun a b => before a b = true) x (sortBy before xs)).trans (.cons x ih)

theorem ordered_perm (sort : SortOrder) (reversed : Bool) (cmp : α → α → Ordering)
    (rows : List α) : (ordered sort reversed cmp rows).Perm rows := by
  cases sort <;> simp only [ordered]
  all_goals first
    | exact .refl _
    | exact sortBy_perm _ _
    | cases reversed <;> simp

theorem queueClient_of_client {g : Given} {st : State} {inv : Invocation} {i : Nat} {c : Client}
    (call : inv.client = some i) (atClient : st.clients[i]? = some c) :
    queueClient g st inv = inv := by
  simp [queueClient, callingClient, call, atClient]

theorem lookup_self {g : Given} {st : State} {inv : Invocation} {i a : Nat} {c : Client}
    (call : inv.client = some i) (atClient : st.clients[i]? = some c)
    (attached : c.session = some a) : lookupClient g st inv none = .ok (i, c) := by
  simp [lookupClient, currentClient, Find.findClient, Find.Resolution.currentClient,
    Find.Resolution.clientAt, toFind, call, atClient, findClient, attached]

theorem run_switch_dispatch (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (entry : entryName cmd = bytes "switch-client") :
    run g st inv cmd = some ((switch g st (queueClient g st inv) cmd).step inv) := by
  unfold run runDetailed
  rw [entry]
  have handled : handles (bytes "switch-client") = true := by decide +kernel
  have readable : readOnlyCommand (bytes "switch-client") = true := by decide +kernel
  have decoded : (String.fromUTF8? (ByteArray.mk (bytes "switch-client").toArray)).getD "" = "switch-client" := by decide +kernel
  simp only [handled, readable, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, decoded]
  rfl

theorem run_attach_dispatch (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (entry : entryName cmd = bytes "attach-session") :
    run g st inv cmd = some ((attach g st inv cmd).step inv) := by
  unfold run runDetailed
  rw [entry]
  have handled : handles (bytes "attach-session") = true := by decide +kernel
  have readable : readOnlyCommand (bytes "attach-session") = true := by decide +kernel
  have decoded : (String.fromUTF8? (ByteArray.mk (bytes "attach-session").toArray)).getD "" = "attach-session" := by decide +kernel
  simp only [handled, readable, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, decoded]
  rfl

theorem run_detach_dispatch (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (entry : entryName cmd = bytes "detach-client") :
    run g st inv cmd = some ((detach g st (queueClient g st inv) cmd).step inv) := by
  unfold run runDetailed
  rw [entry]
  have handled : handles (bytes "detach-client") = true := by decide +kernel
  have readable : readOnlyCommand (bytes "detach-client") = true := by decide +kernel
  have decoded : (String.fromUTF8? (ByteArray.mk (bytes "detach-client").toArray)).getD "" = "detach-client" := by decide +kernel
  simp only [handled, readable, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, decoded]
  rfl

theorem applyResizePlan_frame (st : State) (plan : ResizePlan) (g : Option Given := none) :
    (applyResizePlan st plan g).1.state.clients = st.clients ∧
    (applyResizePlan st plan g).1.state.sessions = st.sessions := by
  induction plan generalizing st with
  | nil => exact ⟨rfl, rfl⟩
  | cons request rest ih =>
    obtain ⟨id, size⟩ := request
    unfold applyResizePlan
    split
    · exact ih st
    · rename_i w found
      have h := ih (resizeOne st w (List.mem_of_find?_eq_some found) size g).state
      exact ⟨h.1, h.2⟩

theorem resizeAll_frame {g : Given} {st : State} {ids : List Nat}
    {edit : Change st} {ev : List String} (result : resizeAll g st ids = .ok (edit, ev)) :
    edit.state.clients = st.clients ∧ edit.state.sessions = st.sessions := by
  cases planned : planResize g st ids with
  | error reason =>
    rw [resizeAll, planned] at result
    cases result
  | ok plan =>
    rw [resizeAll, planned] at result
    have same : applyResizePlan st plan (some g) = (edit, ev) := Except.ok.inj result
    have sameEdit : (applyResizePlan st plan (some g)).1 = edit := congrArg Prod.fst same
    exact sameEdit ▸ applyResizePlan_frame st plan (some g)

def Settlement (g : Given) (st : State) : Prop :=
  autoDestroy g st = false ∧ ∃ result, resizeAll g st (st.windows.map Window.id) = .ok result

theorem settlement_plan {g : Given} {st : State} :
    Settlement g st ↔ autoDestroy g st = false ∧
      ∃ plan, planResize g st (st.windows.map Window.id) = .ok plan := by
  cases planned : planResize g st (st.windows.map Window.id) <;>
    simp [Settlement, resizeAll, planned, Except.map]

private theorem resizeSettled_frame {g : Given} {st : State} (edit : Change st) (ev : List Bytes)
    (out : List (Nat × Bytes)) (current : Option FindState)
    (done : (resizeSettled g edit ev out current).status = .ok) :
    (resizeSettled g edit ev out current).change.state.clients = edit.state.clients ∧
    (resizeSettled g edit ev out current).change.state.sessions = edit.state.sessions ∧
    (resizeSettled g edit ev out current).output = out ∧
    (resizeSettled g edit ev out current).lines = [] := by
  cases defer : g.deferWindowSizes with
  | true => simp [resizeSettled, defer]
  | false =>
    cases h : planResize g edit.state (edit.state.windows.map Window.id) with
    | error reason => simp [resizeSettled, defer, h, outside, failed, Sessions.outside] at done
    | ok plan =>
      have frame := applyResizePlan_frame edit.state
        (plan.filter fun (id, _) => manualSize g edit.state id) (some g)
      exact ⟨by simpa [resizeSettled, defer, h, Change.next] using frame.1,
        by simpa [resizeSettled, defer, h, Change.next] using frame.2,
        by simp [resizeSettled, defer, h], by simp [resizeSettled, defer, h]⟩

private theorem settle_frame_without_destruction {g : Given} {st : State}
    (edit : Change st) (ev : List Bytes) (out : List (Nat × Bytes)) (current : Option FindState)
    (off : autoDestroy g edit.state = false)
    (done : (settle g edit ev out current).status = .ok) :
    (settle g edit ev out current).change.state.clients = edit.state.clients ∧
    (settle g edit ev out current).change.state.sessions = edit.state.sessions := by
  simp only [settle, off, Bool.false_eq_true, ↓reduceIte] at done ⊢
  have frame := resizeSettled_frame edit ev out current done
  exact ⟨frame.1, frame.2.1⟩

private theorem sweepUnattached_off {g : Given} {st : State} (off : autoDestroy g st = false)
    (rows : List (Nat × Client)) (ids : List Nat) :
    sweepUnattached g st rows ids = .ok (unchanged st, [], [], []) := by
  induction ids with
  | nil => rfl
  | cons id rest ih =>
    cases found : sessionById st id with
    | none => simpa only [sweepUnattached, found] using ih
    | some session =>
      have ineligible : destroysUnattached g st session = false :=
        Bool.eq_false_iff.mpr (List.any_eq_false.mp off session (Sessions.session_lookup found).1)
      simpa [sweepUnattached, found, ineligible, Bind.bind, Except.bind, Pure.pure, Except.pure] using ih

private theorem settle_sweep {g : Given} {st : State} (edit : Change st)
    (ev : List Bytes) (out : List (Nat × Bytes)) (current : Option FindState)
    (done : (settle g edit ev out current).status = .ok) :
    ∃ removed notices exits visits,
      sweepUnattached g edit.state (indexedSurvivors st edit.state) (edit.state.sessions.map Session.id) =
        .ok (removed, notices, exits, visits) ∧ walkSkips visits = false ∧
      settle g edit ev out current =
        { resizeSettled g (edit.next removed) (ev ++ notices) (out ++ exits) current with removals := visits } := by
  cases enabled : autoDestroy g edit.state with
  | true =>
    obtain ⟨removed, notices, exits, visits, ran⟩ := sweepUnattached_succeeds g edit.state
      (indexedSurvivors st edit.state) (edit.state.sessions.map Session.id)
    cases skip : walkSkips visits with
    | true => simp [settle, enabled, ran, skip, outside, failed, Sessions.outside] at done
    | false => exact ⟨removed, notices, exits, visits, ran, skip, by simp [settle, enabled, ran, skip]⟩
  | false =>
    refine ⟨unchanged edit.state, [], [], [], sweepUnattached_off enabled _ _, rfl, ?_⟩
    have same : edit.next (unchanged edit.state) = edit := by cases edit <;> rfl
    simp only [settle, enabled, Bool.false_eq_true, ↓reduceIte, same, List.append_nil]
    cases defer : g.deferWindowSizes <;>
      cases planned : planResize g edit.state (edit.state.windows.map Window.id) <;>
      simp [resizeSettled, defer, planned, outside, failed, Sessions.outside]

private theorem unattachedVisits_empty_iff (g : Given) (st : State) (ids : List Nat) :
    (unattachedTurns g ids st).filterMap (unattachedTurnVisit g) = [] ↔
      ∀ id ∈ ids, unattachedCandidate g st id = none := by
  induction ids generalizing st with
  | nil => simp [unattachedTurns]
  | cons id rest ih =>
    cases candidate : unattachedCandidate g st id with
    | none => simp [unattachedTurns, unattachedTurnVisit, candidate, ih]
    | some s =>
      have head : unattachedTurnVisit g (st, id) = some (st, s) := by
        simp [unattachedTurnVisit, candidate]
      constructor
      · intro empty
        simp [unattachedTurns, head] at empty
      · intro all
        have allHead := all id List.mem_cons_self
        simp [candidate] at allHead

theorem settle_shrinks_registry {g : Given} {st : State} (edit : Change st)
    (ev : List Bytes) (out : List (Nat × Bytes)) (current : Option FindState)
    (wf : WellFormed edit.state) (done : (settle g edit ev out current).status = .ok) :
    (settle g edit ev out current).change.state.sessions.length < edit.state.sessions.length ↔
      autoDestroy g edit.state = true := by
  constructor
  · intro shrinks
    cases enabled : autoDestroy g edit.state with
    | true => rfl
    | false =>
      have same := (settle_frame_without_destruction edit ev out current enabled done).2
      simp [same] at shrinks
  · intro enabled
    obtain ⟨removed, notices, exits, visits, ran, -, outcome⟩ := settle_sweep (g := g) edit ev out current done
    have aligned := indexedSurvivors_clients st edit.state
    obtain ⟨trace, order, _, ids, _⟩ := sweepUnattached_disposition aligned ran
    obtain ⟨session, member, eligible⟩ := List.any_eq_true.mp enabled
    have found : sessionById edit.state session.id = some session := by
      cases h : sessionById edit.state session.id with
      | none => exact (List.find?_eq_none.mp h session member (by simp)).elim
      | some other =>
        obtain ⟨otherMem, sameId⟩ := Sessions.session_lookup h
        rw [Sessions.registryId_inj Session.id wf.sessionIds otherMem member sameId]
    have taken : unattachedCandidate g edit.state session.id = some session :=
      Option.filter_eq_some_iff.mpr ⟨found, eligible⟩
    have nonempty : visits ≠ [] := by
      intro empty
      have skipped := (unattachedVisits_empty_iff g edit.state _).mp (trace.symm.trans empty)
      have impossible : some session = none :=
        taken.symm.trans (skipped session.id (List.mem_map_of_mem member))
      cases impossible
    obtain ⟨visit, rest, visitsEq⟩ := List.exists_cons_of_ne_nil nonempty
    have visited : visit.2.id ∈ edit.state.sessions.map Session.id := order.subset (by simp [visitsEq])
    let keep := fun id => !(visits.map (·.2.id)).contains id
    have strict : ((edit.state.sessions.map Session.id).filter keep).length <
        (edit.state.sessions.map Session.id).length :=
      List.length_filter_lt_length_iff_exists.mpr ⟨visit.2.id, visited, by simp [keep, visitsEq]⟩
    rw [outcome] at done ⊢
    have frame := resizeSettled_frame (edit.next removed) (ev ++ notices) (out ++ exits) current done
    change (resizeSettled g (edit.next removed) (ev ++ notices) (out ++ exits) current).change.state.sessions.length < _
    rw [frame.2.1]
    calc
      removed.state.sessions.length = ((edit.state.sessions.map Session.id).filter keep).length := by
        simpa only [List.length_map] using congrArg List.length ids
      _ < edit.state.sessions.length := by simpa only [List.length_map] using strict

theorem settle_frame {g : Given} {st : State} (edit : Change st) (ev : List Bytes)
    (out : List (Nat × Bytes)) (current : Option FindState)
    (wf : WellFormed edit.state) (done : (settle g edit ev out current).status = .ok) :
    ((settle g edit ev out current).change.state.clients = edit.state.clients ∧
      (settle g edit ev out current).change.state.sessions = edit.state.sessions) ↔
      autoDestroy g edit.state = false := by
  constructor
  · intro frame
    cases enabled : autoDestroy g edit.state with
    | false => rfl
    | true =>
      have shrinks := (settle_shrinks_registry edit ev out current wf done).mpr enabled
      simp [frame.2] at shrinks
  · exact fun off => settle_frame_without_destruction edit ev out current off done

theorem settle_ok_iff {g : Given} {st : State} (edit : Change st) (ev : List Bytes)
    (out : List (Nat × Bytes)) (current : Option FindState) (off : autoDestroy g edit.state = false) :
    (settle g edit ev out current).status = .ok ↔
      g.deferWindowSizes = true ∨
        ∃ plan, planResize g edit.state (edit.state.windows.map Window.id) = .ok plan := by
  cases defer : g.deferWindowSizes <;>
    cases planned : planResize g edit.state (edit.state.windows.map Window.id) <;>
    simp [settle, resizeSettled, off, defer, planned, outside, failed, Sessions.outside]

theorem settle_ok {g : Given} {st : State} (edit : Change st) (ev : List Bytes)
    (out : List (Nat × Bytes)) (current : Option FindState) (ready : Settlement g edit.state) :
    (settle g edit ev out current).status = .ok := by
  obtain ⟨off, plan⟩ := settlement_plan.mp ready
  exact (settle_ok_iff edit ev out current off).mpr (.inr plan)

theorem settle_state_eq {g : Given} {st : State} {left right : Change st}
    (same : left.state = right.state) (ev ev' : List Bytes) (out out' : List (Nat × Bytes))
    (cur cur' : Option FindState) :
    (settle g left ev out cur).change.state = (settle g right ev' out' cur').change.state := by
  have eq : left = right := by cases left; cases right; cases same; rfl
  subst right
  have resized (edit : Change st) (a b : List Bytes) (x y : List (Nat × Bytes)) :
      (resizeSettled g edit a x cur).change.state = (resizeSettled g edit b y cur').change.state := by
    unfold resizeSettled
    split
    · rfl
    · split <;> rfl
  unfold settle
  split
  · dsimp only
    split
    · rfl
    · split
      · rfl
      · exact resized _ _ _ _ _
  · exact resized _ _ _ _ _

def registryKeys (st : State) : List (Nat × Bytes × Nat) :=
  st.sessions.map fun s => (s.id, s.name, s.created)

def registryCounts (st : State) : List ((Nat × Bytes × Nat) × Nat) :=
  st.sessions.map fun s => ((s.id, s.name, s.created), s.attached)

private theorem registryCounts_of_clientsWF {st : State} (wf : ClientsWF st) :
    registryCounts st = (registryKeys st).map (fun key => (key, attachedCount st.clients key.1)) := by
  simp only [registryCounts, registryKeys, List.map_map, Function.comp_def]
  apply List.map_congr_left
  intro s member
  rw [wf.counts s member]

private theorem disposeClient_countedSession {sid : Nat} {primary fallback : Option Nat} {c : Client}
    (other : countedSession c ≠ some sid) :
    (disposeClient sid primary fallback c).bind countedSession = countedSession c := by
  by_cases uncounted : (c.countedExit || c.flags.contains (bytes "suspended")) = true
  · unfold disposeClient
    split
    · cases primary.orElse (fun _ => if clientHas c "no-detach-on-destroy" then fallback else none) <;>
        simp only [Option.map_none, Option.map_some, Option.bind_none, Option.bind_some,
          countedSession, uncounted, ↓reduceIte]
    · simp only [Option.bind_some, countedSession, uncounted, ↓reduceIte]
  · have session : countedSession c = c.session := by
      simp only [countedSession, uncounted, Bool.false_eq_true, ↓reduceIte]
    rw [session] at other
    have elsewhere : (c.session == some sid) = false := beq_eq_false_iff_ne.mpr other
    simp only [disposeClient, elsewhere, Bool.false_eq_true, ↓reduceIte, Option.bind_some,
      countedSession, uncounted]

private theorem attachedCount_dispose {sid : Nat} (primary fallback : Option Nat)
    (clients : List Client) (empty : attachedCount clients sid = 0) (id : Nat) :
    attachedCount (clients.filterMap (disposeClient sid primary fallback)) id =
      attachedCount clients id := by
  unfold attachedCount
  rw [List.countP_filterMap]
  apply List.countP_congr
  intro c member
  have other : countedSession c ≠ some sid := by
    simpa using List.countP_eq_zero.mp empty c member
  have counted := disposeClient_countedSession (primary := primary) (fallback := fallback) other
  cases ran : disposeClient sid primary fallback c with
  | none =>
    have noCount : countedSession c = none := counted.symm.trans (by simp [ran])
    simp [noCount]
  | some kept =>
    have same : countedSession kept = countedSession c := by simpa only [ran, Option.bind_some] using counted
    simp [same]

private theorem updateSession_registryCounts (g : Given) (st : State) (sid : Nat) (c : Client) :
    registryCounts (updateSession g st sid c none false true).state = registryCounts st := by
  simp only [updateSession, tick, Change.next, mapSessions, registryCounts, List.map_map,
    Function.comp_def, ↓reduceIte]
  apply List.map_congr_left
  intro s _
  split <;> rfl

private theorem killSelected_unattached_frame {g : Given} {st : State} {sid : Nat} {s : Session}
    {rows : List (Nat × Client)} {change : Change st} {ev : List Bytes} {out : List (Nat × Bytes)}
    (counts : ClientsWF st) (aligned : rows.map Prod.snd = st.clients)
    (found : sessionById st sid = some s) (empty : s.attached = 0)
    (ran : killSelected g st none [sid] rows = .ok (change, ev, out)) :
    registryCounts change.state = (registryCounts st).filter (fun row => row.1.1 != sid) ∧
      (rows.filterMap fun (i, c) => (sessionDisposer g st sid c).map (i, ·)).map Prod.snd =
        change.state.clients := by
  let dropped := killOne st sid (sessionDisposition g st sid).1 (sessionDisposition g st sid).2
  let moved := rows.filterMap fun (_, c) =>
    if c.session == some sid then (sessionDisposer g st sid c).bind
      (fun next => next.session.map (c, ·)) else none
  let touch := fun (acc : Change st) (move : Client × Nat) =>
    acc.next (updateSession g acc.state move.2 move.1 none false true)
  have foldFrame (moves : List (Client × Nat)) (acc : Change st) :
      registryCounts (moves.foldl touch acc).state = registryCounts acc.state ∧
      (moves.foldl touch acc).state.clients = acc.state.clients := by
    induction moves generalizing acc with
    | nil => exact ⟨rfl, rfl⟩
    | cons move rest ih =>
      rw [List.foldl_cons]
      obtain ⟨keys, roster⟩ := ih (touch acc move)
      exact ⟨keys.trans (updateSession_registryCounts _ _ _ _), roster⟩
  simp only [killSelected, killSelected.go, found, Bind.bind, Except.bind,
    Pure.pure, Except.pure, Except.ok.injEq] at ran
  cases ran
  have frame := foldFrame moved dropped
  change registryCounts (moved.foldl touch dropped).state = _ ∧
    _ = (moved.foldl touch dropped).state.clients
  rw [frame.1, frame.2]
  have noCount : attachedCount st.clients sid = 0 := by
    obtain ⟨member, key⟩ := Sessions.session_lookup found
    rw [← key, ← counts.counts s member, empty]
  constructor
  · simp only [dropped, killOne, prune, pruneState, keepSessions, recount, registryCounts,
      List.map_map, List.filter_map, Function.comp_def]
    apply List.map_congr_left
    intro kept member
    have count := attachedCount_dispose (survivingId st sid (sessionDisposition g st sid).1)
      (survivingId st sid (sessionDisposition g st sid).2) st.clients noCount kept.id
    rw [count, ← counts.counts kept (List.mem_filter.mp member).1]
  · change (rows.filterMap (fun (i, c) => (sessionDisposer g st sid c).map (i, ·))).map Prod.snd =
      st.clients.filterMap (sessionDisposer g st sid)
    rw [← aligned, List.map_filterMap, List.filterMap_map]
    apply congrArg (fun f => rows.filterMap f)
    funext row
    rcases row with ⟨i, c⟩
    change ((sessionDisposer g st sid c).map (i, ·)).map Prod.snd = sessionDisposer g st sid c
    cases sessionDisposer g st sid c <;> rfl

private theorem sweepUnattached_registryCounts {g : Given} {st : State} {ids : List Nat}
    {rows : List (Nat × Client)} {change : Change st} {ev : List Bytes}
    {out : List (Nat × Bytes)} {visits : List (State × Session)}
    (wf : WellFormed st) (counts : ClientsWF st) (aligned : rows.map Prod.snd = st.clients)
    (ran : sweepUnattached g st rows ids = .ok (change, ev, out, visits)) :
    registryCounts change.state =
      (registryCounts st).filter (fun row => !(visits.map (·.2.id)).contains row.1.1) := by
  induction ids generalizing st rows ev out visits with
  | nil =>
    cases ran
    exact (List.filter_eq_self.mpr (fun _ _ => rfl)).symm
  | cons sid rest ih =>
    rw [sweepUnattached] at ran
    cases found : sessionById st sid with
    | none => exact ih wf counts aligned (by simpa only [found] using ran)
    | some s =>
      cases eligible : destroysUnattached g st s with
      | false =>
        exact ih wf counts aligned
          (by simpa [found, eligible, Bind.bind, Except.bind, Pure.pure, Except.pure] using ran)
      | true =>
        have empty : s.attached = 0 := by
          by_cases zero : s.attached = 0
          · exact zero
          · simp [destroysUnattached, zero] at eligible
        cases first : killSelected g st none [sid] rows with
        | error cause => simp [found, eligible, first, Bind.bind, Except.bind] at ran
        | ok removal =>
          obtain ⟨removed, notices, exits⟩ := removal
          obtain ⟨firstFrame, roster⟩ := killSelected_unattached_frame counts aligned found empty first
          let kept := rows.filterMap fun (i, c) => (sessionDisposer g st sid c).map (i, ·)
          have keptDef : kept = rows.filterMap
              (fun (i, c) => (sessionDisposer g st sid c).map (i, ·)) := rfl
          cases later : sweepUnattached g removed.state kept rest with
          | error cause => simp [found, eligible, first, ← keptDef, later, Bind.bind, Except.bind] at ran
          | ok result =>
            obtain ⟨tail, tailEvents, tailExits, restVisits⟩ := result
            have restFrame := ih (removed.wellFormed wf) (removed.clientsWF wf counts) roster later
            simp only [found, eligible, first, ← keptDef, later, Bool.not_true,
              Bool.false_eq_true, ite_false, Bind.bind, Except.bind, Pure.pure, Except.pure,
              Except.ok.injEq] at ran
            cases ran
            change registryCounts tail.state = _
            rw [restFrame, firstFrame, List.filter_filter]
            apply List.filter_congr
            intro row _
            simp [bne, Bool.not_or, Bool.and_comm, (Sessions.session_lookup found).2]

def automaticRemovalVisits (g : Given) (st : State) : List (State × Session) :=
  (unattachedTurns g (st.sessions.map Session.id) st).filterMap (unattachedTurnVisit g)

theorem settle_disposition {g : Given} {st : State} (edit : Change st)
    (ev : List Bytes) (out : List (Nat × Bytes)) (current : Option FindState)
    (wf : WellFormed edit.state) (counts : ClientsWF edit.state)
    (done : (settle g edit ev out current).status = .ok) :
    let visits := automaticRemovalVisits g edit.state
    let replay := replayDispositionVisits g visits (indexedSurvivors st edit.state)
    let result := settle g edit ev out current
    result.removals = visits ∧
      registryCounts result.change.state =
        (registryCounts edit.state).filter (fun row => !(visits.map (·.2.id)).contains row.1.1) ∧
      result.change.state.clients = replay.1.map Prod.snd ∧
      result.output = out ++ replay.2.2 ∧ result.lines = [] := by
  obtain ⟨removed, notices, exits, visits, ran, -, outcome⟩ := settle_sweep (g := g) edit ev out current done
  have aligned := indexedSurvivors_clients st edit.state
  obtain ⟨trace, _, _, _, roster, _, output⟩ := sweepUnattached_disposition (g := g) aligned ran
  have registry := sweepUnattached_registryCounts wf counts aligned ran
  change visits = automaticRemovalVisits g edit.state at trace
  rw [outcome] at done
  have frame := resizeSettled_frame (edit.next removed) (ev ++ notices) (out ++ exits) current done
  simp only [← trace, outcome]
  exact ⟨True.intro, (congrArg (fun ss => registryCounts { removed.state with sessions := ss }) frame.2.1).trans
    registry, frame.1.trans roster.symm, by rw [frame.2.2.1, output], frame.2.2.2⟩

theorem settle_walk_skips {g : Given} {st : State} (edit : Change st)
    (ev : List Bytes) (out : List (Nat × Bytes)) (current : Option FindState)
    (on : autoDestroy g edit.state = true)
    (skips : walkSkips (automaticRemovalVisits g edit.state) = true) :
    settle g edit ev out current = outside st walkSkipFailure := by
  obtain ⟨removed, notices, exits, visits, ran⟩ := sweepUnattached_succeeds g edit.state
    (indexedSurvivors st edit.state) (edit.state.sessions.map Session.id)
  have trace := (sweepUnattached_disposition (indexedSurvivors_clients st edit.state) ran).1
  change visits = automaticRemovalVisits g edit.state at trace
  rw [← trace] at skips
  simp [settle, on, ran, skips]

theorem settle_done_walk {g : Given} {st : State} (edit : Change st)
    (ev : List Bytes) (out : List (Nat × Bytes)) (current : Option FindState)
    (done : (settle g edit ev out current).status = .ok) :
    walkSkips (automaticRemovalVisits g edit.state) = false := by
  obtain ⟨removed, notices, exits, visits, ran, walk, -⟩ := settle_sweep (g := g) edit ev out current done
  have trace := (sweepUnattached_disposition (indexedSurvivors_clients st edit.state) ran).1
  change visits = automaticRemovalVisits g edit.state at trace
  rw [← trace]
  exact walk

theorem registryKeys_eq_ids {st st' : State} (keys : registryKeys st' = registryKeys st) :
    st'.sessions.map Session.id = st.sessions.map Session.id := by
  simpa [registryKeys, List.map_map, Function.comp_def] using congrArg (List.map Prod.fst) keys

theorem find_session_id {st : State} {sid : Nat} {s : Session} (h : sessionById st sid = some s) :
    s.id = sid := by simpa [sessionById] using List.find?_some h

theorem live_session_iff (st : State) (id : Nat) :
    (sessionById st id).isSome = true ↔ id ∈ st.sessions.map Session.id := by
  simp [sessionById, List.isSome_find?, List.any_eq_true, List.mem_map]

theorem selected_frame (st : State) (sid : Nat) (target : FindState) :
    (selectDestination st sid target).1.state.clients = st.clients ∧
    registryKeys (selectDestination st sid target).1.state = registryKeys st := by
  have pane (l : Winlink) :
      (selectPane st target l).1.state.clients = st.clients ∧
      (selectPane st target l).1.state.sessions = st.sessions := by
    unfold selectPane
    split <;> try exact ⟨rfl, rfl⟩
    split <;> try exact ⟨rfl, rfl⟩
    split <;> try exact ⟨rfl, rfl⟩
    simp [Panes.selectId, Panes.success, Panes.activate, replaceWindow, freshActivePoint]
    <;> split <;> simp_all
  unfold selectDestination
  generalize (sessionById st sid).bind
    (fun s => target.link.bind fun r => linkAt s r.index) = link
  have before : (link.elim (unchanged st, []) (selectPane st target)).1.state.clients = st.clients ∧
    (link.elim (unchanged st, []) (selectPane st target)).1.state.sessions = st.sessions := by
    cases link with
    | none => exact ⟨rfl, rfl⟩
    | some l => exact pane l
  refine ⟨before.1, ?_⟩
  simp only [selectLink, Change.next, mapSessions, registryKeys, List.map_map, Function.comp_def]
  rw [← before.2]
  apply List.map_congr_left
  intro s _
  apply selectLink_proj sid target.link (fun s => (s.id, s.name, s.created))
  intros
  unfold Sessions.selectIndex
  split <;> rfl

theorem updated_frame (g : Given) (st : State) (id : Nat) (c : Client) :
    (updateSession g st id c none true true).state.clients = st.clients ∧
    registryKeys (updateSession g st id c none true true).state = registryKeys st := by
  refine ⟨rfl, ?_⟩
  simp only [updateSession, tick, Change.next, mapSessions, registryKeys, List.map_map,
    Function.comp_def, ↓reduceIte]
  apply List.map_congr_left
  intro s _
  split <;> rfl

theorem setSession_keys (g : Given) (st : State) (i id : Nat) (attach : Bool) :
    registryKeys (setSession g st i id attach).state = registryKeys st := by
  unfold setSession
  split <;> simp [unchanged, registryKeys, modifyClient, putClients, recount, List.map_map,
    Function.comp_def]

def switchSelection (st : State) (id : Nat) (target : Option FindState) : Change st :=
  target.elim (unchanged st) (fun found => (selectDestination st id found).1)

def switchUpdate (g : Given) (st : State) (i id : Nat) (c : Client)
    (target : Option FindState) : Change st :=
  let selected := switchSelection st id target
  let moved := selected.next (setSession g selected.state i id false)
  moved.next (updateSession g moved.state id c none true true)

theorem switchSelection_frame (st : State) (id : Nat) (target : Option FindState) :
    (switchSelection st id target).state.clients = st.clients ∧
    registryKeys (switchSelection st id target).state = registryKeys st := by
  cases target with
  | none => exact ⟨rfl, rfl⟩
  | some target => exact selected_frame st id target

theorem switchUpdate_frame {g : Given} {st : State} {i id : Nat} {c : Client}
    {target : Option FindState} (live : id ∈ st.sessions.map Session.id) :
    (∃ key, (switchUpdate g st i id c target).state.clients =
      st.clients.modify i (fun old => { transferred old id false with keyTable := key })) ∧
    registryKeys (switchUpdate g st i id c target).state = registryKeys st := by
  let sel := switchSelection st id target
  have frame := switchSelection_frame st id target
  have alive : (sessionById sel.state id).isSome = true := (live_session_iff _ _).mpr
    (registryKeys_eq_ids frame.2 ▸ live)
  obtain ⟨s, found⟩ := Option.isSome_iff_exists.mp alive
  have key := find_session_id found
  have moved := setSession_clients g sel.state i id false found
  refine ⟨⟨defaultKeyTable g sel.state s, ?_⟩, ?_⟩
  · change (setSession g sel.state i id false).state.clients = _
    rw [moved, frame.1, key]
  · change registryKeys (updateSession g (setSession g sel.state i id false).state id c none true true).state = _
    rw [(updated_frame _ _ _ _).2, setSession_keys, frame.2]

structure SwitchFlags (cmd : Parse.Cmd) : Prop where
  entry : entryName cmd = bytes "switch-client"
  self : flag cmd 'c' = none
  table : flag cmd 'T' = none
  previous : has cmd 'p' = false
  reverse : has cmd 'r' = false
  environment : has cmd 'E' = false

set_option linter.unusedSimpArgs false in
theorem switch_command {g : Given} {st : State} {inv : Invocation} {cmd : Parse.Cmd}
    {i a id : Nat} {c : Client} {target : FindState} {criterion : SortOrder}
    (shape : SwitchFlags cmd) (call : inv.client = some i) (atClient : st.clients[i]? = some c)
    (attached : c.session = some a) (control : c.control = true)
    (resolved : sessionTarget g st inv cmd true = .ok target) (sorted : sortOf cmd = some criterion)
    (destination : (if has cmd 'n' then advance (sessionOrder st criterion false) a
      else if has cmd 'l' then c.lastSession.filter (fun id => (sessionById st id).isSome)
      else target.session) = some id) :
    let navigation := has cmd 'n' || has cmd 'l'
    let selection := if navigation then none else some target
    let edit := switchUpdate g st i id c selection
    ∃ ev cur, run g st inv cmd = some ((settle g edit ev [] cur).step inv) := by
  rw [run_switch_dispatch _ _ _ _ shape.entry, queueClient_of_client call atClient]
  have self := lookup_self (g := g) call atClient attached
  have caller : callingClient st inv = some c := by simp [callingClient, call, atClient]
  have nr := shape.reverse
  have np := shape.previous
  have ne := shape.environment
  unfold switch
  cases hr : has cmd 'r' <;> cases hp : has cmd 'p' <;> try simp_all only [Bool.true_eq_false]
  cases n : has cmd 'n' <;> cases l : has cmd 'l' <;>
    simp only [n, l, ↓reduceIte, Bool.false_eq_true, Bool.true_eq] at destination
  all_goals
    simp only [shape.self, self, resolved, caller, control, shape.table,
      ne, sorted, attached, n, l, destination, Option.bind_some, Option.isNone_some,
      Bool.false_eq_true, Bool.not_true, Bool.not_false, Bool.and_false, Bool.false_and,
      Bool.true_and, Bool.and_true, Bool.or_false, Bool.false_or, Bool.true_or,
      ↓reduceIte, Id.run, Pure.pure]
  all_goals
    try (change advance (sessionOrder (unchanged st).state criterion false) a = some id at destination
         rw [destination])
    first
    | exact ⟨events ["client-session-changed"], none, rfl⟩
    | let prior := (selectDestination st id target).2
      let touched := (switchUpdate g st i id c (some target)).state
      let current := if target.link.isNone then none else
        (sessionById touched id).map (Sessions.fromCurrent touched)
      exact ⟨prior ++ events ["client-session-changed"], current, rfl⟩

def resizedState (g : Given) (st : State) : State :=
  if g.deferWindowSizes then st else
  match planResize g st (st.windows.map Window.id) with
  | .error _ => st
  | .ok plan => (applyResizePlan st (plan.filter fun (id, _) => manualSize g st id) (some g)).1.state

theorem settle_state {g : Given} {st : State} (edit : Change st) (ev : List Bytes)
    (out : List (Nat × Bytes)) (current : Option FindState) (ready : Settlement g edit.state) :
    (settle g edit ev out current).change.state = resizedState g edit.state := by
  obtain ⟨off, plan, sized⟩ := settlement_plan.mp ready
  cases defer : g.deferWindowSizes <;> simp [settle, resizeSettled, resizedState, off, sized, Change.next, defer]

theorem switch_run_ready {g : Given} {st : State} {inv : Invocation} {cmd : Parse.Cmd}
    {i a id : Nat} {c : Client} {target : FindState} {sort : SortOrder}
    (shape : SwitchFlags cmd) (call : inv.client = some i) (atClient : st.clients[i]? = some c)
    (attached : c.session = some a) (control : c.control = true)
    (resolved : sessionTarget g st inv cmd true = .ok target) (sorted : sortOf cmd = some sort)
    (destination : (if has cmd 'n' then advance (sessionOrder st sort false) a
      else if has cmd 'l' then c.lastSession.filter (fun id => (sessionById st id).isSome)
      else target.session) = some id)
    (ready : Settlement g (switchUpdate g st i id c
      (if has cmd 'n' || has cmd 'l' then none else some target)).state) :
    ∃ step, run g st inv cmd = some step ∧ step.status = .ok ∧ step.state =
      resizedState g (switchUpdate g st i id c
        (if has cmd 'n' || has cmd 'l' then none else some target)).state := by
  obtain ⟨ev, cur, ran⟩ := switch_command shape call atClient attached control resolved sorted destination
  exact ⟨_, ran, settle_ok _ _ _ _ ready, settle_state _ _ _ _ ready⟩

private theorem switch_run_effect_without_destruction {g : Given} {st : State} {inv : Invocation} {cmd : Parse.Cmd}
    {i a id : Nat} {c : Client} {target : FindState} {sort : SortOrder} {step : Step}
    (shape : SwitchFlags cmd) (call : inv.client = some i) (atClient : st.clients[i]? = some c)
    (attached : c.session = some a) (control : c.control = true)
    (resolved : sessionTarget g st inv cmd true = .ok target) (sorted : sortOf cmd = some sort)
    (destination : (if has cmd 'n' then advance (sessionOrder st sort false) a
      else if has cmd 'l' then c.lastSession.filter (fun id => (sessionById st id).isSome)
      else target.session) = some id)
    (live : id ∈ st.sessions.map Session.id)
    (off : autoDestroy g (switchUpdate g st i id c
      (if has cmd 'n' || has cmd 'l' then none else some target)).state = false)
    (ran : run g st inv cmd = some step)
    (done : step.status = .ok) :
    (∃ key, step.state.clients =
      st.clients.modify i (fun old => { transferred old id false with keyTable := key })) ∧
    registryKeys step.state = registryKeys st := by
  obtain ⟨ev, cur, eq⟩ := switch_command shape call atClient attached control resolved sorted destination
  rw [eq] at ran
  have h := Option.some.inj ran
  subst step
  have frame := settle_frame_without_destruction _ ev [] cur off done
  rw [Result.step, frame.1]
  refine ⟨(switchUpdate_frame live).1, ?_⟩
  exact (congrArg (List.map fun s : Session => (s.id, s.name, s.created)) frame.2).trans
    (switchUpdate_frame live).2

theorem switch_run_effect {g : Given} {st : State} {inv : Invocation} {cmd : Parse.Cmd}
    {i a id : Nat} {c : Client} {target : FindState} {sort : SortOrder} {step : Step}
    (wf : WellFormed st) (counts : ClientsWF st) (shape : SwitchFlags cmd)
    (call : inv.client = some i) (atClient : st.clients[i]? = some c)
    (attached : c.session = some a) (control : c.control = true)
    (resolved : sessionTarget g st inv cmd true = .ok target) (sorted : sortOf cmd = some sort)
    (destination : (if has cmd 'n' then advance (sessionOrder st sort false) a
      else if has cmd 'l' then c.lastSession.filter (fun id => (sessionById st id).isSome)
      else target.session) = some id)
    (live : id ∈ st.sessions.map Session.id)
    (ran : run g st inv cmd = some step) (done : step.status = .ok) :
    let edit := switchUpdate g st i id c (if has cmd 'n' || has cmd 'l' then none else some target)
    let visits := automaticRemovalVisits g edit.state
    let replay := replayDispositionVisits g visits (indexedSurvivors st edit.state)
    ∃ key, let moved := st.clients.modify i (fun old => { transferred old id false with keyTable := key })
      edit.state.clients = moved ∧
        registryCounts step.state =
          ((registryKeys st).map (fun row => (row, attachedCount moved row.1))).filter
            (fun row => !(visits.map (·.2.id)).contains row.1.1) ∧
        step.state.clients = replay.1.map Prod.snd := by
  obtain ⟨ev, cur, eq⟩ := switch_command shape call atClient attached control resolved sorted destination
  rw [eq] at ran
  have same := Option.some.inj ran
  subst step
  let edit := switchUpdate g st i id c (if has cmd 'n' || has cmd 'l' then none else some target)
  have editedCounts := edit.clientsWF wf counts
  obtain ⟨⟨key, moved⟩, keys⟩ := switchUpdate_frame (g := g) (i := i) (c := c)
    (target := if has cmd 'n' || has cmd 'l' then none else some target) live
  obtain ⟨_, registry, roster, _⟩ :=
    settle_disposition edit ev [] cur (edit.wellFormed wf) editedCounts done
  refine ⟨key, moved, ?_, roster⟩
  change registryCounts (settle g edit ev [] cur).change.state = _
  rw [registry, registryCounts_of_clientsWF editedCounts, keys, moved]

theorem switch_then_last {g : Given} {st : State} {inv returnInv : Invocation} {to last : Parse.Cmd}
    {i a b : Nat} {c : Client} {target : FindState}
    (wf : WellFormed st) (counts : ClientsWF st)
    (toShape : SwitchFlags to) (lastShape : SwitchFlags last)
    (toFlags : has to 'n' = false ∧ has to 'l' = false ∧ sortOf to = some .natural)
    (lastFlags : has last 'n' = false ∧ has last 'l' = true ∧ sortOf last = some .natural)
    (call : inv.client = some i) (returnCall : returnInv.client = some i)
    (atClient : st.clients[i]? = some c)
    (attached : c.session = some a) (control : c.control = true) (different : a ≠ b)
    (liveA : a ∈ st.sessions.map Session.id) (liveB : b ∈ st.sessions.map Session.id)
    (resolved : sessionTarget g st inv to true = .ok target) (targetId : target.session = some b)
    (toReady : Settlement g (switchUpdate g st i b c (some target)).state)
    (lastTarget : let mid := resizedState g (switchUpdate g st i b c (some target)).state
      ∃ found, sessionTarget g mid returnInv last true = .ok found)
    (lastReady : let mid := resizedState g (switchUpdate g st i b c (some target)).state
      Settlement g (switchUpdate g mid i a (mid.clients[i]?.getD c) none).state) :
    ∃ first back, run g st inv to = some first ∧ first.status = .ok ∧
      run g first.state returnInv last = some back ∧ back.status = .ok ∧
      (back.state.clients[i]?).bind Client.session = some a ∧
      (back.state.clients[i]?).bind Client.lastSession = some b ∧
      ∀ sid ∈ [a, b], (sessionById back.state sid).map Session.attached =
        (sessionById st sid).map Session.attached := by
  obtain ⟨tn, tl, ts⟩ := toFlags
  obtain ⟨ln, ll, ls⟩ := lastFlags
  have choose : (if has to 'n' then advance (sessionOrder st .natural false) a
    else if has to 'l' then c.lastSession.filter (fun id => (sessionById st id).isSome)
    else target.session) = some b := by simp [tn, tl, targetId]
  obtain ⟨first, ranFirst, okFirst, firstState⟩ :=
    switch_run_ready toShape call atClient attached control resolved ts choose (by simpa [tn, tl] using toReady)
  obtain ⟨⟨key, firstClients⟩, firstKeys⟩ :=
    switch_run_effect_without_destruction toShape call atClient attached control resolved ts choose liveB
      (by simpa [tn, tl] using toReady.1) ranFirst okFirst
  let c₁ : Client := { transferred c b false with keyTable := key }
  have firstHit : first.state.clients[i]? = some c₁ := by simp [firstClients, atClient, c₁]
  have firstAttached : c₁.session = some b := rfl
  have firstControl : c₁.control = true := control
  have firstLast : c₁.lastSession = some a := by simp [c₁, transferred, attached, different]
  have liveA' : a ∈ first.state.sessions.map Session.id := registryKeys_eq_ids firstKeys ▸ liveA
  have canReturn : (sessionById first.state a).isSome = true := (live_session_iff _ _).mpr liveA'
  have chooseLast : (if has last 'n' then advance (sessionOrder first.state .natural false) b
    else if has last 'l' then c₁.lastSession.filter (fun id => (sessionById first.state id).isSome)
    else ({} : FindState).session) = some a := by simp [ln, ll, firstLast, canReturn]
  simp only [tn, tl, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at firstState
  obtain ⟨found, lastResolved⟩ := lastTarget
  rw [← firstState] at lastResolved
  have lastReady' : Settlement g (switchUpdate g first.state i a c₁ none).state := by
    change Settlement g (switchUpdate g _ i a
      ((resizedState g (switchUpdate g st i b c (some target)).state).clients[i]?.getD c) none).state at lastReady
    rw [← firstState] at lastReady
    simpa only [firstHit, Option.getD_some] using lastReady
  have chooseReturn : (if has last 'n' then advance (sessionOrder first.state .natural false) b
    else if has last 'l' then c₁.lastSession.filter (fun id => (sessionById first.state id).isSome)
    else found.session) = some a := by simpa [ln, ll] using chooseLast
  obtain ⟨back, ranBack, okBack, _⟩ :=
    switch_run_ready lastShape returnCall firstHit firstAttached firstControl lastResolved ls chooseReturn
      (by simpa [ln, ll] using lastReady')
  obtain ⟨⟨backKey, backClients⟩, backKeys⟩ :=
    switch_run_effect_without_destruction lastShape returnCall firstHit firstAttached firstControl lastResolved ls
      chooseReturn liveA' (by simpa [ln, ll] using lastReady'.1) ranBack okBack
  have both : back.state.clients.map countedSession = st.clients.map countedSession := by
    rw [backClients, firstClients]
    exact modify_switch_back st.clients i a b key backKey (by simp [atClient, attached])
  have wf₁ := run_wellFormed wf ranFirst
  have afterCounts := run_clientsWF wf₁ (run_clientsWF wf counts ranFirst) ranBack
  refine ⟨first, back, ranFirst, okFirst, ranBack, okBack, ?_, ?_, ?_⟩
  · simp [backClients, firstHit, transferred]
  · simp [backClients, firstHit, transferred, firstAttached, Ne.symm different]
  · intro id member
    have live : id ∈ st.sessions.map Session.id := by
      rcases (show id = a ∨ id = b by simpa using member) with rfl | rfl
      · exact liveA
      · exact liveB
    have liveBack : id ∈ back.state.sessions.map Session.id :=
      registryKeys_eq_ids backKeys ▸ (registryKeys_eq_ids firstKeys ▸ live)
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp ((live_session_iff _ _).mpr live)
    obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp ((live_session_iff _ _).mpr liveBack)
    have h₁ := counts.counts s (List.mem_of_find?_eq_some hs)
    have h₂ := afterCounts.counts t (List.mem_of_find?_eq_some ht)
    simp [ht, hs, h₁, h₂, find_session_id ht, find_session_id hs, attachedCount_eq_of_sessions both]


theorem target_resolution_error {g : Given} {st : State} {inv : Invocation}
    {raw : Option Bytes} {kind : Find.FindType} {flags : Find.Flags} {step : Step}
    (err : Sessions.resolve g st inv raw kind flags = .error step) : step.status ≠ .ok := by
  unfold Sessions.resolve at err
  split at err
  · contradiction
  · split at err
    · contradiction
    · cases err
      simp [Sessions.failure]
  · cases err
    simp [Sessions.outside]

theorem switch_resolved_of_ok {g : Given} {st : State} {inv : Invocation} {cmd : Parse.Cmd}
    {i a : Nat} {c : Client} {step : Step}
    (shape : SwitchFlags cmd) (call : inv.client = some i) (atClient : st.clients[i]? = some c)
    (attached : c.session = some a) (ran : run g st inv cmd = some step) (done : step.status = .ok) :
    ∃ target, sessionTarget g st inv cmd true = .ok target := by
  cases h : sessionTarget g st inv cmd true with
  | ok target => exact ⟨target, rfl⟩
  | error failure =>
    have bad : failure.status ≠ .ok := target_resolution_error h
    rw [run_switch_dispatch _ _ _ _ shape.entry, queueClient_of_client call atClient] at ran
    have self := lookup_self (g := g) call atClient attached
    simp [switch, shape.self, self, h, failedResolution, Sessions.finish, failed, Result.step, Id.run] at ran
    subst step
    exact False.elim (bad done)

theorem sessionOrder_c_order (st : State) (sort : SortOrder) :
    sessionOrder st sort false =
      match sort with
      | .natural | .order => st.sessions.map Session.id
      | _ =>
        (sortBy (fun a b : Session =>
          let primary := match sort with
            | .index => compare a.id b.id
            | .creation => compare a.created b.created
            | .activity => compare b.activity a.activity
            | _ => .eq
          primary.then (compare a.name b.name) != .gt) st.sessions).map Session.id := by
  cases sort <;> rfl

theorem ordered_ids (st : State) (sort : SortOrder) :
    (sessionOrder st sort false).Perm (st.sessions.map Session.id) :=
  (ordered_perm sort false (compareSession sort) st.sessions).map Session.id

def nextSwitchWithoutDestruction (g : Given) (st : State) (i : Nat) (sort : SortOrder) : Prop :=
  ∀ c id, st.clients[i]? = some c →
    c.session.bind (advance (sessionOrder st sort false) ·) = some id →
    autoDestroy g (switchUpdate g st i id c none).state = false

private theorem switch_next_choice {st : State} {sort : SortOrder} {slots : List Nat}
    {index : Nat} (wf : WellFormed st) (orderEq : sessionOrder st sort false = slots)
    (h : index < slots.length) :
    ∃ dest, slots[(index + 1) % slots.length]? = some dest ∧
      advance (sessionOrder st sort false) slots[index] = some dest ∧
      dest ∈ st.sessions.map Session.id := by
  have order := orderEq ▸ ordered_ids st sort
  have unique := order.symm.nodup wf.sessionIds
  let idx := (index + 1) % slots.length
  have bounded : idx < slots.length := Nat.mod_lt _ (by omega)
  exact ⟨slots[idx], List.getElem?_eq_getElem bounded,
    by rw [orderEq, advance_at slots unique index h, List.getElem?_eq_getElem bounded],
    order.mem_iff.mp (List.getElem_mem bounded)⟩

private theorem switch_next_once_without_destruction {g : Given} {st : State} {inv : Invocation} {cmd : Parse.Cmd}
    {i index : Nat} {c : Client} {sort : SortOrder} {step : Step} {slots : List Nat}
    (wf : WellFormed st) (shape : SwitchFlags cmd)
    (next : has cmd 'n' = true) (sorted : sortOf cmd = some sort)
    (orderEq : sessionOrder st sort false = slots) (h : index < slots.length)
    (call : inv.client = some i) (atClient : st.clients[i]? = some c)
    (attached : c.session = some slots[index]) (control : c.control = true)
    (off : nextSwitchWithoutDestruction g st i sort)
    (ran : run g st inv cmd = some step) (done : step.status = .ok) :
    registryKeys step.state = registryKeys st ∧
    ∃ moved, step.state.clients[i]? = some moved ∧ moved.control = true ∧
      moved.session = slots[(index + 1) % slots.length]? := by
  obtain ⟨dest, slot, advanceEq, alive⟩ := switch_next_choice wf orderEq h
  obtain ⟨target, resolved⟩ := switch_resolved_of_ok shape call atClient attached ran done
  have select : (if has cmd 'n' then advance (sessionOrder st sort false) slots[index]
    else if has cmd 'l' then c.lastSession.filter (fun id => (sessionById st id).isSome)
    else target.session) = some dest := by simp [next, advanceEq]
  have noDestroy := off c dest atClient (by simp [attached, advanceEq])
  obtain ⟨⟨key, clients⟩, keys⟩ :=
    switch_run_effect_without_destruction shape call atClient attached control resolved sorted select alive
      (by simpa [next] using noDestroy) ran done
  refine ⟨keys, { transferred c dest false with keyTable := key }, ?_, control, ?_⟩
  · simp [clients, atClient]
  · exact slot.symm

theorem switch_next_once {g : Given} {st : State} {inv : Invocation} {cmd : Parse.Cmd}
    {i index : Nat} {c : Client} {sort : SortOrder} {step : Step} {slots : List Nat}
    (wf : WellFormed st) (counts : ClientsWF st) (shape : SwitchFlags cmd)
    (next : has cmd 'n' = true) (sorted : sortOf cmd = some sort)
    (orderEq : sessionOrder st sort false = slots) (h : index < slots.length)
    (call : inv.client = some i) (atClient : st.clients[i]? = some c)
    (attached : c.session = some slots[index]) (control : c.control = true)
    (ran : run g st inv cmd = some step) (done : step.status = .ok) :
    ∃ dest, slots[(index + 1) % slots.length]? = some dest ∧
      let edit := switchUpdate g st i dest c none
      let visits := automaticRemovalVisits g edit.state
      let replay := replayDispositionVisits g visits (indexedSurvivors st edit.state)
      (edit.state.clients[i]?).bind Client.session = some dest ∧
      registryCounts step.state =
        ((registryKeys st).map (fun row => (row, attachedCount edit.state.clients row.1))).filter
          (fun row => !(visits.map (·.2.id)).contains row.1.1) ∧
      step.state.clients = replay.1.map Prod.snd := by
  obtain ⟨dest, slot, advanceEq, alive⟩ := switch_next_choice wf orderEq h
  obtain ⟨target, resolved⟩ := switch_resolved_of_ok shape call atClient attached ran done
  have select : (if has cmd 'n' then advance (sessionOrder st sort false) slots[index]
    else if has cmd 'l' then c.lastSession.filter (fun id => (sessionById st id).isSome)
    else target.session) = some dest := by simp [next, advanceEq]
  have effect := switch_run_effect wf counts shape call atClient attached control resolved sorted select alive ran done
  simp only [next, Bool.true_or, ↓reduceIte] at effect
  obtain ⟨key, moved, registry, roster⟩ := effect
  refine ⟨dest, slot, ?_, ?_, roster⟩
  · change ((switchUpdate g st i dest c none).state.clients[i]?).bind Client.session = some dest
    rw [moved]
    simp [atClient, transferred]
  · simpa only [moved] using registry

theorem insertOrdered_map_keys (f : α → β) (before : β → β → Bool) (x : α) (xs : List α) :
    (insertOrdered (fun a b => before (f a) (f b) = true) x xs).map f =
      insertOrdered (fun a b => before a b = true) (f x) (xs.map f) := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    by_cases put : before (f x) (f a) = true <;> simp [insertOrdered, put, ih]

theorem sortBy_map_keys (f : α → β) (before : β → β → Bool) (xs : List α) :
    (sortBy (fun a b => before (f a) (f b)) xs).map f = sortBy before (xs.map f) := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    simp only [sortBy, List.foldr_cons, List.map_cons] at ih ⊢
    rw [insertOrdered_map_keys, ih]

def sessionKey (s : Session) : Nat × Bytes × Nat := (s.id, s.name, s.created)

def compareSessionKey (sort : SortOrder) (a b : Nat × Bytes × Nat) : Ordering :=
  (match sort with
    | .creation => compare a.2.2 b.2.2
    | .index => compare a.1 b.1
    | _ => .eq).then (compare a.2.1 b.2.1)

theorem fixed_session_order {st st' : State} {sort : SortOrder} (stable : sort ≠ .activity)
    (keys : registryKeys st' = registryKeys st) :
    sessionOrder st' sort false = sessionOrder st sort false := by
  have cmp (a b : Session) : compareSession sort a b =
      compareSessionKey sort (sessionKey a) (sessionKey b) := by
    cases sort <;> simp_all [compareSession, compareSessionKey, sessionKey]
  have order (x : State) :
      (ordered sort false (compareSession sort) x.sessions).map sessionKey =
        ordered sort false (compareSessionKey sort) (registryKeys x) := by
    cases sort <;> simp_all [ordered, registryKeys, ← show sessionKey = (fun s => (s.id, s.name, s.created)) from rfl]
    all_goals exact sortBy_map_keys sessionKey (fun a b => compareSessionKey _ a b != .gt) _
  have eq := (order st').trans (keys ▸ (order st).symm)
  simpa [sessionOrder, sessionKey, List.map_map, Function.comp_def] using congrArg (List.map Prod.fst) eq

def runRounds (g : Given) (inv : Invocation) (cmd : Parse.Cmd) : Nat → State → Option State
  | 0, st => some st
  | n + 1, st => do
    let step ← run g st inv cmd
    if step.status == .ok then runRounds g inv cmd n step.state else none

def nextRoundsWithoutDestruction (g : Given) (inv : Invocation) (cmd : Parse.Cmd)
    (i : Nat) (sort : SortOrder) : Nat → State → Prop
  | 0, _ => True
  | n + 1, st => nextSwitchWithoutDestruction g st i sort ∧
    ∀ step, run g st inv cmd = some step → step.status = .ok →
      nextRoundsWithoutDestruction g inv cmd i sort n step.state

theorem switch_next_iterates {g : Given} {inv : Invocation} {cmd : Parse.Cmd} {sort : SortOrder}
    (shape : SwitchFlags cmd) (next : has cmd 'n' = true) (sorted : sortOf cmd = some sort)
    (stable : sort ≠ .activity) {i : Nat} (call : inv.client = some i) {slots : List Nat}
    (n : Nat) {st after : State} (wf : WellFormed st) (orderEq : sessionOrder st sort false = slots)
    {index : Nat} (h : index < slots.length) {c : Client} (atClient : st.clients[i]? = some c)
    (attached : c.session = some slots[index]) (control : c.control = true)
    (off : nextRoundsWithoutDestruction g inv cmd i sort n st)
    (ran : runRounds g inv cmd n st = some after) :
    (after.clients[i]?).bind Client.session = slots[(index + n) % slots.length]? := by
  induction n generalizing st after index c with
  | zero =>
    simp [runRounds] at ran
    subst after
    simp [atClient, attached, Nat.mod_eq_of_lt h, List.getElem?_eq_getElem h]
  | succ n ih =>
    cases one : run g st inv cmd with
    | none => simp [runRounds, one] at ran
    | some step =>
      have result : step.status = .ok := by
        by_cases good : step.status = .ok
        · exact good
        · simp [runRounds, one, good] at ran
      have rest : runRounds g inv cmd n step.state = some after := by
        simpa [runRounds, one, result] using ran
      obtain ⟨keys, moved, hit, ctrl, now⟩ := switch_next_once_without_destruction wf shape next sorted orderEq h
        call atClient attached control off.1 one result
      have idx : (index + 1) % slots.length < slots.length := Nat.mod_lt _ (by omega)
      rw [List.getElem?_eq_getElem idx] at now
      have order' := (fixed_session_order stable keys).trans orderEq
      have claim := ih (run_wellFormed wf one) order' idx hit now ctrl (off.2 _ one result) rest
      simpa [Nat.add_assoc, Nat.add_comm 1 n] using claim

theorem switch_next_wraps {g : Given} {st after : State} {inv : Invocation} {cmd : Parse.Cmd}
    {sort : SortOrder} {slots : List Nat} {i index : Nat} {c : Client}
    (wf : WellFormed st) (shape : SwitchFlags cmd) (next : has cmd 'n' = true)
    (sorted : sortOf cmd = some sort) (stable : sort ≠ .activity)
    (orderEq : sessionOrder st sort false = slots) (h : index < slots.length)
    (call : inv.client = some i) (atClient : st.clients[i]? = some c)
    (attached : c.session = some slots[index]) (control : c.control = true)
    (off : nextRoundsWithoutDestruction g inv cmd i sort st.sessions.length st)
    (ran : runRounds g inv cmd st.sessions.length st = some after) :
    (after.clients[i]?).bind Client.session = c.session := by
  have length : slots.length = st.sessions.length := orderEq ▸ (ordered_ids st sort).length_eq.trans
    (List.length_map _)
  have claim := switch_next_iterates shape next sorted stable call _ wf orderEq h atClient attached control off ran
  rw [← length, Nat.add_mod_right, Nat.mod_eq_of_lt h, List.getElem?_eq_getElem h] at claim
  exact claim.trans attached.symm

set_option maxHeartbeats 4000000 in
example :
    let cmd := (command ["switch-client", "-n", "-O", "activity"]).getD default
    let result := runRounds clientFixtureGiven { client := some 0 } cmd 3 fourthScene
    (result.bind fun s => s.clients[0]?.bind Client.session) = some 1 := by decide +kernel


def detachSelects (cmd : Parse.Cmd) (target : Nat) (source : Option Nat) (row : Client × Nat) : Bool :=
  row.1.accessExit.isNone &&
    if has cmd 's' then row.1.session == source
    else if has cmd 'a' then row.1.session.isSome && row.2 != target
    else row.2 == target

theorem detachSelects_exiting {cmd : Parse.Cmd} {target : Nat} {source : Option Nat}
    {row : Client × Nat} (exiting : row.1.accessExit.isSome = true) :
    detachSelects cmd target source row = false := by
  unfold detachSelects
  cases h : row.1.accessExit with
  | none => simp [h] at exiting
  | some _ => rfl

theorem count_partition (xs : List α) (remove seen : α → Bool) :
    (xs.filter (fun x => !remove x)).countP seen + (xs.filter remove).countP seen = xs.countP seen := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases p : remove x <;> cases q : seen x <;>
      simp [p, q] <;> omega

theorem detach_command {g : Given} {st : State} {inv : Invocation} {cmd : Parse.Cmd}
    {i : Nat} {c : Client} {source : FindState}
    (entry : entryName cmd = bytes "detach-client")
    (lookup : lookupClient g st (queueClient g st inv) (flag cmd 't') = .ok (i, c))
    (resolved : (if has cmd 's' then
      Sessions.resolve g st (queueClient g st inv) (flag cmd 's') .session { canFail := true }
      else .ok {}) = .ok source)
    (allowed : ((callingClient st (queueClient g st inv)).any (fun c => clientHas c "read-only") &&
      (has cmd 's' || has cmd 'a' || (queueClient g st inv).client != some i)) = false)
    (selected : (has cmd 's' && source.session.isNone) = false)
    (shell : has cmd 'E' = false)
    (parent : (has cmd 'P' && (st.clients.zipIdx.filter (detachSelects cmd i source.session)).any
      (!·.1.control)) = false) :
    ∃ edit : Change st, run g st inv cmd = some ((
      let ev := events ((st.clients.zipIdx.filter (detachSelects cmd i source.session)).flatMap
        (fun _ => ["client-detached", "client-closed"]))
      let out := (st.clients.zipIdx.filter (detachSelects cmd i source.session)).map
        (fun (_, j) => (j, bytes "%exit"))
      if g.deferWindowSizes then resizeSettled g edit ev out else settle g edit ev out).step inv) ∧
      edit.state = recount { st with clients :=
        ((st.clients.zipIdx.filter (fun row => !detachSelects cmd i source.session row)).map Prod.fst) } := by
  rw [run_detach_dispatch _ _ _ _ entry]
  unfold detach
  simp only [lookup, resolved, allowed, selected, shell, Bool.false_eq_true, ↓reduceIte, Id.run, Pure.pure]
  change (has cmd 'P' && (st.clients.zipIdx.filter (fun row : Client × Nat => row.1.accessExit.isNone &&
    if has cmd 's' then row.1.session == source.session
    else if has cmd 'a' then row.1.session.isSome && row.2 != i
    else row.2 == i)).any (!·.1.control)) = false at parent
  simp only [parent, Bool.false_eq_true, ↓reduceIte]
  exact ⟨retainClients st (fun row => !detachSelects cmd i source.session row), rfl, rfl⟩

theorem detach_empty_exec {g : Given} {st : State} {inv : Invocation} {cmd : Parse.Cmd}
    {i : Nat} {c : Client} {source : FindState}
    (lookup : lookupClient g st inv (flag cmd 't') = .ok (i, c))
    (resolved : (if has cmd 's' then
      Sessions.resolve g st inv (flag cmd 's') .session { canFail := true }
      else .ok {}) = .ok source)
    (allowed : ((callingClient st inv).any (fun c => clientHas c "read-only") &&
      (has cmd 's' || has cmd 'a' || inv.client != some i)) = false)
    (exec : has cmd 'E' = true)
    (empty : (Parse.Lex.cString ((flag cmd 'E').getD [])).isEmpty = true) :
    detach g st inv cmd = success (unchanged st) := by
  unfold detach
  simp only [Id.run, Pure.pure, lookup, resolved, allowed, exec, empty, Bool.false_eq_true,
    ↓reduceIte, Bool.true_or]
  split <;> rfl

theorem detach_counts {g : Given} {st : State} {inv : Invocation} {cmd : Parse.Cmd}
    {i : Nat} {c : Client} {source : FindState} {step : Step}
    (wf : WellFormed st) (counts : ClientsWF st) (entry : entryName cmd = bytes "detach-client")
    (lookup : lookupClient g st (queueClient g st inv) (flag cmd 't') = .ok (i, c))
    (resolved : (if has cmd 's' then
      Sessions.resolve g st (queueClient g st inv) (flag cmd 's') .session { canFail := true }
      else .ok {}) = .ok source)
    (allowed : ((callingClient st (queueClient g st inv)).any (fun c => clientHas c "read-only") &&
      (has cmd 's' || has cmd 'a' || (queueClient g st inv).client != some i)) = false)
    (selected : (has cmd 's' && source.session.isNone) = false)
    (shell : has cmd 'E' = false)
    (parent : (has cmd 'P' && (st.clients.zipIdx.filter (detachSelects cmd i source.session)).any
      (!·.1.control)) = false)
    (ran : run g st inv cmd = some step) (done : step.status = .ok) :
    let victims := st.clients.zipIdx.filter (detachSelects cmd i source.session)
    let survivors := (st.clients.zipIdx.filter (fun row => !detachSelects cmd i source.session row)).map Prod.fst
    let edited := recount { st with clients := survivors }
    let visits := if g.deferWindowSizes then [] else automaticRemovalVisits g edited
    let replay := replayDispositionVisits g visits (indexedSurvivors st edited)
    step.state.clients = replay.1.map Prod.snd ∧
    registryCounts step.state =
      (st.sessions.map (fun s =>
        ((s.id, s.name, s.created), s.attached - attachedCount (victims.map Prod.fst) s.id))).filter
          (fun row => !(visits.map (·.2.id)).contains row.1.1) ∧
    step.lines = (victims.map (fun row : Client × Nat => (row.2, bytes "%exit")) ++ replay.2.2).filterMap
      (fun (j, line) => if inv.client == some j then some line else none) := by
  obtain ⟨edit, outcome, editState⟩ := detach_command entry lookup resolved allowed selected shell parent
  rw [outcome] at ran
  have same := Option.some.inj ran
  subst step
  let victims := (st.clients.zipIdx.filter (detachSelects cmd i source.session)).map Prod.fst
  have editedSessions : edit.state.sessions =
      st.sessions.map (fun s => { s with attached := s.attached - attachedCount victims s.id }) := by
    rw [editState]
    simp only [recount]
    apply List.map_congr_left
    intro s hs
    have part := count_partition st.clients.zipIdx (detachSelects cmd i source.session)
      (fun row => countedSession row.1 == some s.id)
    have total : st.clients.zipIdx.countP (fun row => countedSession row.1 == some s.id) = s.attached := by
      have eq := congrArg (fun cs : List Client => cs.countP (fun c => countedSession c == some s.id))
        (List.zipIdx_map_fst 0 st.clients)
      rw [counts.counts s hs, attachedCount]
      rw [List.countP_map] at eq
      exact eq
    rw [total] at part
    have sameCount :
        attachedCount ((st.clients.zipIdx.filter (fun row => !detachSelects cmd i source.session row)).map Prod.fst) s.id =
          s.attached - attachedCount victims s.id := by
      simp only [victims, attachedCount, List.countP_map, Function.comp_def]
      omega
    rw [sameCount]
  have editedRegistry : registryCounts edit.state =
      st.sessions.map (fun s => ((s.id, s.name, s.created), s.attached - attachedCount victims s.id)) := by
    simp only [registryCounts, editedSessions, List.map_map, Function.comp_def]
  cases defer : g.deferWindowSizes
  · simp only [defer, Bool.false_eq_true, ↓reduceIte] at done ⊢
    obtain ⟨_, registry, roster, lines, noLines⟩ :=
      settle_disposition edit _ _ none (edit.wellFormed wf) (edit.clientsWF wf counts) done
    refine ⟨?_, ?_, ?_⟩
    · simpa only [Result.step, editState] using roster
    · rw [editedRegistry, editState] at registry
      simpa only [Result.step] using registry
    · simp only [Result.step, noLines, List.nil_append, lines, editState]
  · simp only [defer, ↓reduceIte, resizeSettled, Result.step, replayDispositionVisits, List.append_nil]
    refine ⟨?_, ?_, ?_⟩
    · rw [editState]
      exact (indexedSurvivors_clients st _).symm
    · rw [editedRegistry]
      exact (List.filter_eq_self.mpr fun _ _ => rfl).symm
    · simp

set_option maxHeartbeats 4000000 in
example :
    let st := Sessions.putOption two (.session 0) "destroy-unattached" (.number 1)
    let switched := invoke st (some 0) ["switch-client", "-t", "peer"]
    let detached := invoke st (some 0) ["detach-client"]
    switched.map (fun step => (step.status, step.state.sessions.map (fun s => (s.id, s.attached)))) =
      some (.ok, [(1, 2)]) ∧
    detached.map (fun step => (step.status, step.state.sessions.map (fun s => (s.id, s.attached)), step.lines)) =
      some (.ok, [(1, 1)], [bytes "%exit"]) := by decide +kernel

set_option maxHeartbeats 4000000 in
example :
    let st := detachOnDestroy (fixture [{ cam with flags := [bytes "suspended"] }, ada, bea])
    let st := Sessions.putOption st (.session 0) "destroy-unattached" (.number 1)
    view st (some 1) ["switch-client", "-n"] = yes [{ movedAda with lastSession := none }, bea] :=
  by decide +kernel

theorem detach_missing_source {g : Given} {st : State} {inv : Invocation} {cmd : Parse.Cmd}
    {i : Nat} {c : Client} {source : FindState}
    (entry : entryName cmd = bytes "detach-client") (bySession : has cmd 's' = true)
    (lookup : lookupClient g st (queueClient g st inv) (flag cmd 't') = .ok (i, c))
    (resolved : Sessions.resolve g st (queueClient g st inv) (flag cmd 's') .session
      { canFail := true } = .ok source) (missing : source.session = none)
    (allowed : ((callingClient st (queueClient g st inv)).any
      (fun c => clientHas c "read-only")) = false) :
    ∃ step, run g st inv cmd = some step ∧ step.status = .ok ∧
      step.state = st ∧ step.lines = [] := by
  rw [run_detach_dispatch _ _ _ _ entry]
  unfold detach
  simp only [lookup, bySession, resolved, missing, allowed, Bool.false_and, Bool.true_and,
    Option.isNone_none, Bool.false_eq_true, ↓reduceIte, Id.run, Pure.pure]
  exact ⟨_, rfl, rfl, rfl, rfl⟩

theorem run_list_commands_dispatch (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (entry : entryName cmd = bytes "list-commands") :
    run g st inv cmd = some ((listCommands g st (queueClient g st inv) cmd).step inv) := by
  unfold run runDetailed
  rw [entry]
  have handled : handles (bytes "list-commands") = true := by decide +kernel
  have decoded : (String.fromUTF8? (ByteArray.mk (bytes "list-commands").toArray)).getD "" =
      "list-commands" := by decide +kernel
  have readable : readOnlyCommand (bytes "list-commands") = true := by decide +kernel
  simp only [handled, readable, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, decoded]
  rfl

theorem list_clients_readonly {g : Given} {st : State} {inv : Invocation} {cmd : Parse.Cmd}
    {step : Step} (entry : entryName cmd = bytes "list-clients")
    (ran : run g st inv cmd = some step) : step.state = st := by
  unfold run runDetailed at ran
  rw [entry] at ran
  have handled : handles (bytes "list-clients") = true := by decide +kernel
  have readable : readOnlyCommand (bytes "list-clients") = true := by decide +kernel
  have decoded : (String.fromUTF8? (ByteArray.mk (bytes "list-clients").toArray)).getD "" =
      "list-clients" := by decide +kernel
  simp only [handled, readable, decoded, Bool.not_true, Bool.and_false, Bool.false_eq_true,
    ↓reduceIte, Option.map_some, Option.some.injEq] at ran
  have same : (listClients g st (queueClient g st inv) cmd).step inv = step := ran
  rw [← same]
  unfold listClients
  split
  · rfl
  · split
    · rfl
    · split <;> rfl

theorem list_commands_table {g : Given} {st : State} {inv : Invocation} {cmd : Parse.Cmd}
    (entry : entryName cmd = bytes "list-commands")
    (all : positionals cmd = []) (plain : flag cmd 'F' = none) :
    ∃ step, run g st inv cmd = some step ∧ step.state = st ∧ step.status = .ok ∧
      step.lines = Parse.table.toList.map (fun row => row.name ++
        row.alias.elim [] (fun alias => bytes " (" ++ alias ++ bytes ")") ++ [32] ++ row.usage) := by
  rw [run_list_commands_dispatch _ _ _ _ entry]
  refine ⟨_, rfl, ?_⟩
  simp [listCommands, commandRows, all, plain, Result.step, usageLine, unchanged]

theorem command_lookup_bound {name : Bytes} {idx : Nat} (found : Parse.lookup Parse.table name = .ok idx) :
    idx < Parse.table.size := by
  have member {p : Parse.Entry × Nat} (h : p ∈ Parse.table.toList.zipIdx) :
      p.2 < Parse.table.size := by simpa using List.snd_lt_of_mem_zipIdx h
  rw [Parse.lookup_total_spec] at found
  cases h : Parse.Lookup.firstAliasBeforeExact name Parse.table.toList.zipIdx with
  | some pair =>
    rcases pair with ⟨row, j⟩
    simp only [h, Except.ok.injEq] at found
    subst idx
    exact member (List.mem_of_find?_eq_some (Option.filter_eq_some_iff.mp h).1)
  | none =>
    rw [h] at found
    cases p : Parse.Lookup.prefixMatches name Parse.table.toList.zipIdx with
    | nil => simp [p] at found
    | cons head rest =>
      rcases head with ⟨row, j⟩
      have hmem : (row, j) ∈ Parse.table.toList.zipIdx := by
        apply (List.mem_filter.mp (p.symm ▸ List.mem_cons_self)).1
      cases rest with
      | nil =>
        simp [p] at found
        subst idx
        exact member hmem
      | cons other rest =>
        by_cases exactName : row.name = name
        · simp [p, exactName] at found
          subst idx
          exact member hmem
        · simp [p, exactName] at found

theorem list_commands_named {g : Given} {st : State} {inv : Invocation} {cmd : Parse.Cmd}
    {name : Bytes} (entry : entryName cmd = bytes "list-commands")
    (named : positionals cmd = [name]) (plain : flag cmd 'F' = none) :
    ∃ step, run g st inv cmd = some step ∧ step.state = st ∧
      match Parse.lookup Parse.table name with
      | .ok idx => ∃ row, Parse.table[idx]? = some row ∧ step.status = .ok ∧ step.lines = [usageLine row]
      | .error cause => step.status = .error ∧ step.error = some cause ∧ step.lines = [] := by
  rw [run_list_commands_dispatch _ _ _ _ entry]
  refine ⟨_, rfl, ?_⟩
  cases result : Parse.lookup Parse.table name with
  | error cause =>
    simp [listCommands, commandRows, named, result, Except.map, fail, failed, Sessions.failure, Result.step, unchanged]
  | ok idx =>
    have h := command_lookup_bound result
    have row := Array.getElem?_eq_getElem (xs := Parse.table) h
    simp [listCommands, commandRows, named, result, Except.map, plain, row, Result.step, unchanged]

set_option maxHeartbeats 4000000 in
example : view three (some 1) ["detach-client", "-a", "-P"] = yes [ada] := by decide +kernel


theorem recount_eq (st : State)
    (counts : ∀ s ∈ st.sessions, s.attached = attachedCount st.clients s.id) : recount st = st := by
  have same : (recount st).sessions = st.sessions := by
    change (st.sessions.map (fun s => { s with attached := attachedCount st.clients s.id })) = _
    calc
      _ = st.sessions.map id := by
        apply List.map_congr_left
        intro s hs
        rw [← counts s hs]
        rfl
      _ = _ := List.map_id _
  change { st with sessions := (recount st).sessions } = st
  rw [same]

theorem updateSession_noop (g : Given) (st : State) (id : Nat) (c : Client) :
    (updateSession g st id c none false false).state = st := by
  have eq : (updateSession g st id c none false false).state.sessions = st.sessions := by
    change (st.sessions.map (fun s => if s.id == id then s else s)) = st.sessions
    simp
  change { st with sessions := (updateSession g st id c none false false).state.sessions } = st
  rw [eq]

theorem changeClient_noop (st : State) (i : Nat) :
    (changeClient st i id).state = recount st := by
  change recount { st with clients := st.clients.modify i id } = recount st
  rw [List.modify_id]

theorem retainClients_all (st : State) :
    (retainClients st (fun _ => true)).state = recount st := by
  have unfiltered : st.clients.zipIdx.filter (fun _ => true) = st.clients.zipIdx :=
    List.filter_eq_self.mpr (by simp)
  simp [retainClients, putClients, unfiltered, List.zipIdx_map_fst]

theorem find_recount (st : State) (sid : Nat) :
    sessionById (recount st) sid = (sessionById st sid).map
      (fun s => { s with attached := attachedCount st.clients s.id }) := by
  unfold recount sessionById
  rw [List.find?_map]
  rfl

theorem modify_at_congr (xs : List α) (i : Nat) (f h : α → α) {c : α}
    (hit : xs[i]? = some c) (same : f c = h c) : xs.modify i f = xs.modify i h := by
  induction xs generalizing i with
  | nil => simp at hit
  | cons x xs ih =>
    cases i with
    | zero =>
      simp at hit
      subst x
      simp [same]
    | succ i =>
      simp only [List.getElem?_cons_succ] at hit
      simp [ih i hit]

theorem setSession_attach_compatible {g : Given} {st : State} {i a b : Nat} {c : Client}
    (hit : st.clients[i]? = some c) (attached : c.session = some a) (different : a ≠ b)
    (live : b ∈ st.sessions.map Session.id) :
    (setSession g (recount st) i b true).state = (setSession g st i b false).state := by
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp ((live_session_iff _ _).mpr live)
  have recounts : sessionById (recount st) b =
      some { s with attached := attachedCount st.clients s.id } := by simp [find_recount, hs]
  rw [setSession_state _ _ _ _ _ recounts, setSession_state _ _ _ _ _ hs]
  have sameClient : ({ transferred c s.id true with keyTable := defaultKeyTable g st s } : Client) =
      { transferred c s.id false with keyTable := defaultKeyTable g st s } := by
    simp [transferred, attached, find_session_id hs, different]
  have same := modify_at_congr st.clients i
    (fun old => { transferred old s.id true with keyTable := defaultKeyTable g st s })
    (fun old => { transferred old s.id false with keyTable := defaultKeyTable g st s }) hit sameClient
  change recount { (recount st) with clients := _ } = _
  have key : defaultKeyTable g (recount st) { s with attached := attachedCount st.clients s.id } =
      defaultKeyTable g st s := rfl
  simp only [key]
  change recount { (recount st) with clients := st.clients.modify i _ } = _
  rw [same]
  simp [recount, List.map_map, Function.comp_def]

theorem updated_recount {g : Given} {st : State} {sid : Nat} {c : Client}
    (old : ∀ s ∈ st.sessions, s.attached = attachedCount st.clients s.id) :
    recount (updateSession g st sid c none true true).state =
      (updateSession g st sid c none true true).state := by
  apply recount_eq
  intro s hs
  obtain ⟨orig, hold, rfl⟩ := List.mem_map.mp hs
  have proper := old orig hold
  split <;> exact proper

structure AttachFlags (cmd : Parse.Cmd) : Prop where
  entry : entryName cmd = bytes "attach-session"
  directory : flag cmd 'c' = none
  flags : flag cmd 'f' = none
  readonly : has cmd 'r' = false
  environment : has cmd 'E' = false
  detach : has cmd 'd' = false
  kill : has cmd 'x' = false

def attachUpdate (g : Given) (st : State) (i dest : Nat) (c : Client)
    (target : FindState) : Change st :=
  let selected := (selectDestination st dest target).1
  let cd := selected.next (updateSession g selected.state dest c none false false)
  let before := cd.next (changeClient cd.state i id)
  let moved := before.next (setSession g before.state i dest true)
  let touched := moved.next (updateSession g moved.state dest c none true true)
  touched.next (retainClients touched.state (fun _ => true))

set_option linter.unusedSimpArgs false in
theorem attach_command {g : Given} {st : State} {inv : Invocation} {cmd : Parse.Cmd}
    {i dest : Nat} {c : Client} {target : FindState}
    (shape : AttachFlags cmd) (call : inv.client = some i) (atClient : st.clients[i]? = some c)
    (control : c.control = true) (live : st.sessions.isEmpty = false)
    (notNested : ((c.environment.lookup (bytes "TMUX")).any (!·.isEmpty) &&
      (st.windows.any fun w => w.panes.any (·.tty == c.tty))) = false)
    (resolved : sessionTarget g st inv cmd false = .ok target)
    (destination : target.session = some dest) :
    ∃ ev cur, run g st inv cmd = some ((settle g (attachUpdate g st i dest c target) ev [] cur).step inv) := by
  rw [run_attach_dispatch _ _ _ _ shape.entry]
  have noDir := shape.directory
  have noFlags := shape.flags
  have noReadonly := shape.readonly
  have noEnv := shape.environment
  have noDetach := shape.detach
  have noKill := shape.kill
  unfold attach
  cases hc : flag cmd 'c' <;> try simp_all only [Option.some_ne_none]
  cases hf : flag cmd 'f' <;> try simp_all only [Option.some_ne_none]
  cases hr : has cmd 'r' <;> try simp_all only [Bool.true_eq_false]
  cases he : has cmd 'E' <;> try simp_all only [Bool.true_eq_false]
  cases hd : has cmd 'd' <;> try simp_all only [Bool.true_eq_false]
  cases hx : has cmd 'x' <;> try simp_all only [Bool.true_eq_false]
  simp only [live, call, atClient, control, notNested, resolved, destination, Option.isSome_none,
    Option.bind_none, Option.elim_none, Bool.not_true, Bool.not_false, Bool.false_eq_true,
    Bool.false_and, Bool.and_false, Bool.false_or, ↓reduceIte, Id.run, Pure.pure]
  refine ⟨(selectDestination st dest target).2 ++ events (["client-session-changed"] ++
    (if c.session.isNone then ["client-attached"] else [])),
    (if target.link.isSome then some target else none), ?_⟩
  have gone {α : Type} (xs : List α) : xs.filter (fun _ => false) = [] := by
    induction xs <;> simp_all
  simp only [gone, List.map_nil, List.flatMap_nil, List.append_nil]
  rfl

theorem attach_update_state {g : Given} {st : State} {i a dest : Nat} {c : Client} {target : FindState}
    (hit : st.clients[i]? = some c) (attached : c.session = some a) (different : a ≠ dest)
    (live : dest ∈ st.sessions.map Session.id) :
    (attachUpdate g st i dest c target).state = (switchUpdate g st i dest c (some target)).state := by
  let selected := (selectDestination st dest target).1
  let moved := (setSession g selected.state i dest false).state
  have frame := selected_frame st dest target
  have selectedHit : selected.state.clients[i]? = some c := by simpa [selected, frame.1] using hit
  have stillLive : dest ∈ selected.state.sessions.map Session.id := registryKeys_eq_ids frame.2 ▸ live
  have compatible := setSession_attach_compatible (g := g) selectedHit attached different stillLive
  have good : ∀ s ∈ moved.sessions, s.attached = attachedCount moved.clients s.id := by
    obtain ⟨row, hrow⟩ := Option.isSome_iff_exists.mp ((live_session_iff _ _).mpr stillLive)
    unfold moved
    rw [setSession_state _ _ _ _ _ hrow]
    intro s hs
    obtain ⟨orig, _, rfl⟩ := List.mem_map.mp hs
    rfl
  change (retainClients
    (updateSession g (setSession g (changeClient (updateSession g selected.state dest c none false false).state i id).state
      i dest true).state dest c none true true).state (fun _ => true)).state =
    (updateSession g moved dest c none true true).state
  rw [updateSession_noop, changeClient_noop, compatible, retainClients_all]
  exact updated_recount good

theorem attach_from_control_is_switch {g : Given} {st : State} {inv : Invocation}
    {attachCmd switchCmd : Parse.Cmd} {i a dest : Nat} {c : Client} {target : FindState}
    (attachShape : AttachFlags attachCmd) (switchShape : SwitchFlags switchCmd)
    (switchFlags : has switchCmd 'n' = false ∧ has switchCmd 'l' = false ∧ sortOf switchCmd = some .natural)
    (call : inv.client = some i) (hit : st.clients[i]? = some c) (control : c.control = true)
    (attached : c.session = some a) (different : a ≠ dest)
    (live : dest ∈ st.sessions.map Session.id)
    (notNested : ((c.environment.lookup (bytes "TMUX")).any (!·.isEmpty) &&
      (st.windows.any fun w => w.panes.any (·.tty == c.tty))) = false)
    (attachTarget : sessionTarget g st inv attachCmd false = .ok target)
    (switchTarget : sessionTarget g st inv switchCmd true = .ok target)
    (destination : target.session = some dest)
    (ready : Settlement g (switchUpdate g st i dest c (some target)).state) :
    ∃ attachedStep switchedStep,
      run g st inv attachCmd = some attachedStep ∧ run g st inv switchCmd = some switchedStep ∧
      attachedStep.status = .ok ∧ switchedStep.status = .ok ∧ attachedStep.state = switchedStep.state := by
  obtain ⟨n, l, sorted⟩ := switchFlags
  have nonempty : st.sessions.isEmpty = false := by
    cases h : st.sessions <;> simp_all
  obtain ⟨attachEvents, attachCurrent, attachRun⟩ :=
    attach_command attachShape call hit control nonempty notNested attachTarget destination
  have destination' : (if has switchCmd 'n' then advance (sessionOrder st .natural false) a
    else if has switchCmd 'l' then c.lastSession.filter (fun id => (sessionById st id).isSome)
    else target.session) = some dest := by simp [n, l, destination]
  obtain ⟨switchEvents, switchCurrent, switchRun⟩ :=
    switch_command switchShape call hit attached control switchTarget sorted destination'
  simp only [n, l, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at switchRun
  have equal := attach_update_state (g := g) (target := target) hit attached different live
  have readyAttach : Settlement g (attachUpdate g st i dest c target).state := equal.symm ▸ ready
  exact ⟨_, _, attachRun, switchRun, settle_ok _ _ _ _ readyAttach, settle_ok _ _ _ _ ready,
    settle_state_eq equal attachEvents switchEvents [] [] attachCurrent switchCurrent⟩

def retainedLastScene : State := fixture [{ ada with lastSession := some 1 }, bea]

set_option maxHeartbeats 4000000 in
example :
    ((invoke retainedLastScene (some 0) ["attach-session", "-t", "name"]).bind
      fun step => step.state.clients[0]?.bind Client.lastSession) = some 0 ∧
    ((invoke retainedLastScene (some 0) ["switch-client", "-t", "name"]).bind
      fun step => step.state.clients[0]?.bind Client.lastSession) = some 1 := by decide +kernel

set_option maxHeartbeats 4000000 in
example :
    ((invoke (fixture [jade]) (some 0) ["attach-session", "-t", "peer"]).bind
      fun step => step.state.clients[0]?.bind Client.session) = some 1 ∧
    ((invoke (fixture [jade]) (some 0) ["switch-client", "-t", "peer"]).bind
      Step.error) = some (bytes "no current client") := by decide +kernel

end Tmuxspec.Server.Clients
