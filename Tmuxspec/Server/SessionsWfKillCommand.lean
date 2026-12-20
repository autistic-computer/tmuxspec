import Tmuxspec.Server.SessionsWfCollisionLinks

namespace Tmuxspec.Server.Sessions

theorem outcomes_findSomeM {f : α → CommandM (Option β)} {E : Step → Prop}
    (rows : List α) (h : ∀ row, Outcomes (f row) (fun _ => True) E) :
    Outcomes (rows.findSomeM? f) (fun _ => True) E := by
  induction rows with
  | nil => trivial
  | cons row rest ih =>
    rw [List.findSomeM?_cons]
    refine (h row).bind fun item _ => ?_
    cases item
    · exact ih
    · trivial

theorem outcomes_mapM {f : α → CommandM β} {E : Step → Prop}
    (rows : List α) (h : ∀ row, Outcomes (f row) (fun _ => True) E) :
    Outcomes (rows.mapM f) (fun _ => True) E := by
  induction rows with
  | nil => trivial
  | cons row rest ih =>
    rw [List.mapM_cons]
    exact (h row).bind fun _ _ => ih.bind fun _ _ => trivial

theorem killOthers_wf (g : Given) (inv : Invocation) (cmd : Parse.Cmd) (sid wid : Nat)
    (fuel : Nat) (st : State) (events : List String) (wf : WellFormed st) :
    Outcomes (killOthers g inv cmd sid wid fuel st events) (fun a => WellFormed a.1)
      DeferredOutside := by
  induction fuel generalizing st events with
  | zero => exact wf
  | succ fuel ih =>
    rw [killOthers]
    split
    next s found =>
      refine (outcomes_findSomeM (f := fun link : Winlink => do
        let matching ← matchesFilter g st { inv with client := none } (windowScope st s link) (flag cmd 'f')
        return if matching then some link else none) _ ?_).bind ?_
      · intro link
        refine (matchesFilter_deferred ..).bind fun matching _ => ?_
        cases matching <;> trivial
      · intro hit _
        cases hit with
        | none => exact wf
        | some l =>
          refine (canKill_outcomes st l.window).bind fun _ free => ?_
          exact ih _ _ (killWindowId_wf g st l.window false wf free
            (killWindowFold_no_rekey g l.window _ _))
    · exact wf

def removeProtectedLinks (g : Given) (inv : Invocation) (cmd : Parse.Cmd) (sid wid : Nat)
    (st : State) (events : List String) : CommandM (State × List String) :=
  match sessionById st sid with
  | none => pure (st, events)
  | some s => do
    let protectedLinks := s.links.filter (·.window == wid)
    let matching ← protectedLinks.mapM fun link =>
      matchesFilter g st { inv with client := none } (windowScope st s link) (flag cmd 'f')
    if protectedLinks.length > 1 && matching.contains true then
      canKill st wid
      let (st, emitted) := killWindowId g st wid false
      pure (st, events ++ emitted)
    else pure (st, events)

def protectedContinuation (g : Given) (inv : Invocation) (cmd : Parse.Cmd)
    (sid wid : Nat) (st : State) (events : List String) (k : State × List String → CommandM α) :
    CommandM α :=
  match sessionById st sid with
  | none => do
    let a ← pure (st, events)
    k a
  | some s => do
    let protectedLinks := s.links.filter (·.window == wid)
    let matching ← protectedLinks.mapM fun link =>
      matchesFilter g st { inv with client := none } (windowScope st s link) (flag cmd 'f')
    if protectedLinks.length > 1 && matching.contains true then
      do
        canKill st wid
        let a ← pure ((killWindowId g st wid false).1,
          events ++ (killWindowId g st wid false).2)
        k a
    else do
      let a ← pure (st, events)
      k a

theorem removeProtectedLinks_bind (g : Given) (inv : Invocation) (cmd : Parse.Cmd)
    (sid wid : Nat) (st : State) (events : List String) (k : State × List String → CommandM α) :
    protectedContinuation g inv cmd sid wid st events k =
      (removeProtectedLinks g inv cmd sid wid st events >>= k) := by
  unfold protectedContinuation removeProtectedLinks
  cases found : sessionById st sid with
  | none => rfl
  | some s =>
    dsimp only
    rw [bind_assoc]
    congr 1
    funext matching
    split <;> simp

theorem removeProtectedLinks_wf (g : Given) (inv : Invocation) (cmd : Parse.Cmd)
    (sid wid : Nat) (st : State) (events : List String) (wf : WellFormed st) :
    Outcomes (removeProtectedLinks g inv cmd sid wid st events)
      (fun a => WellFormed a.1) DeferredOutside := by
  unfold removeProtectedLinks
  split
  · exact wf
  next s found =>
    refine (outcomes_mapM _ (fun link =>
      matchesFilter_deferred g st { inv with client := none } (windowScope st s link) (flag cmd 'f'))).bind fun matching _ => ?_
    split
    · exact (canKill_outcomes st wid).bind fun _ free =>
        killWindowId_wf g st wid false wf free (killWindowFold_no_rekey g wid _ _)
    · exact wf

def renumberFoldCollision (g : Given) : List Session → State → Bool
  | [], _ => false
  | s :: ss, st =>
    renumberIfCollision g st s.id || renumberFoldCollision g ss (renumberIf g st s.id)

theorem renumberHistory_eq (s : Session) (base current : Nat) :
    let links := newLinkIndices s.links base
    WindowHistory (rebuildIndex s links current (s.lastWindows.filterMap fun i => do
      let old ← linkAt s i
      let link ← links.find? (·.window == old.window)
      return link.index)) = WindowHistory s := by
  let links := newLinkIndices s.links base
  have unique : (links.map Winlink.index).Nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    exact (newLinkIndices_pairwise s.links base).imp Nat.ne_of_lt
  have preserved (old : Winlink) (mem : old ∈ s.links) :
      ∃ l, links.find? (·.window == old.window) = some l := by
    have paired : old ∈ (s.links.zipIdx base).map Prod.fst := by simpa
    obtain ⟨⟨l, i⟩, member, rfl⟩ := List.mem_map.mp paired
    exact find_key_exists (key := Winlink.window)
      ⟨{ l with index := i }, List.mem_map_of_mem member, rfl⟩
  unfold WindowHistory
  simp only [rebuildIndex, List.filterMap_filterMap]
  congr 1
  funext i
  cases found : linkAt s i with
  | none => rfl
  | some old =>
    obtain ⟨l, matchOld⟩ := preserved old (link_lookup found).1
    obtain ⟨mem, wid⟩ := find_some_key matchOld
    obtain ⟨l', got⟩ := find_key_exists (key := Winlink.index) ⟨l, mem, rfl⟩
    have equal := registryId_inj Winlink.index unique (find_some_key got).1 mem (find_some_key got).2
    subst l'
    change (do
      let i ← (do
        let link ← links.find? (·.window == old.window)
        pure link.index : Option Nat)
      (links.find? (·.index == i)).map Winlink.window : Option Nat) = some old.window
    simp [matchOld, got, wid, bind, Option.bind, pure]

theorem renumberIfCollision_after_renumberIf (g : Given) (st : State) (id other : Nat) :
    renumberIfCollision g (renumberIf g st id) other = renumberIfCollision g st other := by
  unfold renumberIf
  split
  next s found =>
    split
    · unfold renumber
      dsimp only
      split
      · rfl
      · rename_i fits
        let links := newLinkIndices s.links (baseIndex g st s)
        let history := s.lastWindows.filterMap fun i => do
          let old ← linkAt s i
          let link ← links.find? (·.window == old.window)
          return link.index
        let current := ((s.links.zip links).find? fun (old, _) => old.index == s.current)
          |>.map (·.2.index) |>.getD s.current
        let t := rebuildIndex s links current history
        let after := rekeyMark (replaceSession st t) s.id fun i =>
          ((s.links.zip links).find? fun (old, _) => old.index == i)
            |>.map (·.2.index) |>.getD i
        change renumberIfCollision g after other = _
        have sid := (session_lookup found).2
        have opts : after.options = st.options := rfl
        have lookup := sessionById_replaceSession st t other
        change sessionById after other = _ at lookup
        change (sessionById after other).any _ = _
        rw [lookup]
        by_cases same : other = id
        · subst other
          rw [found]
          have idEq : t.id = s.id := rfl
          have historyEq : WindowHistory t = WindowHistory s :=
            renumberHistory_eq s (baseIndex g st s) current
          have lengthEq : t.links.length = s.links.length := by simp [t, rebuildIndex, links, newLinkIndices]
          simp [renumberIfCollision, found, idEq, sid, renumberCollision, historyEq, lengthEq,
            baseIndex, optionNumber, opts]
        · cases h : sessionById st other <;>
            simp [renumberIfCollision, h, show t.id = id from sid, same, renumberCollision,
              baseIndex, optionNumber, opts] <;> rfl
    · rfl
  · rfl

def renumberFoldCollisionInput (g : Given) (sessions : List Session) (st : State) : Bool :=
  sessions.any (fun s => renumberIfCollision g st s.id)

theorem renumberFoldCollision_eq_input (g : Given) (sessions : List Session) (st : State) :
    renumberFoldCollision g sessions st = renumberFoldCollisionInput g sessions st := by
  induction sessions generalizing st with
  | nil => rfl
  | cons s ss ih =>
    simp only [renumberFoldCollision, ih, renumberFoldCollisionInput, List.any_cons,
      renumberIfCollision_after_renumberIf]

theorem renumberFold_wf (g : Given) (sessions : List Session) (st : State) (wf : WellFormed st)
    (safe : renumberFoldCollision g sessions st = false) :
    WellFormed (sessions.foldl (fun state s => renumberIf g state s.id) st) := by
  induction sessions generalizing st with
  | nil => exact wf
  | cons s ss ih =>
    obtain ⟨one, rest⟩ := Bool.or_eq_false_iff.mp safe
    exact ih _ (renumberIf_open (OpenWF.of_wellFormed wf []) one).1.close rest

structure CollisionSession where
  id : Nat
  group : Option Bytes
  slots : CollisionLinks

def collisionSession (s : Session) : CollisionSession :=
  ⟨s.id, s.group, collisionLinks s⟩

def collisionSessionById (rows : List CollisionSession) (id : Nat) : Option CollisionSession :=
  rows.find? (·.id == id)

theorem collisionSessionById_map (st : State) (id : Nat) :
    collisionSessionById (st.sessions.map collisionSession) id =
      (sessionById st id).map collisionSession := List.find?_map

def CollisionSession.replace (rows : List CollisionSession) (s : CollisionSession) :
    List CollisionSession :=
  rows.map fun old => if old.id == s.id then s else old

def CollisionSession.detach (rows : List CollisionSession) (s : CollisionSession) (i : Nat) :
    List CollisionSession :=
  if s.slots.links.length == 1 then rows.filter (·.id != s.id)
  else CollisionSession.replace rows { s with slots := s.slots.detach i }

theorem CollisionSession.detach_map (st : State) (s : Session) (l : Winlink) (pin : Option Nat) :
    (Sessions.detach st s l pin).1.sessions.map collisionSession =
      (collisionSession s).detach (st.sessions.map collisionSession) l.index := by
  rw [collisionLinks_detach_sessions st s l pin collisionSession CollisionSession.mk (fun _ => rfl)]
  by_cases only : s.links.length = 1
  · simp [only, CollisionSession.detach, collisionSession, collisionLinks, List.filter_map, Function.comp_def]
  · simp only [only, ite_false, CollisionSession.detach, collisionSession, collisionLinks,
      beq_iff_eq, CollisionSession.replace, List.map_map, Function.comp_def]
    rfl

def collisionOption (g : Given) (st : State) (id : Nat) (name : String) : Int :=
  optionNumber g st (.session id) name

def collisionBase (g : Given) (st : State) (id : Nat) : Nat :=
  min maxIndex (collisionOption g st id "base-index").toNat

def CollisionSession.renumberCollision (g : Given) (st : State) (s : CollisionSession) : Bool :=
  collisionOption g st s.id "renumber-windows" != 0 && s.slots.collision (collisionBase g st s.id)

def CollisionSession.renumber (s : CollisionSession) (base : Nat) : CollisionSession :=
  let links := newLinkIndices s.slots.links base
  let current := ((s.slots.links.zip links).find? fun (old, _) => old.index == s.slots.current)
    |>.map (·.2.index) |>.getD s.slots.current
  let history := s.slots.windows.filterMap fun wid => (links.find? (·.window == wid)).map Winlink.index
  { s with slots := ⟨links, current, history⟩ }

def CollisionSession.renumberIf (g : Given) (st : State) (rows : List CollisionSession)
    (id : Nat) : List CollisionSession :=
  match collisionSessionById rows id with
  | none => rows
  | some s =>
    let base := collisionBase g st id
    if collisionOption g st id "renumber-windows" != 0 && s.slots.links.length ≤ maxIndex - base + 1
    then CollisionSession.replace rows (s.renumber base)
    else rows

theorem CollisionSession.renumberIf_map (g : Given) (st : State) (id : Nat) :
    (Sessions.renumberIf g st id).sessions.map collisionSession =
      CollisionSession.renumberIf g st (st.sessions.map collisionSession) id := by
  unfold Sessions.renumberIf CollisionSession.renumberIf
  rw [collisionSessionById_map]
  cases found : sessionById st id with
  | none => rfl
  | some s =>
    have idEq := (session_lookup found).2
    have base : baseIndex g st s = collisionBase g st id := by
      simp only [baseIndex, collisionBase, collisionOption, idEq]
    by_cases active : (optionNumber g st (.session id) "renumber-windows" != 0) = true
    · by_cases fits : s.links.length ≤ maxIndex - collisionBase g st id + 1
      · have bound : ¬ s.links.length > maxIndex - collisionBase g st id + 1 := Nat.not_lt.mpr fits
        let next := (collisionSession s).renumber (collisionBase g st id)
        let history := s.lastWindows.filterMap fun i => do
          let old ← linkAt s i
          let l ← next.slots.links.find? (·.window == old.window)
          return l.index
        let t := rebuildIndex s next.slots.links next.slots.current history
        have projected : collisionSession t = next := by
          have historyEq : history = next.slots.history := by
            change _ = (WindowHistory s).filterMap _
            unfold history WindowHistory
            rw [List.filterMap_filterMap]
            congr 1
            funext i
            cases linkAt s i with
            | none => rfl
            | some old =>
              change (do
                let l ← next.slots.links.find? (·.window == old.window)
                pure l.index : Option Nat) = (next.slots.links.find? (·.window == old.window)).map Winlink.index
              cases next.slots.links.find? (·.window == old.window) <;> rfl
          change CollisionSession.mk s.id s.group
            ⟨next.slots.links, next.slots.current, history⟩ = next
          rw [historyEq]
          rfl
        have shape : (Sessions.renumber g st s).sessions = (replaceSession st t).sessions := by
          simp only [Sessions.renumber, base, bound, ite_false]
          rfl
        simp only [active, ite_true, Option.map_some, collisionOption, Bool.true_and,
          show (collisionSession s).slots.links.length = s.links.length from rfl, fits, decide_true]
        rw [shape, map_replaceSession]
        unfold CollisionSession.replace
        rw [List.map_map]
        simp only [Function.comp_def, projected, show t.id = s.id from rfl]
        rfl
      · have over := Nat.lt_of_not_ge fits
        simp [collisionOption, active, Sessions.renumber, base, fits, over, collisionSession, collisionLinks]
    · simp [collisionOption, active]

def CollisionSession.killFrom (wid : Nat) (s : CollisionSession)
    (rows : List CollisionSession) : List CollisionSession :=
  s.slots.links.foldl (fun acc l =>
    if l.window != wid then acc else
    match collisionSessionById acc s.id with
    | none => acc
    | some actual => actual.detach acc l.index) rows

theorem CollisionSession.killFrom_map (s : Session) (wid : Nat) (acc : State × List String) :
    (killFromSession s wid acc).1.sessions.map collisionSession =
      (collisionSession s).killFrom wid (acc.1.sessions.map collisionSession) := by
  unfold killFromSession CollisionSession.killFrom
  change _ = s.links.foldl _ _
  have sid : (collisionSession s).id = s.id := rfl
  simp only [sid]
  induction s.links generalizing acc with
  | nil => rfl
  | cons l ls ih =>
    simp only [List.foldl_cons]
    rcases acc with ⟨st, events⟩
    by_cases victim : (l.window != wid) = true
    · simpa only [victim, ite_true] using ih (st, events)
    · simp only [victim, ite_false, Bool.false_eq_true, collisionSessionById_map]
      cases found : sessionById st s.id with
      | none => simpa only [Option.map_none] using ih (st, events)
      | some actual =>
        let out := Sessions.detach st actual l (some wid)
        simp only [Option.map_some]
        rw [← CollisionSession.detach_map st actual l (some wid)]
        exact ih (out.1, events ++ out.2)

def collisionSessionsLinking (rows : List CollisionSession) (wid : Nat) : List CollisionSession :=
  rows.filter fun s => s.slots.links.any (·.window == wid)

theorem collisionSessionsLinking_map (st : State) (wid : Nat) :
    collisionSessionsLinking (st.sessions.map collisionSession) wid =
      (sessionsLinking st wid).map collisionSession := by
  rw [collisionSessionsLinking, List.filter_map]
  rfl

def killWindowLinks (rows : List CollisionSession) (wid : Nat) : List CollisionSession :=
  (collisionSessionsLinking rows wid).foldl (fun acc s => s.killFrom wid acc) rows

theorem killWindowLinks_map (g : Given) (st : State) (wid : Nat) :
    (killWindowId g st wid false).1.sessions.map collisionSession =
      killWindowLinks (st.sessions.map collisionSession) wid := by
  unfold killWindowId killWindowLinks
  rw [collisionSessionsLinking_map]
  let visit := fun (acc : State × List String) s => killFromSession s wid acc
  let out := (sessionsLinking st wid).foldl visit (st, [])
  change (releaseWindow out.1 wid).1.sessions.map collisionSession = _
  rw [releaseWindow_sessions]
  have steps (ss : List Session) (acc : State × List String) :
      (ss.foldl visit acc).1.sessions.map collisionSession =
        (ss.map collisionSession).foldl (fun acc s => s.killFrom wid acc)
          (acc.1.sessions.map collisionSession) := by
    induction ss generalizing acc with
    | nil => rfl
    | cons s rest ih =>
      simp only [List.foldl_cons, List.map_cons, ih]
      rw [CollisionSession.killFrom_map]
  exact steps (sessionsLinking st wid) (st, [])

structure LiveSessionOptions (original state : State) : Prop where
  global : state.options.globalSession = original.options.globalSession
  tree : ∀ s ∈ state.sessions, Options.nodeTree state.options (.session s.id) =
    Options.nodeTree original.options (.session s.id)
  clients : state.clients = original.clients
  ids : ∀ s ∈ state.sessions, s.id ∈ original.sessions.map Session.id

theorem LiveSessionOptions.refl (st : State) : LiveSessionOptions st st :=
  ⟨rfl, fun _ _ => rfl, rfl, fun _ mem => List.mem_map_of_mem mem⟩

theorem LiveSessionOptions.number {g : Given} {original st : State}
    (same : LiveSessionOptions original st) {s : Session} (mem : s ∈ st.sessions) (name : String) :
    collisionOption g st s.id name = collisionOption g original s.id name :=
  optionNumber_session same.global (same.tree s mem)

theorem LiveSessionOptions.detach {original st : State} (same : LiveSessionOptions original st)
    {s : Session} (mem : s ∈ st.sessions) (l : Winlink) (pin : Option Nat) :
    LiveSessionOptions original (Sessions.detach st s l pin).1 := by
  have clients := (detach_clients st s l pin).trans same.clients
  by_cases only : s.links.length = 1
  · have sessions : (Sessions.detach st s l pin).1.sessions = (removeSession st s.id).sessions := by
      simpa only [only, ite_true] using detach_sessions_effect st s l pin
    have options := detach_retains st s l pin
    have noFree : ∀ t ∈ (Sessions.detach st s l pin).1.sessions,
        Options.nodeTree (Sessions.detach st s l pin).1.options (.session t.id) =
          Options.nodeTree st.options (.session t.id) := by
      intro t member
      rw [sessions, removeSession] at member
      have present : t ∈ st.sessions.filter (·.id != s.id) := member
      have ne : t.id ≠ s.id := bne_iff_ne.mp (List.mem_filter.mp present).2
      unfold Sessions.detach
      simp only [beq_iff_eq, only, ite_true]
      let gone := { removeSession st s.id with
        options := Options.options_free st.options (.session s.id),
        marked := st.marked.filter (·.session != s.id) }
      let links := sessionLinkOrder s
      let visit := fun (acc : State × List String) (l : Winlink) =>
        let later := (links.dropWhile (·.index != l.index)).drop 1
        let p := if later.any (·.window == l.window) then some l.window else pin
        let (state, events) := releaseWindow acc.1 l.window p
        (state, acc.2 ++ ["window-unlinked"] ++ events)
      have keep (ls : List Winlink) (acc : State × List String) :
          sessionOptions (ls.foldl visit acc).1 = sessionOptions acc.1 := by
        induction ls generalizing acc with
        | nil => rfl
        | cons l rest ih =>
          rw [List.foldl_cons, ih]
          exact releaseWindow_sessionOptions _ _ _
      change Options.nodeTree (links.foldl visit (gone, ["session-closed"])).1.options (.session t.id) = _
      have trees : (links.foldl visit (gone, ["session-closed"])).1.options.sessions =
          gone.options.sessions := congrArg Prod.snd (keep links (gone, ["session-closed"]))
      change ((links.foldl visit (gone, ["session-closed"])).1.options.sessions.find? (·.1 == t.id)).map
        Prod.snd = _
      rw [trees]
      change ((st.options.sessions.filter (·.1 != s.id)).find? (·.1 == t.id)).map Prod.snd = _
      rw [List.find?_filter]
      have key : (fun p : Nat × Options.Tree => decide ((p.1 != s.id) = true ∧ (p.1 == t.id) = true)) =
          fun p => p.1 == t.id := by
        funext p
        by_cases h : p.1 = t.id <;> simp [h, ne]
      rw [key]
      rfl
    exact ⟨options.global.trans same.global, (fun t h =>
      (noFree t h).trans (same.tree t (List.mem_filter.mp (sessions ▸ h)).1)), clients,
      fun t h => same.ids t (List.mem_filter.mp (sessions ▸ h)).1⟩
  · have opts := detach_sessionOptions_of_multiple st s l pin only
    have effect := detach_sessions_effect st s l pin
    simp only [only, ite_false] at effect
    obtain ⟨next, id, _, sessions⟩ := effect
    refine ⟨(congrArg Prod.fst opts).trans same.global, ?_, clients, ?_⟩
    · intro t member
      have equal : (Sessions.detach st s l pin).1.options.sessions = st.options.sessions := congrArg Prod.snd opts
      have tree : Options.nodeTree (Sessions.detach st s l pin).1.options (.session t.id) =
          Options.nodeTree st.options (.session t.id) := by simp only [Options.nodeTree, equal]
      rcases replaceSession_member_cases (sessions ▸ member) with rfl | ⟨old, _⟩
      · exact tree.trans (id ▸ same.tree s mem)
      · exact tree.trans (same.tree t old)
    · intro t member
      rcases replaceSession_member_cases (sessions ▸ member) with rfl | ⟨old, _⟩
      · exact id ▸ same.ids s mem
      · exact same.ids t old

theorem LiveSessionOptions.killFrom {original : State} (s : Session) (wid : Nat)
    (acc : State × List String) (same : LiveSessionOptions original acc.1) :
    LiveSessionOptions original (killFromSession s wid acc).1 := by
  unfold killFromSession
  induction s.links generalizing acc with
  | nil => exact same
  | cons l ls ih =>
    rw [List.foldl_cons]
    apply ih
    rcases acc with ⟨st, events⟩
    dsimp only
    split
    · exact same
    · cases found : sessionById st s.id with
      | none => exact same
      | some actual => exact same.detach (session_lookup found).1 l (some wid)

theorem LiveSessionOptions.releaseWindow {original st : State} (same : LiveSessionOptions original st)
    (wid : Nat) (pin : Option Nat) : LiveSessionOptions original (Sessions.releaseWindow st wid pin).1 := by
  have opts := releaseWindow_sessionOptions st wid pin
  have trees : (Sessions.releaseWindow st wid pin).1.options.sessions = st.options.sessions :=
    congrArg Prod.snd opts
  refine ⟨(congrArg Prod.fst opts).trans same.global, ?_, ?_, ?_⟩
  · intro s hs
    have member := releaseWindow_sessions st wid pin ▸ hs
    simpa only [Options.nodeTree, trees] using same.tree s member
  · unfold Sessions.releaseWindow
    split <;> exact same.clients
  · intro s hs
    exact same.ids s (releaseWindow_sessions st wid pin ▸ hs)

theorem LiveSessionOptions.killWindow {original st : State} (same : LiveSessionOptions original st)
    (g : Given) (wid : Nat) : LiveSessionOptions original (killWindowId g st wid false).1 := by
  unfold killWindowId
  let visit := fun acc s => killFromSession s wid acc
  have loop (ss : List Session) (acc : State × List String)
      (h : LiveSessionOptions original acc.1) :
      LiveSessionOptions original (ss.foldl visit acc).1 := by
    induction ss generalizing acc with
    | nil => exact h
    | cons s rest ih => exact ih (visit acc s) (h.killFrom s wid acc)
  exact (loop (sessionsLinking st wid) (st, []) same).releaseWindow wid none

theorem LiveSessionOptions.renumberIf {original st : State} (same : LiveSessionOptions original st)
    (g : Given) (id : Nat) : LiveSessionOptions original (Sessions.renumberIf g st id) := by
  unfold Sessions.renumberIf
  split
  · rename_i s found
    split
    · unfold renumber
      dsimp only
      split
      · exact same
      · refine ⟨same.global, ?_, same.clients, ?_⟩
        · intro t ht
          rcases replaceSession_member_cases ht with rfl | ⟨old, _⟩
          · exact same.tree s (session_lookup found).1
          · exact same.tree t old
        · intro t ht
          rcases replaceSession_member_cases ht with rfl | ⟨old, _⟩
          · exact same.ids s (session_lookup found).1
          · exact same.ids t old
    · exact same
  · exact same

theorem renumberIfCollision_project (g : Given) (original st : State) (id : Nat)
    (same : LiveSessionOptions original st) :
    renumberIfCollision g st id =
      (collisionSessionById (st.sessions.map collisionSession) id).any
        (CollisionSession.renumberCollision g original) := by
  rw [collisionSessionById_map]
  unfold renumberIfCollision
  cases found : sessionById st id with
  | none => rfl
  | some s =>
    obtain ⟨mem, sid⟩ := session_lookup found
    have on := same.number (g := g) mem "renumber-windows"
    have base := same.number (g := g) mem "base-index"
    simp only [Option.any_some, Option.map_some, CollisionSession.renumberCollision, collisionSession]
    change (optionNumber g st (.session id) "renumber-windows" != 0 && renumberCollision g st s) = _
    rw [← sid, show optionNumber g st (.session s.id) "renumber-windows" =
      collisionOption g original s.id "renumber-windows" from on, ← collisionLinks_base]
    change (_ && (collisionLinks s).collision (collisionBase g st s.id)) = _
    simp only [collisionBase, base]

theorem CollisionSession.renumberIf_map_from (g : Given) (original st : State) (id : Nat)
    (same : LiveSessionOptions original st) :
    (Sessions.renumberIf g st id).sessions.map collisionSession =
      CollisionSession.renumberIf g original (st.sessions.map collisionSession) id := by
  rw [CollisionSession.renumberIf_map]
  unfold CollisionSession.renumberIf
  rw [collisionSessionById_map]
  cases found : sessionById st id with
  | none => rfl
  | some s =>
    obtain ⟨mem, sid⟩ := session_lookup found
    simp only [← sid, collisionBase, same.number (g := g) mem]

def killWindowFoldCollisionInput (g : Given) (original : State) (wid : Nat) (rekey : Bool) :
    List CollisionSession → List CollisionSession → Bool
  | [], _ => false
  | s :: rest, rows =>
    let remaining := s.killFrom wid rows
    if rekey then
      (collisionSessionById remaining s.id).any (CollisionSession.renumberCollision g original) ||
        killWindowFoldCollisionInput g original wid rekey rest
          (CollisionSession.renumberIf g original remaining s.id)
    else killWindowFoldCollisionInput g original wid rekey rest remaining

theorem killWindowFoldCollision_eq_input (g : Given) (original : State) (wid : Nat) (rekey : Bool)
    (ss : List Session) (acc : State × List String) (same : LiveSessionOptions original acc.1) :
    killWindowFoldCollision g wid rekey ss acc =
      killWindowFoldCollisionInput g original wid rekey (ss.map collisionSession)
        (acc.1.sessions.map collisionSession) := by
  induction ss generalizing acc with
  | nil => rfl
  | cons s rest ih =>
    simp only [List.map_cons, killWindowFoldCollision, killWindowFoldCollisionInput]
    rw [← CollisionSession.killFrom_map]
    have retained := same.killFrom s wid acc
    cases out : killFromSession s wid acc with
    | mk st events =>
      rw [out] at retained
      cases rekey
      · exact ih (st, events) retained
      · have restEq := ih (renumberIf g st s.id, events) (retained.renumberIf g s.id)
        change _ = killWindowFoldCollisionInput g original wid true (rest.map collisionSession)
          ((renumberIf g st s.id).sessions.map collisionSession) at restEq
        rw [CollisionSession.renumberIf_map_from g original st s.id retained] at restEq
        have collision := renumberIfCollision_project g original st s.id retained
        exact (congrArg (fun hit => hit || _) collision).trans (congrArg (fun rest => _ || rest) restEq)

def killWindowIdCollisionInput (g : Given) (st : State) (wid : Nat) (rekey : Bool) : Bool :=
  let rows := st.sessions.map collisionSession
  killWindowFoldCollisionInput g st wid rekey (collisionSessionsLinking rows wid) rows

theorem killWindowIdCollision_eq_input (g : Given) (st : State) (wid : Nat) (rekey : Bool) :
    killWindowIdCollision g st wid rekey = killWindowIdCollisionInput g st wid rekey := by
  rw [killWindowIdCollision, killWindowIdCollisionInput, collisionSessionsLinking_map]
  exact killWindowFoldCollision_eq_input g st wid rekey _ (st, []) (.refl st)

def canKillWindowLinks (original : State) (rows : List CollisionSession) (wid : Nat) : Bool :=
  (collisionSessionsLinking rows wid).all fun s =>
    !s.group.isSome &&
      !(s.slots.links.all (·.window == wid) && original.clients.any (·.session == some s.id))

theorem canKillWindowLinks_eq (original st : State) (wid : Nat) (clients : st.clients = original.clients) :
    (canKill st wid).toOption.isSome =
      canKillWindowLinks original (st.sessions.map collisionSession) wid := by
  unfold canKill canKillWindowLinks
  rw [collisionSessionsLinking_map]
  generalize sessionsLinking st wid = rows
  induction rows with
  | nil => rfl
  | cons s rest ih =>
    rw [List.forIn_cons]
    simp only [List.map_cons, List.all_cons, collisionSession, collisionLinks]
    rw [← clients]
    change _ = (!s.group.isSome &&
      !(s.links.all (·.window == wid) && dispositionNeeded st s) && _)
    rw [clients]
    cases group : s.group.isSome
    · cases disposition : (s.links.all (·.window == wid) && dispositionNeeded st s)
      · simpa only [group, disposition, Bool.false_eq_true, ite_false, Bool.not_false, Bool.true_and,
          bind, Except.bind, pure, Except.pure] using ih
      · simp only [Bool.false_eq_true, ite_false, ite_true, Bool.not_true,
          Bool.not_false, Bool.true_and, Bool.false_and]
        rfl
    · simp only [ite_true, Bool.not_true, Bool.false_and]
      rfl

def killOtherWindowLinks (original : State) (sid wid : Nat) :
    Nat → List CollisionSession → Option (List CollisionSession)
  | 0, rows => some rows
  | fuel + 1, rows =>
    match (collisionSessionById rows sid).bind (fun s => s.slots.links.find? (·.window != wid)) with
    | none => some rows
    | some l =>
      if canKillWindowLinks original rows l.window then
        killOtherWindowLinks original sid wid fuel (killWindowLinks rows l.window)
      else none

def removeProtectedWindowLinks (original : State) (sid wid : Nat) (rows : List CollisionSession) :
    Option (List CollisionSession) :=
  if (collisionSessionById rows sid).any (fun s => (s.slots.links.filter (·.window == wid)).length > 1)
  then if canKillWindowLinks original rows wid then some (killWindowLinks rows wid) else none
  else some rows

def renumberRemainingCollision (g : Given) (st : State) (rows : List CollisionSession) : Bool :=
  rows.any fun s =>
    (collisionSessionById rows s.id).any (CollisionSession.renumberCollision g st)

theorem renumberRemainingCollision_eq (g : Given) (original st : State)
    (same : LiveSessionOptions original st) :
    renumberFoldCollision g st.sessions st =
      renumberRemainingCollision g original (st.sessions.map collisionSession) := by
  rw [renumberFoldCollision_eq_input]
  simp only [renumberFoldCollisionInput, renumberRemainingCollision, List.any_map, Function.comp_def]
  congr 1
  funext s
  exact renumberIfCollision_project g original st s.id same

def killCommandCollision (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd) : Bool :=
  let path : CommandM Bool := do
    let target ← resolve g st inv (flag cmd 't') .window
    if has cmd 'f' && !has cmd 'a' then return false
    if !has cmd 'a' then
      let wid ← require st target.window
      canKill st wid
      return killWindowIdCollision g st wid true
    let s ← resolvedSession st target
    let l ← resolvedLink st s target
    if s.links.length == 1 then return false
    let (st, events) ← killOthers g inv cmd s.id l.window s.links.length st []
    let (st, _) ← removeProtectedLinks g inv cmd s.id l.window st events
    return renumberFoldCollision g st.sessions st
  path.toOption.getD false

theorem killOthers_liveOptions (g : Given) (original st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (sid wid fuel : Nat) (events : List String) (same : LiveSessionOptions original st) :
    Outcomes (killOthers g inv cmd sid wid fuel st events)
      (fun out => LiveSessionOptions original out.1) (fun _ => True) := by
  induction fuel generalizing st events with
  | zero => exact same
  | succ fuel ih =>
    rw [killOthers]
    split
    · refine (outcomes_findSomeM _ (fun l =>
        ((matchesFilter_deferred g st { inv with client := none } (windowScope st _ l) (flag cmd 'f')).mono
          (fun _ h => h) (fun _ _ => trivial)).bind fun b _ => by cases b <;> trivial)).bind fun hit _ => ?_
      cases hit with
      | none => exact same
      | some l =>
        exact ((canKill_outcomes st l.window).mono (fun _ h => h) (fun _ _ => trivial)).bind
          fun _ _ => ih _ _ (same.killWindow g l.window)
    · exact same

theorem removeProtectedLinks_liveOptions (g : Given) (original st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (sid wid : Nat) (events : List String) (same : LiveSessionOptions original st) :
    Outcomes (removeProtectedLinks g inv cmd sid wid st events)
      (fun out => LiveSessionOptions original out.1) (fun _ => True) := by
  unfold removeProtectedLinks
  split
  · exact same
  · refine (outcomes_mapM _ (fun l =>
      (matchesFilter_deferred g st { inv with client := none } (windowScope st _ l) (flag cmd 'f')).mono
        (fun _ h => h) (fun _ _ => trivial))).bind fun matching _ => ?_
    split
    · exact ((canKill_outcomes st wid).mono (fun _ h => h) (fun _ _ => trivial)).bind
        fun _ _ => same.killWindow g wid
    · exact same

theorem killOthers_find_unfiltered (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (s : Session) (rows : List Winlink) (unfiltered : flag cmd 'f' = none) :
    (rows.findSomeM? fun l => do
      let matching ← matchesFilter g st { inv with client := none } (windowScope st s l) (flag cmd 'f')
      return if matching then some l else none) = .ok rows.head? := by
  cases rows <;> simp [List.findSomeM?, matchesFilter, unfiltered, bind, Except.bind, pure, Except.pure]

theorem find_head_filter (rows : List α) (p : α → Bool) :
    (rows.filter p).head? = rows.find? p := by
  induction rows with
  | nil => rfl
  | cons x xs ih =>
    by_cases hit : p x = true <;> simp [hit, ih]

theorem killOthers_links_eq (g : Given) (original st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (sid wid fuel : Nat) (events : List String) (same : LiveSessionOptions original st)
    (unfiltered : flag cmd 'f' = none) :
    (killOthers g inv cmd sid wid fuel st events).toOption.map
      (fun out => out.1.sessions.map collisionSession) =
    killOtherWindowLinks original sid wid fuel (st.sessions.map collisionSession) := by
  induction fuel generalizing st events with
  | zero => rfl
  | succ fuel ih =>
    rw [killOthers, killOtherWindowLinks, collisionSessionById_map]
    cases found : sessionById st sid with
    | none => rfl
    | some s =>
      simp only [Option.map_some, Option.bind, bind, Except.bind]
      have head := killOthers_find_unfiltered g st inv cmd s (s.links.filter (·.window != wid)) unfiltered
      simp only [bind, Except.bind, find_head_filter] at head
      rw [head]
      dsimp only [collisionSession, collisionLinks]
      cases link : s.links.find? (·.window != wid) with
      | none => rfl
      | some l =>
        dsimp only
        rw [← canKillWindowLinks_eq original st l.window same.clients]
        cases check : canKill st l.window with
        | error e => rfl
        | ok _ =>
          simp only [Except.toOption, Option.isSome_some, ite_true]
          rw [← killWindowLinks_map g st l.window]
          exact ih _ _ (same.killWindow g l.window)

theorem removeProtectedLinks_match_unfiltered (g : Given) (st : State) (inv : Invocation)
    (cmd : Parse.Cmd) (s : Session) (rows : List Winlink) (unfiltered : flag cmd 'f' = none) :
    (rows.mapM fun l =>
      matchesFilter g st { inv with client := none } (windowScope st s l) (flag cmd 'f')) =
    .ok (rows.map fun _ => true) := by
  induction rows with
  | nil => rfl
  | cons l rest ih =>
    simp only [List.mapM_cons, matchesFilter, unfiltered, bind, Except.bind, List.map_cons] at ih ⊢
    rw [ih]
    rfl

theorem removeProtectedLinks_links_eq (g : Given) (original st : State) (inv : Invocation)
    (cmd : Parse.Cmd) (sid wid : Nat) (events : List String) (same : LiveSessionOptions original st)
    (unfiltered : flag cmd 'f' = none) :
    (removeProtectedLinks g inv cmd sid wid st events).toOption.map
      (fun out => out.1.sessions.map collisionSession) =
    removeProtectedWindowLinks original sid wid (st.sessions.map collisionSession) := by
  unfold removeProtectedLinks removeProtectedWindowLinks
  rw [collisionSessionById_map]
  cases found : sessionById st sid with
  | none => rfl
  | some s =>
    simp only [removeProtectedLinks_match_unfiltered g st inv cmd s _ unfiltered,
      bind, Except.bind, Option.map_some, Option.any_some]
    let links := s.links.filter (·.window == wid)
    change _ = (if decide (links.length > 1) then
      if canKillWindowLinks original (st.sessions.map collisionSession) wid then
        some (killWindowLinks (st.sessions.map collisionSession) wid) else none
      else some (st.sessions.map collisionSession))
    have filtered : s.links.filter (·.window == wid) = links := rfl
    simp only [filtered]
    by_cases multiple : links.length > 1
    · have nonempty : links ≠ [] := by intro h; simp [h] at multiple
      have matching : (links.map fun _ => true).contains true = true := by
        cases eq : links with
        | nil => exact (nonempty eq).elim
        | cons l rest => rfl
      simp only [multiple, decide_true, matching, Bool.true_and, ite_true]
      rw [← canKillWindowLinks_eq original st wid same.clients]
      cases check : canKill st wid with
      | error e => rfl
      | ok _ =>
        simp only [pure, Except.pure, Except.toOption, Option.map_some, Option.isSome_some, ite_true]
        exact congrArg some (killWindowLinks_map g st wid)
    · have no : decide (links.length > 1) = false := decide_eq_false multiple
      simp only [no, Bool.false_and, Bool.false_eq_true, ite_false]
      rfl

def filteredKillCollision (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (s : Session) (l : Winlink) : Bool :=
  let path : CommandM Bool := do
    let (st, events) ← killOthers g inv cmd s.id l.window s.links.length st []
    let (st, _) ← removeProtectedLinks g inv cmd s.id l.window st events
    return renumberFoldCollision g st.sessions st
  path.toOption.getD false

def killOtherCollisionInput (g : Given) (st : State) (s : Session) (l : Winlink) : Bool :=
  let remaining := do
    let rows ← killOtherWindowLinks st s.id l.window s.links.length (st.sessions.map collisionSession)
    removeProtectedWindowLinks st s.id l.window rows
  remaining.any (renumberRemainingCollision g st)

theorem filteredKillCollision_eq_input (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (s : Session) (l : Winlink) (unfiltered : flag cmd 'f' = none) :
    filteredKillCollision g st inv cmd s l = killOtherCollisionInput g st s l := by
  unfold filteredKillCollision killOtherCollisionInput
  have killed := killOthers_links_eq g st st inv cmd s.id l.window s.links.length []
    (.refl st) unfiltered
  rw [← killed]
  have retained := killOthers_liveOptions g st st inv cmd s.id l.window s.links.length [] (.refl st)
  cases run : killOthers g inv cmd s.id l.window s.links.length st [] with
  | error e => rfl
  | ok out =>
    rcases out with ⟨after, events⟩
    rw [run] at retained
    simp only [bind, Except.bind, Except.toOption, Option.map_some, Option.bind]
    rw [← removeProtectedLinks_links_eq g st after inv cmd s.id l.window events retained unfiltered]
    have more := removeProtectedLinks_liveOptions g st after inv cmd s.id l.window events retained
    cases protect : removeProtectedLinks g inv cmd s.id l.window after events with
    | error e => rfl
    | ok out =>
      rcases out with ⟨last, emitted⟩
      rw [protect] at more
      exact renumberRemainingCollision_eq g st last more

def filteredKillRenumberInput (g : Given) (st : State) : Bool :=
  st.sessions.any fun s => collisionOption g st s.id "renumber-windows" != 0

theorem renumberRemainingCollision_of_filteredKillRenumberInput_false (g : Given) (original st : State)
    (same : LiveSessionOptions original st) (off : filteredKillRenumberInput g original = false) :
    renumberFoldCollision g st.sessions st = false := by
  rw [renumberFoldCollision_eq_input]
  apply List.any_eq_false.mpr
  intro row _
  apply Bool.eq_false_iff.mp
  unfold renumberIfCollision
  cases found : sessionById st row.id with
  | none => rfl
  | some s =>
    obtain ⟨mem, id⟩ := session_lookup found
    obtain ⟨old, oldMem, oldId⟩ := List.mem_map.mp (same.ids s mem)
    have disabled := List.any_eq_false.mp off old oldMem
    change Option.any (fun s =>
      (optionNumber g st (.session row.id) "renumber-windows" != 0) && renumberCollision g st s)
      (some s) = false
    rw [← id, show optionNumber g st (.session s.id) "renumber-windows" =
      collisionOption g original s.id "renumber-windows" from same.number mem _, ← oldId]
    simp only [disabled, Option.any_some, Bool.false_and]

theorem filteredKillCollision_of_input_false (g : Given) (st : State) (inv : Invocation)
    (cmd : Parse.Cmd) (s : Session) (l : Winlink)
    (off : filteredKillRenumberInput g st = false) :
    filteredKillCollision g st inv cmd s l = false := by
  unfold filteredKillCollision
  have first := killOthers_liveOptions g st st inv cmd s.id l.window s.links.length []
    (.refl st)
  cases run : killOthers g inv cmd s.id l.window s.links.length st [] with
  | error e => rfl
  | ok out =>
    rcases out with ⟨after, events⟩
    rw [run] at first
    simp only [bind, Except.bind]
    have second := removeProtectedLinks_liveOptions g st after inv cmd s.id l.window events first
    cases checked : removeProtectedLinks g inv cmd s.id l.window after events with
    | error e => rfl
    | ok out =>
      rcases out with ⟨last, emitted⟩
      rw [checked] at second
      exact renumberRemainingCollision_of_filteredKillRenumberInput_false g st last second off

theorem filteredKillCollision_guard (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (s : Session) (l : Winlink) :
    (filteredKillRenumberInput g st && filteredKillCollision g st inv cmd s l) =
      filteredKillCollision g st inv cmd s l := by
  cases guard : filteredKillRenumberInput g st
  · exact (filteredKillCollision_of_input_false g st inv cmd s l guard).symm
  · rfl

def killCommandCollisionInput (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd) : Bool :=
  let path : CommandM Bool := do
    let target ← resolve g st inv (flag cmd 't') .window
    if has cmd 'f' && !has cmd 'a' then return false
    if !has cmd 'a' then
      let wid ← require st target.window
      return canKillWindowLinks st (st.sessions.map collisionSession) wid &&
        killWindowIdCollisionInput g st wid true
    let s ← resolvedSession st target
    let l ← resolvedLink st s target
    if s.links.length == 1 then return false
    if (flag cmd 'f').isSome then
      return filteredKillRenumberInput g st && filteredKillCollision g st inv cmd s l
    return killOtherCollisionInput g st s l
  path.toOption.getD false

theorem killCommandCollision_eq_input (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd) :
    killCommandCollision g st inv cmd = killCommandCollisionInput g st inv cmd := by
  unfold killCommandCollision killCommandCollisionInput
  cases target : resolve g st inv (flag cmd 't') .window with
  | error e => rfl
  | ok t =>
    simp only [bind, Except.bind]
    by_cases invalid : (has cmd 'f' && !has cmd 'a') = true
    · simp only [invalid, ite_true]
    · simp only [invalid, Bool.false_eq_true, ite_false]
      cases all : has cmd 'a'
      · simp only [Bool.not_false, ite_true]
        cases found : require st t.window with
        | error e => rfl
        | ok wid =>
          dsimp only
          rw [← canKillWindowLinks_eq st st wid rfl, ← killWindowIdCollision_eq_input]
          cases result : canKill st wid <;> rfl
      · simp only [Bool.not_true, Bool.false_eq_true, ite_false]
        cases found : resolvedSession st t with
        | error e => rfl
        | ok s =>
          dsimp only
          cases link : resolvedLink st s t with
          | error e => rfl
          | ok l =>
            dsimp only
            by_cases single : (s.links.length == 1) = true
            · simp only [single, ite_true]
            · simp only [single, Bool.false_eq_true, ite_false]
              cases filter : flag cmd 'f' with
              | some value => exact (filteredKillCollision_guard g st inv cmd s l).symm
              | none => exact filteredKillCollision_eq_input g st inv cmd s l filter

theorem killWindow_preserved (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (wf : WellFormed st) (safe : killCommandCollision g st inv cmd = false) :
    Preserved st cmd (killWindow g st inv cmd) := by
  unfold killWindow
  apply recalculateSizes_preserved
  unfold killWindowRaw
  apply finish_atomic wf
  refine ((resolve_outcomes ..).mono (fun _ h => h) (fun _ h => Or.inl h)).bind_eq fun target ht _ => ?_
  by_cases badFilter : (has cmd 'f' && !has cmd 'a') = true
  · simp only [badFilter, ite_true]
    exact Or.inl (Or.inl ⟨_, _, rfl⟩)
  · simp only [badFilter]
    by_cases killOne : (!has cmd 'a') = true
    · simp only [killOne, ite_true]
      refine ((require_outcomes st target.window).mono (fun _ h => h)
        (fun _ h => Or.inl h)).bind_eq fun wid hw _ => ?_
      refine ((canKill_outcomes st wid).mono (fun _ h => h)
        (fun _ h => Or.inr h)).bind_eq fun a canKillEq free => ?_
      have noFilter : has cmd 'f' = false := by
        cases eq : has cmd 'f'
        · rfl
        · exact (badFilter (by simp [eq, killOne])).elim
      have safeOne : killWindowIdCollision g st wid true = false := by
        simpa only [killCommandCollision, ht, noFilter, Bool.false_and, Bool.false_eq_true, killOne,
          ite_false, ite_true, hw, canKillEq, bind, Except.bind, pure, Except.pure, Except.toOption,
          Option.getD_some] using safe
      exact ⟨rfl, killWindowId_wf g st wid true wf free safeOne⟩
    · simp only [killOne]
      refine ((resolvedSession_outcomes st target).mono (fun _ h => h)
        (fun _ h => Or.inl h)).bind_eq fun s hs _ => ?_
      refine ((resolvedLink_outcomes st s target).mono (fun _ h => h)
        (fun _ h => Or.inl h)).bind_eq fun l hl _ => ?_
      by_cases only : (s.links.length == 1) = true
      · simp only [only, ite_true]
        exact ⟨rfl, wf⟩
      · simp only [only]
        refine ((killOthers_wf g inv cmd s.id l.window s.links.length st [] wf).mono
          (fun _ h => h) (fun _ h => Or.inr h)).bind_eq fun (mid, events) midEq midWf => ?_
        let k := fun a : State × List String =>
          (pure (ok (a.1.sessions.foldl (fun state s => renumberIf g state s.id) a.1) a.2) : CommandM Step)
        change Outcomes (protectedContinuation g inv cmd s.id l.window mid events k) _ _
        rw [removeProtectedLinks_bind]
        refine ((removeProtectedLinks_wf g inv cmd s.id l.window mid events midWf).mono
          (fun _ h => h) (fun _ h => Or.inr h)).bind_eq fun (after, emitted) afterEq afterWf => ?_
        have restSafe : renumberFoldCollision g after.sessions after = false := by
          simpa only [killCommandCollision, ht, badFilter, killOne, only, ite_false, hs, hl, midEq,
            afterEq, Bool.and_false, Bool.false_eq_true, bind, Except.bind, pure, Except.pure, Except.toOption, Option.getD_some] using safe
        exact ⟨rfl, renumberFold_wf g after.sessions after afterWf restSafe⟩

end Tmuxspec.Server.Sessions
