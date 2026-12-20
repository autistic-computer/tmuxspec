import Tmuxspec.Server.QueueInvariant

namespace Tmuxspec.Server.Queue

open Parse (bytes)

def mkWaitCmd (flags : List Char) (name : Bytes) : Command :=
  { argv := bytes "wait-for" :: flags.map (fun c => [45, Parse.Args.ascii c]) ++ [name]
    group := 0
    line := 0
    flags := flags.map (fun c => (Parse.Args.ascii c, { count := 1, values := [], missingFirst := false }))
    args := [.text name] }

theorem mkWaitCmd_name (flags : List Char) (name : Bytes) :
    (mkWaitCmd flags name).name = bytes "wait-for" := rfl

theorem mkWaitCmd_nameStr (flags : List Char) (name : Bytes) :
    String.fromUTF8! ⟨(mkWaitCmd flags name).name.toArray⟩ = "wait-for" := by
  have h : String.fromUTF8! ⟨(bytes "wait-for").toArray⟩ = "wait-for" := by decide +kernel
  exact h

theorem mkWaitCmd_arg (flags : List Char) (name : Bytes) :
    ((mkWaitCmd flags name).args.head?.map valueText |>.getD []) = name := rfl

theorem mkWaitCmd_flag_none (flags : List Char) (name : Bytes) (ch : Char) :
    (mkWaitCmd flags name).flag ch = none := by
  unfold Command.flag mkWaitCmd
  dsimp only
  induction flags with
  | nil => rfl
  | cons f fs ih =>
    simp only [List.map_cons, List.find?_cons]
    split
    · rfl
    · exact ih

theorem mkWaitCmd_has (flags : List Char) (name : Bytes) (ch : Char) :
    (mkWaitCmd flags name).has ch = flags.any (fun f => Parse.Args.ascii f == Parse.Args.ascii ch) := by
  unfold Command.has mkWaitCmd
  dsimp only
  rw [List.any_map]
  rfl

theorem get_filter_ne_none (l : List (Bytes × Channel)) (name : Bytes) :
    get (l.filter (·.1 != name)) name = none := by
  induction l with
  | nil => rfl
  | cons pair rest ih =>
    simp only [List.filter_cons]
    by_cases hEq : pair.1 = name
    · have hB : (pair.1 != name) = false := by simp [hEq]
      simp only [hB, Bool.false_eq_true, ↓reduceIte]
      exact ih
    · have hB : (pair.1 != name) = true := by simp [hEq]
      have hEqB : (pair.1 == name) = false := by simp [hEq]
      simp only [hB, ↓reduceIte, get, List.find?_cons, hEqB]
      exact ih

theorem wait_lock_free_locks (st : State) (q : QueueData) (prep : Prepared) (name : Bytes)
    (cmd : ChannelCommand prep.command name)
    (noSignal : prep.command.has 'S' = false)
    (lock : prep.command.has 'L' = true)
    (hasClient : prep.client.isSome = true)
    (free : ∀ ch, get q.channels name = some ch → ch.locked = false) :
    let ch' : Channel := { (get q.channels name).getD {} with locked := true }
    waitFor st q prep = .ok (setChannel q name (some ch'), .normal) ∧
    get (setChannel q name (some ch')).channels name = some ch' ∧
    ch'.locked = true := by
  have hUnl : ((get q.channels name).getD {}).locked = false := by
    cases hG : get q.channels name with
    | none => rfl
    | some ch => exact free ch hG
  refine ⟨?_, ?_, rfl⟩
  · simp [waitFor, cmd.channel, cmd.noList, cmd.noNamed, noSignal, lock, channelStep,
      hasClient, hUnl, continueItems, pure, Except.pure]
  · simp [setChannel, get_put_same]

theorem wait_lock_clientless_errors (st : State) (q : QueueData) (prep : Prepared) (name : Bytes)
    (cmd : ChannelCommand prep.command name)
    (noSignal : prep.command.has 'S' = false)
    (lock : prep.command.has 'L' = true)
    (noClient : prep.client = none) :
    waitFor st q prep =
      .ok (error st (setChannel q name (get q.channels name)) none (some prep.command) (bytes "not able to lock"), .error) := by
  simp [waitFor, cmd.channel, cmd.noList, cmd.noNamed, noSignal, lock, noClient, channelStep,
    continueItems, pure, Except.pure]

theorem wait_lock_held_blocks (st : State) (q : QueueData) (prep : Prepared) (name : Bytes)
    (cmd : ChannelCommand prep.command name)
    (noSignal : prep.command.has 'S' = false)
    (lock : prep.command.has 'L' = true)
    (hasClient : prep.client.isSome = true)
    (ch : Channel) (lookup : get q.channels name = some ch) (held : ch.locked = true) :
    let ch' : Channel := { ch with lockers := ch.lockers ++ [prep.parent.id] }
    waitFor st q prep = .ok (setChannel q name (some ch'), .wait) ∧
    get (setChannel q name (some ch')).channels name = some ch' ∧
    ch'.locked = true ∧ ch'.lockers = ch.lockers ++ [prep.parent.id] := by
  refine ⟨?_, ?_, held, rfl⟩
  · simp [waitFor, cmd.channel, cmd.noList, cmd.noNamed, noSignal, lock, lookup, channelStep,
      hasClient, held, continueItems, pure, Except.pure]
  · simp [setChannel, get_put_same]

theorem wait_unlock_handoff (st : State) (q : QueueData) (prep : Prepared) (name : Bytes)
    (cmd : ChannelCommand prep.command name)
    (noSignal : prep.command.has 'S' = false)
    (noLock : prep.command.has 'L' = false)
    (unlock : prep.command.has 'U' = true)
    (ch : Channel) (lookup : get q.channels name = some ch) (held : ch.locked = true)
    (first : Nat) (rest : List Nat) (waiting : ch.lockers = first :: rest) :
    let ch' : Channel := { ch with lockers := rest }
    let data := continueItems (setChannel q name (some ch')) [first]
    waitFor st q prep = .ok (data, .normal) ∧
    get data.channels name = some ch' ∧
    ch'.locked = true ∧
    data.wakeOrder = q.wakeOrder ++ [first] := by
  refine ⟨?_, ?_, held, rfl⟩
  · simp [waitFor, cmd.channel, cmd.noList, cmd.noNamed, noSignal, noLock, unlock, lookup,
      channelStep, held, waiting, pure, Except.pure]
  · simp [continueItems, changePhase, setChannel, get_put_same]

theorem wait_unlock_free (st : State) (q : QueueData) (prep : Prepared) (name : Bytes)
    (cmd : ChannelCommand prep.command name)
    (noSignal : prep.command.has 'S' = false)
    (noLock : prep.command.has 'L' = false)
    (unlock : prep.command.has 'U' = true)
    (ch : Channel) (lookup : get q.channels name = some ch) (held : ch.locked = true)
    (empty : ch.lockers = []) :
    let ch' := removeWoken { ch with locked := false }
    let data := setChannel q name ch'
    waitFor st q prep = .ok (data, .normal) ∧
    (get data.channels name).all (fun c => !c.locked) = true ∧
    data.wakeOrder = q.wakeOrder := by
  have hAll : (get (setChannel q name (removeWoken { ch with locked := false })).channels name).all
      (fun c => !c.locked) = true := by
    unfold removeWoken setChannel
    by_cases hR : removable { ch with locked := false } = true
    · simp [hR, get_filter_ne_none]
    · simp [hR, get_put_same]
  refine ⟨?_, hAll, by simp [setChannel]⟩
  simp [waitFor, cmd.channel, cmd.noList, cmd.noNamed, noSignal, noLock, unlock, lookup,
    channelStep, held, empty, continueItems, pure, Except.pure]

theorem wait_unlock_not_locked_errors (st : State) (q : QueueData) (prep : Prepared) (name : Bytes)
    (cmd : ChannelCommand prep.command name)
    (noSignal : prep.command.has 'S' = false)
    (noLock : prep.command.has 'L' = false)
    (unlock : prep.command.has 'U' = true)
    (unlocked : ∀ ch, get q.channels name = some ch → ch.locked = false) :
    let msg := bytes "channel " ++ name ++ bytes " not locked"
    waitFor st q prep = .ok (error st (setChannel q name (get q.channels name)) prep.client (some prep.command) msg, .error) := by
  have hUnl : ((get q.channels name).getD {}).locked = false := by
    cases hG : get q.channels name with
    | none => rfl
    | some ch => exact unlocked ch hG
  simp [waitFor, cmd.channel, cmd.noList, cmd.noNamed, noSignal, noLock, unlock, channelStep,
    hUnl, continueItems, pure, Except.pure]

theorem wait_event_beats_L_U_S (p : Params) (st : State) (q : QueueData) (prep : Prepared)
    (isWait : String.fromUTF8! ⟨prep.command.name.toArray⟩ = "wait-for")
    (hasE : prep.command.has 'E' = true) :
    plan p st q prep = (waitForEvent st q prep).map (fun pair => Plan.complete pair.1 pair.2) ∧
    (∀ data disp, waitForEvent st q prep = .ok (data, disp) → data.channels = q.channels) := by
  refine ⟨?_, ?_⟩
  · unfold plan
    change (match String.fromUTF8! ⟨prep.command.name.toArray⟩ with
      | "if-shell" => _
      | "run-shell" => _
      | "source-file" => _
      | "wait-for" => Except.map (fun (pair : QueueData × Disposition) => Plan.complete pair.1 pair.2)
          (if prep.command.has 'E' then waitForEvent st q prep
            else waitFor st q prep (contextAt q prep.parent.context).commandLine)
      | "set-hook" => _
      | "show-hooks" => _
      | "confirm-before" | "command-prompt" => _
      | _ => _) = _
    rw [isWait]
    simp [hasE]
  · intro data disp hW
    unfold waitForEvent at hW
    dsimp only at hW
    split at hW
    · simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hW
      obtain ⟨rfl, _⟩ := hW
      exact (error_structSame st q prep.client (some prep.command) _).channels
    · split at hW
      · simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hW
        obtain ⟨rfl, _⟩ := hW
        exact (foldl_structSame _ _ q (fun d w => print_structSame st d prep.client _)).channels
      · cases hFl : prep.command.flag 'w' with
        | some cl =>
          simp only [hFl] at hW
          cases hF : (q.eventWaiters.filter (·.name == (prep.command.args.head?.map valueText |>.getD []))).find?
              (fun w => waiterMatches st q w.item cl) with
          | none =>
            simp only [hF, Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hW
            obtain ⟨rfl, _⟩ := hW
            exact (error_structSame st q prep.client (some prep.command) _).channels
          | some w =>
            simp only [hF, Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hW
            obtain ⟨rfl, _⟩ := hW
            rfl
        | none =>
          simp only [hFl] at hW
          split at hW
          · simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hW
            obtain ⟨rfl, _⟩ := hW
            exact (error_structSame st q prep.client (some prep.command) _).channels
          · simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hW
            obtain ⟨rfl, _⟩ := hW
            rfl

theorem wait_event_flag_precedence_waits (p : Params) (st : State) (q : QueueData) (prep : Prepared)
    (name : Bytes) (flags : List Char)
    (hCmd : prep.command = mkWaitCmd ('E' :: flags) name)
    (hNoList : ∀ f ∈ flags, Parse.Args.ascii f ≠ Parse.Args.ascii 'l')
    (hValid : Options.isUser name = true)
    (hClient : prep.client.isSome = true) :
    let waiter : EventWaiter := ⟨prep.parent.id, name, none, prep.command.has 'v', none⟩
    plan p st q prep = .ok (.complete { q with eventWaiters := q.eventWaiters ++ [waiter] } .wait) := by
  have hE : prep.command.has 'E' = true := by rw [hCmd, mkWaitCmd_has]; simp
  have hName : String.fromUTF8! ⟨prep.command.name.toArray⟩ = "wait-for" := by
    rw [hCmd]; exact mkWaitCmd_nameStr _ _
  rw [(wait_event_beats_L_U_S p st q prep hName hE).1]
  have hNoL : prep.command.has 'l' = false := by
    rw [hCmd, mkWaitCmd_has]
    have hEL : (Parse.Args.ascii 'E' == Parse.Args.ascii 'l') = false := rfl
    simp only [List.any_cons, hEL, Bool.false_or]
    have hAny : ∀ (fs : List Char), (∀ f ∈ fs, Parse.Args.ascii f ≠ Parse.Args.ascii 'l') →
        fs.any (fun f => Parse.Args.ascii f == Parse.Args.ascii 'l') = false := by
      intro fs hF
      induction fs with
      | nil => rfl
      | cons f rest ih =>
        have hNe : (Parse.Args.ascii f == Parse.Args.ascii 'l') = false := by
          simp [hF f (List.mem_cons_self ..)]
        simp [List.any_cons, hNe, ih (fun x hx => hF x (List.mem_cons_of_mem _ hx))]
    exact hAny flags hNoList
  have hArg : (prep.command.args.head?.map valueText |>.getD []) = name := by rw [hCmd]; rfl
  have hNoW : prep.command.flag 'w' = none := by rw [hCmd]; exact mkWaitCmd_flag_none _ _ _
  have hNoF : prep.command.flag 'F' = none := by rw [hCmd]; exact mkWaitCmd_flag_none _ _ _
  have hNotNone : prep.client.isNone = false := by cases h : prep.client <;> simp_all
  unfold waitForEvent
  simp [hArg, hValid, hNoL, hNoW, hNoF, hNotNone, pure, Except.pure, Except.map]

theorem waitFor_fire_step (p : Params) (st : State) (q : QueueData) (cid : Nat) (cl : Client)
    (item : Item) (flags : List Char) (name : Bytes) (data : QueueData) (disp : Disposition)
    (hMeta : p.metadata (bytes "wait-for") = {})
    (hClAt : clientAt st (some cid) = some cl)
    (hItemCl : item.client = some cid)
    (hFresh : item.phase = .fresh)
    (hBody : item.body = .command (mkWaitCmd flags name))
    (hNoE : (mkWaitCmd flags name).has 'E' = false)
    (hNotErr : disp ≠ .error)
    (hWait : ∀ prep : Prepared,
      prep.client = some cid → prep.parent = item → prep.command = mkWaitCmd flags name →
      waitFor st (guard p st (numbered q) (some cid) "begin" (contextAt (numbered q) item.context).control) prep =
        .ok (data, disp)) :
    let qEnd := guard p st data (some cid) "end" (contextAt data item.context).control
    fireItem p st q (some cid) item = .ok ⟨st, match disp with
      | .wait => changePhase qEnd item.id .waiting
      | .normal => setItems qEnd (some cid) ((items qEnd (some cid)).drop 1)
      | .error => setItems qEnd (some cid) (prune 0 ((items qEnd (some cid)).drop 1))⟩ := by
  let qNum := numbered q
  let qBegin := guard p st qNum (some cid) "begin" (contextAt qNum item.context).control
  have hFireCmd : fireCommand p st qNum (some cid) item (mkWaitCmd flags name) =
      .ok ⟨st, match disp with
        | .wait => changePhase (guard p st data (some cid) "end" (contextAt data item.context).control) item.id .waiting
        | .normal => setItems (guard p st data (some cid) "end" (contextAt data item.context).control) (some cid) ((items (guard p st data (some cid) "end" (contextAt data item.context).control) (some cid)).drop 1)
        | .error => setItems (guard p st data (some cid) "end" (contextAt data item.context).control) (some cid) (prune 0 ((items (guard p st data (some cid) "end" (contextAt data item.context).control) (some cid)).drop 1))⟩ := by
    unfold fireCommand
    dsimp only
    have hQBEq : guard p st qNum item.client "begin" (contextAt qNum item.context).control = qBegin := by
      simp only [qBegin, hItemCl]
    have hNameEq : (mkWaitCmd flags name).name = bytes "wait-for" := rfl
    have hInvCl : (invocationFor p st qBegin item).client = some cid := by
      unfold invocationFor
      simp only [hItemCl]
      split <;> rfl
    let tc := Find.findClient (toFind p.given st) ⟨some cid, (invocationFor p st qBegin item).current⟩ none
    let targ := (Find.fromClient (toFind p.given st) tc {}).getD {}
    let prep0 : Prepared := ⟨some cid, tc, targ, item, mkWaitCmd flags name⟩
    have hPrep : prepare p st qBegin item (mkWaitCmd flags name) {} =
        .ok (qBegin, prep0, invocationFor p st qBegin item, false) := by
      unfold prepare
      dsimp only [targetFor]
      simp [hInvCl, tc, targ, prep0, Pure.pure, Except.pure, Bind.bind, Except.bind]
    rw [hQBEq, hNameEq, hMeta, hPrep]
    simp only [Except.bind, Bool.false_eq_true, ↓reduceIte]
    have hWait0 : waitFor st qBegin prep0 = .ok (data, disp) := hWait prep0 rfl rfl rfl
    have hWaitCli := waitFor_commandLine_of_nonerror hWait0 hNotErr
      (contextAt qBegin prep0.parent.context).commandLine
    have hPlan : plan p st qBegin prep0 = .ok (.complete data disp) := by
      unfold plan
      change (match String.fromUTF8! ⟨(mkWaitCmd flags name).name.toArray⟩ with
        | "if-shell" => _
        | "run-shell" => _
        | "source-file" => _
        | "wait-for" => Except.map (fun (pair : QueueData × Disposition) => Plan.complete pair.1 pair.2)
            (if (mkWaitCmd flags name).has 'E' then waitForEvent st qBegin prep0
              else waitFor st qBegin prep0 (contextAt qBegin prep0.parent.context).commandLine)
        | "set-hook" => _
        | "show-hooks" => _
        | "confirm-before" | "command-prompt" => _
        | _ => _) = _
      rw [mkWaitCmd_nameStr flags name]
      simp [hNoE, hWaitCli, Except.map]
    rw [hPlan]
    simp only [Except.bind, enact]
    have hApp : applyHooks p st data prep0 {} disp = .ok data := by
      cases disp with
      | error => exact (hNotErr rfl).elim
      | normal =>
        unfold applyHooks
        have hNE : (Disposition.normal == Disposition.error) = false := rfl
        simp [hNE]
      | wait =>
        unfold applyHooks
        have hNE : (Disposition.wait == Disposition.error) = false := rfl
        simp [hNE]
    have hDispNE : (disp == .error) = false := by cases disp <;> simp_all
    unfold finish
    simp only [Bind.bind, Except.bind, hApp, Pure.pure, Except.pure, Except.map, prep0, hItemCl, hDispNE,
      Bool.false_eq_true, ↓reduceIte]
    cases disp <;> rfl
  unfold fireItem
  simp only [hFresh, hBody]
  have hNotDead : (item.client.isSome && (clientAt st item.client).isNone) = false := by
    simp [hItemCl, hClAt]
  simp only [hNotDead, Bool.false_eq_true, ↓reduceIte]
  exact hFireCmd

theorem phase_ne_waiting :
    (Phase.fresh != Phase.waiting) = true ∧
    (Phase.waiting != Phase.waiting) = false ∧
    (Phase.continued != Phase.waiting) = true := ⟨rfl, rfl, rfl⟩

theorem mkWaitCmd_flags_wait (name : Bytes) :
    (mkWaitCmd [] name).has 'E' = false ∧ (mkWaitCmd [] name).has 'l' = false ∧
    (mkWaitCmd [] name).has 'S' = false ∧ (mkWaitCmd [] name).has 'L' = false ∧
    (mkWaitCmd [] name).has 'U' = false := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem mkWaitCmd_flags_signal (name : Bytes) :
    (mkWaitCmd ['S'] name).has 'E' = false ∧ (mkWaitCmd ['S'] name).has 'l' = false ∧
    (mkWaitCmd ['S'] name).has 'S' = true ∧ (mkWaitCmd ['S'] name).has 'L' = false ∧
    (mkWaitCmd ['S'] name).has 'U' = false := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem mkWaitCmd_flags_lock (name : Bytes) :
    (mkWaitCmd ['L'] name).has 'E' = false ∧ (mkWaitCmd ['L'] name).has 'l' = false ∧
    (mkWaitCmd ['L'] name).has 'S' = false ∧ (mkWaitCmd ['L'] name).has 'L' = true ∧
    (mkWaitCmd ['L'] name).has 'U' = false := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem mkWaitCmd_flags_unlock (name : Bytes) :
    (mkWaitCmd ['U'] name).has 'E' = false ∧ (mkWaitCmd ['U'] name).has 'l' = false ∧
    (mkWaitCmd ['U'] name).has 'S' = false ∧ (mkWaitCmd ['U'] name).has 'L' = false ∧
    (mkWaitCmd ['U'] name).has 'U' = true := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem wait_for_scan_order_followups (p : Params) (q middle final : QState)
    (w0 w1 sig : Item) (followups0 followups1 : List Item) (sigCmd : Command)
    (sigPrep : Prepared) (name : Bytes) (ch : Channel) (n steps0 steps1 : Nat)
    (outs0 outs1 : List Output)
    (clients : q.state.clients.length = 3)
    (queues : q.queue.queues = [(some 0, w0 :: followups0), (some 1, w1 :: followups1), (some 2, [sig])])
    (jobs : q.queue.jobs = [])
    (waiting0 : w0.phase = .waiting) (waiting1 : w1.phase = .waiting)
    (signalId : ∀ item ∈ (w0 :: followups0) ++ (w1 :: followups1), item.id ≠ sig.id)
    (lookup : get q.queue.channels name = some ch)
    (waitersOrder : ch.waiters = [w1.id, w0.id])
    (sigReady : ReadyCommand p q (some 2) sig sigCmd sigPrep)
    (sigClient : sig.client = some 2)
    (waitCmd : ChannelCommand sigPrep.command name)
    (signal : sigPrep.command.has 'S' = true)
    (quiet : (p.metadata sigCmd.name).afterHook = false)
    (fuel : p.fuel = n + 5 + steps0 + steps1) :
    let res : ChannelResult := ⟨removeWoken { ch with waiters := [] }, ch.waiters, .normal, none⟩
    let after : QState := ⟨q.state, queueAfter p q.state (waitData (begun p q sig) name res) (some 2) sigPrep .normal⟩
    let wake := fun item : Item => if ch.waiters.contains item.id then { item with phase := .continued } else item
    FollowupChain p 0 ⟨q.state, setItems after.queue (some 0) (followups0.map wake)⟩ middle steps0 outs0 →
    FollowupChain p 1 ⟨middle.state, setItems middle.queue (some 1) (followups1.map wake)⟩ final steps1 outs1 →
    run p q = stopped final ∧
      final.queue.output = q.queue.output ++ waitGuardOutput p q.state q.queue 2 sig ++ outs0 ++ outs1 ∧
      (signalDrainOrder q.state.clients.length (some 2)).filter (fun cid =>
        (items q.queue (some cid)).head?.any (fun it => it.phase == .waiting && ch.waiters.contains it.id)) = [0, 1] ∧
      ∀ k, (items final.queue k).head?.all (·.phase == .waiting) = true := by
  dsimp only
  intro follow0 follow1
  let res : ChannelResult := ⟨removeWoken { ch with waiters := [] }, ch.waiters, .normal, none⟩
  let data := waitData (begun p q sig) name res
  let after : QState := ⟨q.state, queueAfter p q.state data (some 2) sigPrep .normal⟩
  let wake := fun item : Item => if ch.waiters.contains item.id then { item with phase := .continued } else item
  have afterItems (key : Option Nat) (other : key ≠ some 2) :
      items after.queue key = (items q.queue key).map wake := by
    have guarded := (guard_work p q.state data sigPrep.parent.client "end"
      (contextAt data sigPrep.parent.context).control).queues
    have same : (setChannel (begun p q sig) name res.channel).queues = q.queue.queues :=
      (begun_work p q sig).queues
    change (get after.queue.queues key).getD [] = _
    simp only [after, queueAfter, show (Disposition.normal == .error) = false from rfl,
      Bool.false_eq_true, ↓reduceIte, setItems, get_put_diff _ _ _ _ other.symm, guarded]
    change items data key = _
    unfold data waitData
    rw [items_continueItems]
    simp [items, same, res, wake]
  have after0 : items after.queue (some 0) = { w0 with phase := .continued } :: followups0.map wake := by
    rw [afterItems _ (by decide)]
    simp [items, queues, get, wake, waitersOrder]
  have after1 : items middle.queue (some 1) = { w1 with phase := .continued } :: followups1.map wake := by
    rw [FollowupChain.other_woken_items (q := after) (cid := 0) follow0 (some 1) (by decide),
      afterItems _ (by decide)]
    simp [items, queues, get, wake, waitersOrder]
  have split : scanSplitAfter q.state.clients.length (some 2) = ([none, some 0, some 1], []) := by
    rw [clients]; decide +kernel
  have chain : WaiterChain p [none, some 0, some 1] after final (steps0 + 1 + (steps1 + 1))
      (outs0 ++ (outs1 ++ [])) [0, 1] :=
    .skip (by rw [afterItems _ (by decide)]; simp [items, queues, get])
      (.wakeMany after0 follow0 (.wakeMany after1 follow1 (.nil final)))
  have idle (k : Option Nat) (other : k ≠ some 2) :
      (items q.queue k).head?.all (·.phase == .waiting) = true := by
    cases k with
    | none => simp [items, queues, get]
    | some cid =>
      match cid with
      | 0 => simp [items, queues, get, waiting0]
      | 1 => simp [items, queues, get, waiting1]
      | 2 => exact (other rfl).elim
      | cid + 3 => simp [items, queues, get]
  have inScan (k : Option Nat) (absent : k ∉ (startScan q.state).keys) : items q.queue k = [] := by
    rw [startScan_keys_eq_range, clients] at absent
    cases k with
    | none => exact (absent (by decide)).elim
    | some cid =>
      match cid with
      | 0 => exact (absent (by decide)).elim
      | 1 => exact (absent (by decide)).elim
      | 2 => exact (absent (by decide)).elim
      | cid + 3 => simp [items, queues, get]
  have unique (e : Option Nat × List Item) (member : e ∈ q.queue.queues) (other : e.1 ≠ some 2)
      (item : Item) (present : item ∈ e.2) : item.id ≠ sig.id := by
    simp only [queues, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · exact signalId item (List.mem_append_left _ present)
    · exact signalId item (List.mem_append_right _ present)
    · exact (other rfl).elim
  obtain ⟨ran, output, order, idleFinal⟩ :=
    wait_for_signal_order p q (some 2) sig sigCmd sigPrep name ch after final
      0 (steps0 + 1 + (steps1 + 1)) n [] (outs0 ++ (outs1 ++ [])) [] [0, 1]
      (Or.inr ⟨2, by omega, rfl⟩) (by simp [items, queues, get])
      (by simp [queues]) unique idle inScan jobs lookup (by simp [waitersOrder])
      sigReady sigClient waitCmd signal quiet (by omega)
      (by rw [split]; exact .nil after) rfl (by rw [split]; exact chain)
  exact ⟨ran, by simpa [sigGuardOutput, List.append_assoc] using output, order.symm, idleFinal⟩

theorem wait_for_fifo_two_waiters (p : Params) (st : State) (c1 c2 c3 : Client)
    (name : Bytes) (w1 w2 sig : Item) (q : QueueData)
    (hMeta : p.metadata (bytes "wait-for") = {})
    (hClients : st.clients = [c1, c2, c3])
    (hIdNe12 : w1.id ≠ w2.id) (hIdNe13 : w1.id ≠ sig.id) (hIdNe23 : w2.id ≠ sig.id)
    (hQueues : q.queues = [(some 0, [w1]), (some 1, [w2]), (some 2, [sig])])
    (hJobs : q.jobs = [])
    (hNoCh : get q.channels name = none)
    (hW1 : w1.client = some 0 ∧ w1.phase = .fresh ∧ w1.body = .command (mkWaitCmd [] name))
    (hW2 : w2.client = some 1 ∧ w2.phase = .fresh ∧ w2.body = .command (mkWaitCmd [] name))
    (hSig : sig.client = some 2 ∧ sig.phase = .fresh ∧ sig.body = .command (mkWaitCmd ['S'] name))
    (hFuel : p.fuel = f + 7) :
    ∃ final : QState,
      run p ⟨st, q⟩ = .done final ∧
      final.queue.wakeOrder = q.wakeOrder ++ [w1.id, w2.id] ∧
      (∀ entry ∈ final.queue.queues, entry.2 = []) := by
  have hAt1 : clientAt st (some 0) = some c1 := by simp [clientAt, hClients]
  have hAt2 : clientAt st (some 1) = some c2 := by simp [clientAt, hClients]
  have hAt3 : clientAt st (some 2) = some c3 := by simp [clientAt, hClients]
  have hStart : startScan st = ⟨[none, some 0, some 1, some 2], false⟩ := by
    simp [startScan, hClients]
  obtain ⟨hPF, hPW, hPC⟩ := phase_ne_waiting
  let ch1 : Channel := { waiters := [w1.id] }
  let ch2 : Channel := { waiters := [w1.id, w2.id] }
  let ch3 : Channel := { waiters := [] }
  have hStep1 : ∃ q1,
      advance p ⟨st, q⟩ (action p q ⟨[none, some 0, some 1, some 2], false⟩)
        ⟨[none, some 0, some 1, some 2], false⟩ =
        .ok (⟨st, q1⟩, ⟨[some 0, some 1, some 2], false⟩) ∧
      q1.queues = [(some 0, [{ w1 with phase := .waiting }]), (some 1, [w2]), (some 2, [sig])] ∧
      q1.jobs = [] ∧ q1.wakeOrder = q.wakeOrder ∧ get q1.channels name = some ch1 := by
    have hAct : action p q ⟨[none, some 0, some 1, some 2], false⟩ =
        .fire (some 0) w1 [some 0, some 1, some 2] := by
      unfold action; simp [items, hQueues, get, hW1.2.1, hPF]
    rw [hAct]
    let qBegin := guard p st (numbered q) (some 0) "begin" (contextAt (numbered q) w1.context).control
    have hBG := guard_structSame p st (numbered q) (some 0) "begin" (contextAt (numbered q) w1.context).control
    have hFire := waitFor_fire_step p st q 0 c1 w1 [] name (setChannel qBegin name (some ch1)) .wait
      hMeta hAt1 hW1.1 hW1.2.1 hW1.2.2 rfl (by simp) (fun prep hCl hPar hCmd => by
        change waitFor st qBegin prep = _
        have hChB : get qBegin.channels name = none := by rw [hBG.channels]; exact hNoCh
        simp [waitFor, hCmd, mkWaitCmd_arg, mkWaitCmd_flags_wait, mkWaitCmd_flag_none, hChB, channelStep,
          hCl, hPar, ch1, continueItems, pure, Except.pure])
    let qEnd := guard p st (setChannel qBegin name (some ch1)) (some 0) "end"
      (contextAt (setChannel qBegin name (some ch1)) w1.context).control
    have hEG := guard_structSame p st (setChannel qBegin name (some ch1)) (some 0) "end"
      (contextAt (setChannel qBegin name (some ch1)) w1.context).control
    have hEndQ : qEnd.queues = [(some 0, [w1]), (some 1, [w2]), (some 2, [sig])] :=
      hEG.queues.trans (hBG.queues.trans hQueues)
    let q1 := changePhase qEnd w1.id .waiting
    have hQ1 : q1.queues = [(some 0, [{ w1 with phase := .waiting }]), (some 1, [w2]), (some 2, [sig])] := by
      simp [q1, changePhase, hEndQ, Ne.symm hIdNe12, Ne.symm hIdNe13]
    have hAt1W : itemAt q1 w1.id = some { w1 with phase := .waiting } := by
      simp [itemAt, hQ1]
    refine ⟨q1, ?_, hQ1, hEG.jobs.trans (hBG.jobs.trans hJobs), ?_, ?_⟩
    · unfold advance; dsimp only
      change (match fireItem p st q (some 0) w1 with | _ => _) = _
      rw [hFire]
      change (Except.ok (QState.mk st q1, Scan.mk [some 0, some 1, some 2] (false || (w1.phase == .fresh && !((itemAt q1 w1.id).any (·.phase == .waiting))))) : Except Result _) = _
      rw [hAt1W, hW1.2.1]
      rfl
    · have hW1Eq := (guard_waitFields p st (setChannel qBegin name (some ch1)) (some 0) "end"
        (contextAt (setChannel qBegin name (some ch1)) w1.context).control).1
      have hW0Eq := (guard_waitFields p st (numbered q) (some 0) "begin"
        (contextAt (numbered q) w1.context).control).1
      exact hW1Eq.trans hW0Eq
    · change get qEnd.channels name = some ch1
      rw [hEG.channels]; simp [setChannel, get_put_same]
  obtain ⟨q1, hAdv1, hQ1, hJ1, hW1Ord, hCh1⟩ := hStep1
  have hStep2 : ∃ q2,
      advance p ⟨st, q1⟩ (action p q1 ⟨[some 0, some 1, some 2], false⟩)
        ⟨[some 0, some 1, some 2], false⟩ =
        .ok (⟨st, q2⟩, ⟨[some 1, some 2], false⟩) ∧
      q2.queues = [(some 0, [{ w1 with phase := .waiting }]),
        (some 1, [{ w2 with phase := .waiting }]), (some 2, [sig])] ∧
      q2.jobs = [] ∧ q2.wakeOrder = q.wakeOrder ∧ get q2.channels name = some ch2 := by
    have hAct : action p q1 ⟨[some 0, some 1, some 2], false⟩ =
        .fire (some 1) w2 [some 1, some 2] := by
      unfold action; simp [items, hQ1, get, hW2.2.1, hPF, hPW]
    rw [hAct]
    let qBegin := guard p st (numbered q1) (some 1) "begin" (contextAt (numbered q1) w2.context).control
    have hBG := guard_structSame p st (numbered q1) (some 1) "begin" (contextAt (numbered q1) w2.context).control
    have hFire := waitFor_fire_step p st q1 1 c2 w2 [] name (setChannel qBegin name (some ch2)) .wait
      hMeta hAt2 hW2.1 hW2.2.1 hW2.2.2 rfl (by simp) (fun prep hCl hPar hCmd => by
        change waitFor st qBegin prep = _
        have hChB : get qBegin.channels name = some ch1 := by rw [hBG.channels]; exact hCh1
        simp [waitFor, hCmd, mkWaitCmd_arg, mkWaitCmd_flags_wait, mkWaitCmd_flag_none, hChB, channelStep,
          hCl, hPar, ch1, ch2, continueItems, pure, Except.pure])
    let qEnd := guard p st (setChannel qBegin name (some ch2)) (some 1) "end"
      (contextAt (setChannel qBegin name (some ch2)) w2.context).control
    have hEG := guard_structSame p st (setChannel qBegin name (some ch2)) (some 1) "end"
      (contextAt (setChannel qBegin name (some ch2)) w2.context).control
    have hEndQ : qEnd.queues = [(some 0, [{ w1 with phase := .waiting }]), (some 1, [w2]), (some 2, [sig])] :=
      hEG.queues.trans (hBG.queues.trans hQ1)
    let q2 := changePhase qEnd w2.id .waiting
    have hQ2 : q2.queues = [(some 0, [{ w1 with phase := .waiting }]),
        (some 1, [{ w2 with phase := .waiting }]), (some 2, [sig])] := by
      simp [q2, changePhase, hEndQ, hIdNe12, Ne.symm hIdNe23]
    have hAt2W : itemAt q2 w2.id = some { w2 with phase := .waiting } := by
      simp [itemAt, hQ2, hIdNe12]
    refine ⟨q2, ?_, hQ2, hEG.jobs.trans (hBG.jobs.trans hJ1), ?_, ?_⟩
    · unfold advance; dsimp only
      change (match fireItem p st q1 (some 1) w2 with | _ => _) = _
      rw [hFire]
      change (Except.ok (QState.mk st q2, Scan.mk [some 1, some 2] (false || (w2.phase == .fresh && !((itemAt q2 w2.id).any (·.phase == .waiting))))) : Except Result _) = _
      rw [hAt2W, hW2.2.1]
      rfl
    · have hW1Eq := (guard_waitFields p st (setChannel qBegin name (some ch2)) (some 1) "end"
        (contextAt (setChannel qBegin name (some ch2)) w2.context).control).1
      have hW0Eq := (guard_waitFields p st (numbered q1) (some 1) "begin"
        (contextAt (numbered q1) w2.context).control).1
      exact hW1Eq.trans (hW0Eq.trans hW1Ord)
    · change get qEnd.channels name = some ch2
      rw [hEG.channels]; simp [setChannel, get_put_same]
  obtain ⟨q2, hAdv2, hQ2, hJ2, hW2Ord, hCh2⟩ := hStep2
  have hStep3 : ∃ q3,
      advance p ⟨st, q2⟩ (action p q2 ⟨[some 1, some 2], false⟩)
        ⟨[some 1, some 2], false⟩ =
        .ok (⟨st, q3⟩, ⟨[some 2], true⟩) ∧
      q3.queues = [(some 0, [{ w1 with phase := .continued }]),
        (some 1, [{ w2 with phase := .continued }]), (some 2, [])] ∧
      q3.jobs = [] ∧ q3.wakeOrder = q.wakeOrder ++ [w1.id, w2.id] := by
    have hAct : action p q2 ⟨[some 1, some 2], false⟩ =
        .fire (some 2) sig [some 2] := by
      unfold action; simp [items, hQ2, get, hSig.2.1, hPF, hPW]
    rw [hAct]
    let qBegin := guard p st (numbered q2) (some 2) "begin" (contextAt (numbered q2) sig.context).control
    have hBG := guard_structSame p st (numbered q2) (some 2) "begin" (contextAt (numbered q2) sig.context).control
    let dSig := continueItems (setChannel qBegin name (some ch3)) [w1.id, w2.id]
    have hFire := waitFor_fire_step p st q2 2 c3 sig ['S'] name dSig .normal
      hMeta hAt3 hSig.1 hSig.2.1 hSig.2.2 rfl (by simp) (fun prep hCl hPar hCmd => by
        change waitFor st qBegin prep = _
        have hChB : get qBegin.channels name = some ch2 := by rw [hBG.channels]; exact hCh2
        simp [waitFor, hCmd, mkWaitCmd_arg, mkWaitCmd_flags_signal, mkWaitCmd_flag_none, hChB, channelStep,
          ch2, ch3, removeWoken, removable, dSig, pure, Except.pure])
    let qEnd := guard p st dSig (some 2) "end" (contextAt dSig sig.context).control
    have hEG := guard_structSame p st dSig (some 2) "end" (contextAt dSig sig.context).control
    have hSigQ : dSig.queues = [(some 0, [{ w1 with phase := .continued }]),
        (some 1, [{ w2 with phase := .continued }]), (some 2, [sig])] := by
      have hQBG : qBegin.queues = [(some 0, [{ w1 with phase := .waiting }]),
          (some 1, [{ w2 with phase := .waiting }]), (some 2, [sig])] := hBG.queues.trans hQ2
      simp [dSig, continueItems, changePhase, setChannel, hQBG,
        hIdNe12, Ne.symm hIdNe12, hIdNe13, Ne.symm hIdNe13, hIdNe23, Ne.symm hIdNe23]
    have hEndQ : qEnd.queues = [(some 0, [{ w1 with phase := .continued }]),
        (some 1, [{ w2 with phase := .continued }]), (some 2, [sig])] :=
      hEG.queues.trans hSigQ
    let q3 := setItems qEnd (some 2) ((items qEnd (some 2)).drop 1)
    have hQ3 : q3.queues = [(some 0, [{ w1 with phase := .continued }]),
        (some 1, [{ w2 with phase := .continued }]), (some 2, [])] := by
      simp [q3, setItems, items, hEndQ, get, put]
    have hNoSig : itemAt q3 sig.id = none := by
      simp [itemAt, hQ3, hIdNe13, hIdNe23]
    refine ⟨q3, ?_, hQ3, hEG.jobs.trans (hBG.jobs.trans hJ2), ?_⟩
    · unfold advance; dsimp only
      change (match fireItem p st q2 (some 2) sig with | _ => _) = _
      rw [hFire]
      change (Except.ok (QState.mk st q3, Scan.mk [some 2] (false || (sig.phase == .fresh && !((itemAt q3 sig.id).any (·.phase == .waiting))))) : Except Result _) = _
      rw [hNoSig, hSig.2.1]
      rfl
    · have hW1Eq := (guard_waitFields p st dSig (some 2) "end"
        (contextAt dSig sig.context).control).1
      have hW0Eq := (guard_waitFields p st (numbered q2) (some 2) "begin"
        (contextAt (numbered q2) sig.context).control).1
      change qEnd.wakeOrder = q.wakeOrder ++ [w1.id, w2.id]
      rw [hW1Eq]
      change qBegin.wakeOrder ++ [w1.id, w2.id] = q.wakeOrder ++ [w1.id, w2.id]
      rw [hW0Eq]
      change q2.wakeOrder ++ [w1.id, w2.id] = q.wakeOrder ++ [w1.id, w2.id]
      rw [hW2Ord]
  obtain ⟨q3, hAdv3, hQ3, hJ3, hW3Ord⟩ := hStep3
  have hStep4 : advance p ⟨st, q3⟩ (action p q3 ⟨[some 2], true⟩) ⟨[some 2], true⟩ =
      .ok (⟨st, q3⟩, ⟨[none, some 0, some 1, some 2], false⟩) := by
    have hAct : action p q3 ⟨[some 2], true⟩ = .rescan := by
      unfold action; simp [items, hQ3, get]
    rw [hAct]; simp [advance, hStart]
  let q4 := setItems q3 (some 0) []
  have hQ4 : q4.queues = [(some 0, []),
      (some 1, [{ w2 with phase := .continued }]), (some 2, [])] := by
    simp [q4, setItems, hQ3, put]
  have hStep5 : advance p ⟨st, q3⟩ (action p q3 ⟨[none, some 0, some 1, some 2], false⟩)
      ⟨[none, some 0, some 1, some 2], false⟩ =
      .ok (⟨st, q4⟩, ⟨[some 0, some 1, some 2], false⟩) := by
    have hAct : action p q3 ⟨[none, some 0, some 1, some 2], false⟩ =
        .fire (some 0) { w1 with phase := .continued } [some 0, some 1, some 2] := by
      unfold action; simp [items, hQ3, get, hPC]
    rw [hAct]; unfold advance fireItem; simp [q4, items, hQ3, get]
  let q5 := setItems q4 (some 1) []
  have hQ5 : q5.queues = [(some 0, []), (some 1, []), (some 2, [])] := by
    simp [q5, setItems, hQ4, put]
  have hStep6 : advance p ⟨st, q4⟩ (action p q4 ⟨[some 0, some 1, some 2], false⟩)
      ⟨[some 0, some 1, some 2], false⟩ =
      .ok (⟨st, q5⟩, ⟨[some 1, some 2], false⟩) := by
    have hAct : action p q4 ⟨[some 0, some 1, some 2], false⟩ =
        .fire (some 1) { w2 with phase := .continued } [some 1, some 2] := by
      unfold action; simp [items, hQ4, get, hPC]
    rw [hAct]; unfold advance fireItem; simp [q5, items, hQ4, get]
  have hStep7 : advance p ⟨st, q5⟩ (action p q5 ⟨[some 1, some 2], false⟩)
      ⟨[some 1, some 2], false⟩ = .error (.done ⟨st, q5⟩) := by
    have hJ5 : q5.jobs = [] := hJ3
    have hAct : action p q5 ⟨[some 1, some 2], false⟩ = .stop := by
      unfold action; simp [items, hQ5, get, hJ5]
    rw [hAct]; simp [advance, stopped, hQ5]
  refine ⟨⟨st, q5⟩, ?_, hW3Ord, ?_⟩
  · unfold run; rw [hFuel, hStart]
    simp only [drain, hAdv1, hAdv2, hAdv3, hStep4, hStep5, hStep6, hStep7]
  · intro entry hMem
    rw [hQ5] at hMem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl <;> rfl

theorem wait_for_signal_woken_then_immediate (p : Params) (st : State) (c1 c2 : Client)
    (name : Bytes) (sig w : Item) (q : QueueData)
    (hMeta : p.metadata (bytes "wait-for") = {})
    (hClients : st.clients = [c1, c2])
    (hIdNe : sig.id ≠ w.id)
    (hQueues : q.queues = [(some 0, [sig]), (some 1, [w])])
    (hJobs : q.jobs = [])
    (hNoCh : get q.channels name = none)
    (hSig : sig.client = some 0 ∧ sig.phase = .fresh ∧ sig.body = .command (mkWaitCmd ['S'] name))
    (hW : w.client = some 1 ∧ w.phase = .fresh ∧ w.body = .command (mkWaitCmd [] name))
    (hFuel : p.fuel = f + 4) :
    ∃ mid final : QState,
      advance p ⟨st, q⟩ (action p q (startScan st)) (startScan st) =
        .ok (mid, ⟨[some 0, some 1], true⟩) ∧
      get mid.queue.channels name = some { woken := true } ∧
      run p ⟨st, q⟩ = .done final ∧
      get final.queue.channels name = none ∧
      final.queue.wakeOrder = q.wakeOrder := by
  have hAt1 : clientAt st (some 0) = some c1 := by simp [clientAt, hClients]
  have hAt2 : clientAt st (some 1) = some c2 := by simp [clientAt, hClients]
  have hStart : startScan st = ⟨[none, some 0, some 1], false⟩ := by
    simp [startScan, hClients]
  obtain ⟨hPF, _, _⟩ := phase_ne_waiting
  have hStep1 : ∃ q1,
      advance p ⟨st, q⟩ (action p q ⟨[none, some 0, some 1], false⟩)
        ⟨[none, some 0, some 1], false⟩ =
        .ok (⟨st, q1⟩, ⟨[some 0, some 1], true⟩) ∧
      q1.queues = [(some 0, []), (some 1, [w])] ∧
      q1.jobs = [] ∧ q1.wakeOrder = q.wakeOrder ∧
      get q1.channels name = some { woken := true } := by
    have hAct : action p q ⟨[none, some 0, some 1], false⟩ =
        .fire (some 0) sig [some 0, some 1] := by
      unfold action; simp [items, hQueues, get, hSig.2.1, hPF]
    rw [hAct]
    let qBegin := guard p st (numbered q) (some 0) "begin" (contextAt (numbered q) sig.context).control
    have hBG := guard_structSame p st (numbered q) (some 0) "begin" (contextAt (numbered q) sig.context).control
    let d1 := setChannel qBegin name (some { woken := true })
    have hFire := waitFor_fire_step p st q 0 c1 sig ['S'] name d1 .normal
      hMeta hAt1 hSig.1 hSig.2.1 hSig.2.2 rfl (by simp) (fun prep hCl hPar hCmd => by
        change waitFor st qBegin prep = _
        have hChB : get qBegin.channels name = none := by rw [hBG.channels]; exact hNoCh
        simp [waitFor, hCmd, mkWaitCmd_arg, mkWaitCmd_flags_signal, mkWaitCmd_flag_none, hChB, channelStep,
          d1, continueItems, pure, Except.pure])
    let qEnd := guard p st d1 (some 0) "end" (contextAt d1 sig.context).control
    have hEG := guard_structSame p st d1 (some 0) "end" (contextAt d1 sig.context).control
    have hEndQ : qEnd.queues = [(some 0, [sig]), (some 1, [w])] := hEG.queues.trans (hBG.queues.trans hQueues)
    let q1 := setItems qEnd (some 0) ((items qEnd (some 0)).drop 1)
    have hQ1 : q1.queues = [(some 0, []), (some 1, [w])] := by
      simp [q1, setItems, items, hEndQ, get, put]
    have hNoSig : itemAt q1 sig.id = none := by
      simp [itemAt, hQ1, Ne.symm hIdNe]
    refine ⟨q1, ?_, hQ1, hEG.jobs.trans (hBG.jobs.trans hJobs), ?_, ?_⟩
    · unfold advance; dsimp only
      change (match fireItem p st q (some 0) sig with | _ => _) = _
      rw [hFire]
      change (Except.ok (QState.mk st q1, Scan.mk [some 0, some 1] (false || (sig.phase == .fresh && !((itemAt q1 sig.id).any (·.phase == .waiting))))) : Except Result _) = _
      rw [hNoSig, hSig.2.1]
      rfl
    · have hW1Eq := (guard_waitFields p st d1 (some 0) "end"
        (contextAt d1 sig.context).control).1
      have hW0Eq := (guard_waitFields p st (numbered q) (some 0) "begin"
        (contextAt (numbered q) sig.context).control).1
      exact hW1Eq.trans hW0Eq
    · change get qEnd.channels name = some { woken := true }
      rw [hEG.channels]; simp [d1, setChannel, get_put_same]
  obtain ⟨q1, hAdv1, hQ1, hJ1, hW1Ord, hCh1⟩ := hStep1
  have hStep2 : ∃ q2,
      advance p ⟨st, q1⟩ (action p q1 ⟨[some 0, some 1], true⟩)
        ⟨[some 0, some 1], true⟩ =
        .ok (⟨st, q2⟩, ⟨[some 1], true⟩) ∧
      q2.queues = [(some 0, []), (some 1, [])] ∧
      q2.jobs = [] ∧ q2.wakeOrder = q.wakeOrder ∧
      get q2.channels name = none := by
    have hAct : action p q1 ⟨[some 0, some 1], true⟩ =
        .fire (some 1) w [some 1] := by
      unfold action; simp [items, hQ1, get, hW.2.1, hPF]
    rw [hAct]
    let qBegin := guard p st (numbered q1) (some 1) "begin" (contextAt (numbered q1) w.context).control
    have hBG := guard_structSame p st (numbered q1) (some 1) "begin" (contextAt (numbered q1) w.context).control
    let d2 := setChannel qBegin name none
    have hFire := waitFor_fire_step p st q1 1 c2 w [] name d2 .normal
      hMeta hAt2 hW.1 hW.2.1 hW.2.2 rfl (by simp) (fun prep hCl hPar hCmd => by
        change waitFor st qBegin prep = _
        have hChB : get qBegin.channels name = some { woken := true } := by rw [hBG.channels]; exact hCh1
        simp [waitFor, hCmd, mkWaitCmd_arg, mkWaitCmd_flags_wait, mkWaitCmd_flag_none, hChB, channelStep,
          hCl, removeWoken, removable, d2, continueItems, pure, Except.pure])
    let qEnd := guard p st d2 (some 1) "end" (contextAt d2 w.context).control
    have hEG := guard_structSame p st d2 (some 1) "end" (contextAt d2 w.context).control
    have hEndQ : qEnd.queues = [(some 0, []), (some 1, [w])] := hEG.queues.trans (hBG.queues.trans hQ1)
    let q2 := setItems qEnd (some 1) ((items qEnd (some 1)).drop 1)
    have hQ2 : q2.queues = [(some 0, []), (some 1, [])] := by
      simp [q2, setItems, items, hEndQ, get, put]
    refine ⟨q2, ?_, hQ2, hEG.jobs.trans (hBG.jobs.trans hJ1), ?_, ?_⟩
    · unfold advance; dsimp only
      change (match fireItem p st q1 (some 1) w with | _ => _) = _
      rw [hFire]
      change (Except.ok (QState.mk st q2, Scan.mk [some 1] (true || (w.phase == .fresh && !((itemAt q2 w.id).any (·.phase == .waiting))))) : Except Result _) = _
      rfl
    · have hW1Eq := (guard_waitFields p st d2 (some 1) "end"
        (contextAt d2 w.context).control).1
      have hW0Eq := (guard_waitFields p st (numbered q1) (some 1) "begin"
        (contextAt (numbered q1) w.context).control).1
      exact hW1Eq.trans (hW0Eq.trans hW1Ord)
    · change get qEnd.channels name = none
      rw [hEG.channels]
      exact get_filter_ne_none qBegin.channels name
  obtain ⟨q2, hAdv2, hQ2, hJ2, hW2Ord, hCh2⟩ := hStep2
  have hStep3 : advance p ⟨st, q2⟩ (action p q2 ⟨[some 1], true⟩) ⟨[some 1], true⟩ =
      .ok (⟨st, q2⟩, ⟨[none, some 0, some 1], false⟩) := by
    have hAct : action p q2 ⟨[some 1], true⟩ = .rescan := by
      unfold action; simp [items, hQ2, get]
    rw [hAct]; simp [advance, hStart]
  have hStep4 : advance p ⟨st, q2⟩ (action p q2 ⟨[none, some 0, some 1], false⟩)
      ⟨[none, some 0, some 1], false⟩ = .error (.done ⟨st, q2⟩) := by
    have hAct : action p q2 ⟨[none, some 0, some 1], false⟩ = .stop := by
      unfold action; simp [items, hQ2, get, hJ2]
    rw [hAct]; simp [advance, stopped, hQ2]
  refine ⟨⟨st, q1⟩, ⟨st, q2⟩, ?_, hCh1, ?_, hCh2, hW2Ord⟩
  · rw [hStart]; exact hAdv1
  · unfold run; rw [hFuel, hStart]
    simp only [drain, hAdv1, hAdv2, hStep3, hStep4]

theorem wait_lock_mutex_end_to_end (p : Params) (st : State) (c1 c2 : Client)
    (name : Bytes) (l1 l2 u1 u2 : Item) (q : QueueData)
    (hMeta : p.metadata (bytes "wait-for") = {})
    (hClients : st.clients = [c1, c2])
    (hIdNe12 : l1.id ≠ l2.id)
    (hIdNeU1 : u1.id ≠ l2.id)
    (hQueues : q.queues = [(some 0, [l1]), (some 1, [l2])])
    (hJobs : q.jobs = [])
    (hNoCh : get q.channels name = none)
    (hL1 : l1.client = some 0 ∧ l1.phase = .fresh ∧ l1.body = .command (mkWaitCmd ['L'] name))
    (hL2 : l2.client = some 1 ∧ l2.phase = .fresh ∧ l2.body = .command (mkWaitCmd ['L'] name))
    (hU1 : u1.client = some 0 ∧ u1.phase = .fresh ∧ u1.body = .command (mkWaitCmd ['U'] name))
    (hU2 : u2.client = some 1 ∧ u2.phase = .fresh ∧ u2.body = .command (mkWaitCmd ['U'] name))
    (hFuel : p.fuel = f + 6) :
    ∃ blocked afterHandoff afterUnlock : QState,
      run p ⟨st, q⟩ = .blocked blocked ∧
      get blocked.queue.channels name = some { locked := true, lockers := [l2.id] } ∧
      blocked.queue.queues = [(some 0, []), (some 1, [{ l2 with phase := .waiting }])] ∧
      run p ⟨st, setItems blocked.queue (some 0) [u1]⟩ = .done afterHandoff ∧
      get afterHandoff.queue.channels name = some { locked := true, lockers := [] } ∧
      afterHandoff.queue.wakeOrder = blocked.queue.wakeOrder ++ [l2.id] ∧
      run p ⟨st, setItems afterHandoff.queue (some 1) [u2]⟩ = .done afterUnlock ∧
      (get afterUnlock.queue.channels name).all (fun ch => !ch.locked) = true := by
  have hAt1 : clientAt st (some 0) = some c1 := by simp [clientAt, hClients]
  have hAt2 : clientAt st (some 1) = some c2 := by simp [clientAt, hClients]
  have hStart : startScan st = ⟨[none, some 0, some 1], false⟩ := by
    simp [startScan, hClients]
  obtain ⟨hPF, hPW, hPC⟩ := phase_ne_waiting
  have hP1 : ∃ q1,
      advance p ⟨st, q⟩ (action p q ⟨[none, some 0, some 1], false⟩)
        ⟨[none, some 0, some 1], false⟩ =
        .ok (⟨st, q1⟩, ⟨[some 0, some 1], true⟩) ∧
      q1.queues = [(some 0, []), (some 1, [l2])] ∧
      q1.jobs = [] ∧ get q1.channels name = some { locked := true } := by
    have hAct : action p q ⟨[none, some 0, some 1], false⟩ =
        .fire (some 0) l1 [some 0, some 1] := by
      unfold action; simp [items, hQueues, get, hL1.2.1, hPF]
    rw [hAct]
    let qBegin := guard p st (numbered q) (some 0) "begin" (contextAt (numbered q) l1.context).control
    have hBG := guard_structSame p st (numbered q) (some 0) "begin" (contextAt (numbered q) l1.context).control
    let d1 := setChannel qBegin name (some { locked := true })
    have hFire := waitFor_fire_step p st q 0 c1 l1 ['L'] name d1 .normal
      hMeta hAt1 hL1.1 hL1.2.1 hL1.2.2 rfl (by simp) (fun prep hCl hPar hCmd => by
        change waitFor st qBegin prep = _
        have hChB : get qBegin.channels name = none := by rw [hBG.channels]; exact hNoCh
        simp [waitFor, hCmd, mkWaitCmd_arg, mkWaitCmd_flags_lock, mkWaitCmd_flag_none, hChB, channelStep,
          hCl, d1, continueItems, pure, Except.pure])
    let qEnd := guard p st d1 (some 0) "end" (contextAt d1 l1.context).control
    have hEG := guard_structSame p st d1 (some 0) "end" (contextAt d1 l1.context).control
    have hEndQ : qEnd.queues = [(some 0, [l1]), (some 1, [l2])] := hEG.queues.trans (hBG.queues.trans hQueues)
    let q1 := setItems qEnd (some 0) ((items qEnd (some 0)).drop 1)
    have hQ1 : q1.queues = [(some 0, []), (some 1, [l2])] := by
      simp [q1, setItems, items, hEndQ, get, put]
    have hNoL1 : itemAt q1 l1.id = none := by
      simp [itemAt, hQ1, Ne.symm hIdNe12]
    refine ⟨q1, ?_, hQ1, hEG.jobs.trans (hBG.jobs.trans hJobs), ?_⟩
    · unfold advance; dsimp only
      change (match fireItem p st q (some 0) l1 with | _ => _) = _
      rw [hFire]
      change (Except.ok (QState.mk st q1, Scan.mk [some 0, some 1] (false || (l1.phase == .fresh && !((itemAt q1 l1.id).any (·.phase == .waiting))))) : Except Result _) = _
      rw [hNoL1, hL1.2.1]
      rfl
    · change get qEnd.channels name = some { locked := true }
      rw [hEG.channels]; simp [d1, setChannel, get_put_same]
  obtain ⟨q1, hA1, hQ1, hJ1, hCh1⟩ := hP1
  have hP2 : ∃ q2,
      advance p ⟨st, q1⟩ (action p q1 ⟨[some 0, some 1], true⟩)
        ⟨[some 0, some 1], true⟩ =
        .ok (⟨st, q2⟩, ⟨[some 1], true⟩) ∧
      q2.queues = [(some 0, []), (some 1, [{ l2 with phase := .waiting }])] ∧
      q2.jobs = [] ∧ get q2.channels name = some { locked := true, lockers := [l2.id] } := by
    have hAct : action p q1 ⟨[some 0, some 1], true⟩ =
        .fire (some 1) l2 [some 1] := by
      unfold action; simp [items, hQ1, get, hL2.2.1, hPF]
    rw [hAct]
    let qBegin := guard p st (numbered q1) (some 1) "begin" (contextAt (numbered q1) l2.context).control
    have hBG := guard_structSame p st (numbered q1) (some 1) "begin" (contextAt (numbered q1) l2.context).control
    let d2 := setChannel qBegin name (some { locked := true, lockers := [l2.id] })
    have hFire := waitFor_fire_step p st q1 1 c2 l2 ['L'] name d2 .wait
      hMeta hAt2 hL2.1 hL2.2.1 hL2.2.2 rfl (by simp) (fun prep hCl hPar hCmd => by
        change waitFor st qBegin prep = _
        have hChB : get qBegin.channels name = some { locked := true } := by rw [hBG.channels]; exact hCh1
        simp [waitFor, hCmd, mkWaitCmd_arg, mkWaitCmd_flags_lock, mkWaitCmd_flag_none, hChB, channelStep,
          hCl, hPar, d2, continueItems, pure, Except.pure])
    let qEnd := guard p st d2 (some 1) "end" (contextAt d2 l2.context).control
    have hEG := guard_structSame p st d2 (some 1) "end" (contextAt d2 l2.context).control
    have hEndQ : qEnd.queues = [(some 0, []), (some 1, [l2])] := hEG.queues.trans (hBG.queues.trans hQ1)
    let q2 := changePhase qEnd l2.id .waiting
    have hQ2 : q2.queues = [(some 0, []), (some 1, [{ l2 with phase := .waiting }])] := by
      simp [q2, changePhase, hEndQ]
    refine ⟨q2, ?_, hQ2, hEG.jobs.trans (hBG.jobs.trans hJ1), ?_⟩
    · unfold advance; dsimp only
      change (match fireItem p st q1 (some 1) l2 with | _ => _) = _
      rw [hFire]
      change (Except.ok (QState.mk st q2, Scan.mk [some 1] (true || _)) : Except Result _) = _
      rfl
    · change get qEnd.channels name = some { locked := true, lockers := [l2.id] }
      rw [hEG.channels]; simp [d2, setChannel, get_put_same]
  obtain ⟨q2, hA2, hQ2, hJ2, hCh2⟩ := hP2
  have hA3 : advance p ⟨st, q2⟩ (action p q2 ⟨[some 1], true⟩) ⟨[some 1], true⟩ =
      .ok (⟨st, q2⟩, ⟨[none, some 0, some 1], false⟩) := by
    have hAct : action p q2 ⟨[some 1], true⟩ = .rescan := by
      unfold action; simp [items, hQ2, get, hPW]
    rw [hAct]; simp [advance, hStart]
  have hA4 : advance p ⟨st, q2⟩ (action p q2 ⟨[none, some 0, some 1], false⟩)
      ⟨[none, some 0, some 1], false⟩ = .error (.blocked ⟨st, q2⟩) := by
    have hAct : action p q2 ⟨[none, some 0, some 1], false⟩ = .stop := by
      unfold action; simp [items, hQ2, get, hJ2, hPW]
    rw [hAct]; simp [advance, stopped, hQ2]
  have hRun1 : run p ⟨st, q⟩ = .blocked ⟨st, q2⟩ := by
    unfold run; rw [hFuel, hStart]; simp only [drain, hA1, hA2, hA3, hA4]
  let q2' := setItems q2 (some 0) [u1]
  have hQ2' : q2'.queues = [(some 0, [u1]), (some 1, [{ l2 with phase := .waiting }])] := by
    simp [q2', setItems, hQ2, put]
  have hP3 : ∃ q3,
      advance p ⟨st, q2'⟩ (action p q2' ⟨[none, some 0, some 1], false⟩)
        ⟨[none, some 0, some 1], false⟩ =
        .ok (⟨st, q3⟩, ⟨[some 0, some 1], true⟩) ∧
      q3.queues = [(some 0, []), (some 1, [{ l2 with phase := .continued }])] ∧
      q3.jobs = [] ∧ get q3.channels name = some { locked := true, lockers := [] } ∧
      q3.wakeOrder = q2.wakeOrder ++ [l2.id] := by
    have hAct : action p q2' ⟨[none, some 0, some 1], false⟩ =
        .fire (some 0) u1 [some 0, some 1] := by
      unfold action; simp [items, hQ2', get, hU1.2.1, hPF]
    rw [hAct]
    let qBegin := guard p st (numbered q2') (some 0) "begin" (contextAt (numbered q2') u1.context).control
    have hBG := guard_structSame p st (numbered q2') (some 0) "begin" (contextAt (numbered q2') u1.context).control
    let d3 := continueItems (setChannel qBegin name (some { locked := true, lockers := [] })) [l2.id]
    have hFire := waitFor_fire_step p st q2' 0 c1 u1 ['U'] name d3 .normal
      hMeta hAt1 hU1.1 hU1.2.1 hU1.2.2 rfl (by simp) (fun prep hCl hPar hCmd => by
        change waitFor st qBegin prep = _
        have hChB : get qBegin.channels name = some { locked := true, lockers := [l2.id] } := by rw [hBG.channels]; exact hCh2
        simp [waitFor, hCmd, mkWaitCmd_arg, mkWaitCmd_flags_unlock, mkWaitCmd_flag_none, hChB, channelStep,
          d3, pure, Except.pure])
    let qEnd := guard p st d3 (some 0) "end" (contextAt d3 u1.context).control
    have hEG := guard_structSame p st d3 (some 0) "end" (contextAt d3 u1.context).control
    have hD3Q : d3.queues = [(some 0, [u1]), (some 1, [{ l2 with phase := .continued }])] := by
      have hQBG : qBegin.queues = [(some 0, [u1]), (some 1, [{ l2 with phase := .waiting }])] := hBG.queues.trans hQ2'
      simp [d3, continueItems, changePhase, setChannel, hQBG, hIdNeU1, Ne.symm hIdNeU1]
    have hEndQ : qEnd.queues = [(some 0, [u1]), (some 1, [{ l2 with phase := .continued }])] :=
      hEG.queues.trans hD3Q
    let q3 := setItems qEnd (some 0) ((items qEnd (some 0)).drop 1)
    have hQ3 : q3.queues = [(some 0, []), (some 1, [{ l2 with phase := .continued }])] := by
      simp [q3, setItems, items, hEndQ, get, put]
    have hNoU1 : itemAt q3 u1.id = none := by
      simp [itemAt, hQ3, Ne.symm hIdNeU1]
    refine ⟨q3, ?_, hQ3, hEG.jobs.trans (hBG.jobs.trans hJ2), ?_, ?_⟩
    · unfold advance; dsimp only
      change (match fireItem p st q2' (some 0) u1 with | _ => _) = _
      rw [hFire]
      change (Except.ok (QState.mk st q3, Scan.mk [some 0, some 1] (false || (u1.phase == .fresh && !((itemAt q3 u1.id).any (·.phase == .waiting))))) : Except Result _) = _
      rw [hNoU1, hU1.2.1]
      rfl
    · change get qEnd.channels name = some { locked := true, lockers := [] }
      rw [hEG.channels]; simp [d3, continueItems, changePhase, setChannel, get_put_same]
    · have hW1Eq := (guard_waitFields p st d3 (some 0) "end"
        (contextAt d3 u1.context).control).1
      have hW0Eq := (guard_waitFields p st (numbered q2') (some 0) "begin"
        (contextAt (numbered q2') u1.context).control).1
      change qEnd.wakeOrder = q2.wakeOrder ++ [l2.id]
      rw [hW1Eq]
      change qBegin.wakeOrder ++ [l2.id] = q2.wakeOrder ++ [l2.id]
      rw [hW0Eq]; rfl
  obtain ⟨q3, hA5, hQ3, hJ3, hCh3, hW3Ord⟩ := hP3
  let q4 := setItems q3 (some 1) []
  have hQ4 : q4.queues = [(some 0, []), (some 1, [])] := by
    simp [q4, setItems, hQ3, put]
  have hA6 : advance p ⟨st, q3⟩ (action p q3 ⟨[some 0, some 1], true⟩)
      ⟨[some 0, some 1], true⟩ = .ok (⟨st, q4⟩, ⟨[some 1], true⟩) := by
    have hAct : action p q3 ⟨[some 0, some 1], true⟩ =
        .fire (some 1) { l2 with phase := .continued } [some 1] := by
      unfold action; simp [items, hQ3, get, hPC]
    rw [hAct]; unfold advance fireItem; simp [q4, items, hQ3, get]
  have hA7 : advance p ⟨st, q4⟩ (action p q4 ⟨[some 1], true⟩) ⟨[some 1], true⟩ =
      .ok (⟨st, q4⟩, ⟨[none, some 0, some 1], false⟩) := by
    have hAct : action p q4 ⟨[some 1], true⟩ = .rescan := by
      unfold action; simp [items, hQ4, get]
    rw [hAct]; simp [advance, hStart]
  have hA8 : advance p ⟨st, q4⟩ (action p q4 ⟨[none, some 0, some 1], false⟩)
      ⟨[none, some 0, some 1], false⟩ = .error (.done ⟨st, q4⟩) := by
    have hJ4 : q4.jobs = [] := hJ3
    have hAct : action p q4 ⟨[none, some 0, some 1], false⟩ = .stop := by
      unfold action; simp [items, hQ4, get, hJ4]
    rw [hAct]; simp [advance, stopped, hQ4]
  have hRun2 : run p ⟨st, q2'⟩ = .done ⟨st, q4⟩ := by
    unfold run; rw [hFuel, hStart]; simp only [drain, hA5, hA6, hA7, hA8]
  let q4' := setItems q4 (some 1) [u2]
  have hQ4' : q4'.queues = [(some 0, []), (some 1, [u2])] := by
    simp [q4', setItems, hQ4, put]
  have hP5 : ∃ q5,
      advance p ⟨st, q4'⟩ (action p q4' ⟨[none, some 0, some 1], false⟩)
        ⟨[none, some 0, some 1], false⟩ =
        .ok (⟨st, q5⟩, ⟨[some 1], true⟩) ∧
      q5.queues = [(some 0, []), (some 1, [])] ∧
      q5.jobs = [] ∧
      (get q5.channels name).all (fun ch => !ch.locked) = true := by
    have hAct : action p q4' ⟨[none, some 0, some 1], false⟩ =
        .fire (some 1) u2 [some 1] := by
      unfold action; simp [items, hQ4', get, hU2.2.1, hPF]
    rw [hAct]
    let qBegin := guard p st (numbered q4') (some 1) "begin" (contextAt (numbered q4') u2.context).control
    have hBG := guard_structSame p st (numbered q4') (some 1) "begin" (contextAt (numbered q4') u2.context).control
    let d5 := setChannel qBegin name (some { locked := false, lockers := [] })
    have hFire := waitFor_fire_step p st q4' 1 c2 u2 ['U'] name d5 .normal
      hMeta hAt2 hU2.1 hU2.2.1 hU2.2.2 rfl (by simp) (fun prep hCl hPar hCmd => by
        change waitFor st qBegin prep = _
        have hChB : get qBegin.channels name = some { locked := true, lockers := [] } := by rw [hBG.channels]; exact hCh3
        simp [waitFor, hCmd, mkWaitCmd_arg, mkWaitCmd_flags_unlock, mkWaitCmd_flag_none, hChB, channelStep,
          removeWoken, removable, d5, continueItems, pure, Except.pure])
    let qEnd := guard p st d5 (some 1) "end" (contextAt d5 u2.context).control
    have hEG := guard_structSame p st d5 (some 1) "end" (contextAt d5 u2.context).control
    have hEndQ : qEnd.queues = [(some 0, []), (some 1, [u2])] := hEG.queues.trans (hBG.queues.trans hQ4')
    let q5 := setItems qEnd (some 1) ((items qEnd (some 1)).drop 1)
    have hQ5 : q5.queues = [(some 0, []), (some 1, [])] := by
      simp [q5, setItems, items, hEndQ, get, put]
    have hNoU2 : itemAt q5 u2.id = none := by simp [itemAt, hQ5]
    refine ⟨q5, ?_, hQ5, hEG.jobs.trans (hBG.jobs.trans hJ3), ?_⟩
    · unfold advance; dsimp only
      change (match fireItem p st q4' (some 1) u2 with | _ => _) = _
      rw [hFire]
      change (Except.ok (QState.mk st q5, Scan.mk [some 1] (false || (u2.phase == .fresh && !((itemAt q5 u2.id).any (·.phase == .waiting))))) : Except Result _) = _
      rw [hNoU2, hU2.2.1]
      rfl
    · change (get qEnd.channels name).all (fun ch => !ch.locked) = true
      rw [hEG.channels]
      dsimp only [d5, setChannel]
      rw [get_put_same]
      rfl
  obtain ⟨q5, hA9, hQ5, hJ5, hCh5⟩ := hP5
  have hA10 : advance p ⟨st, q5⟩ (action p q5 ⟨[some 1], true⟩) ⟨[some 1], true⟩ =
      .ok (⟨st, q5⟩, ⟨[none, some 0, some 1], false⟩) := by
    have hAct : action p q5 ⟨[some 1], true⟩ = .rescan := by
      unfold action; simp [items, hQ5, get]
    rw [hAct]; simp [advance, hStart]
  have hA11 : advance p ⟨st, q5⟩ (action p q5 ⟨[none, some 0, some 1], false⟩)
      ⟨[none, some 0, some 1], false⟩ = .error (.done ⟨st, q5⟩) := by
    have hAct : action p q5 ⟨[none, some 0, some 1], false⟩ = .stop := by
      unfold action; simp [items, hQ5, get, hJ5]
    rw [hAct]; simp [advance, stopped, hQ5]
  have hRun3 : run p ⟨st, q4'⟩ = .done ⟨st, q5⟩ := by
    unfold run; rw [hFuel, hStart]; simp only [drain, hA9, hA10, hA11]
  exact ⟨⟨st, q2⟩, ⟨st, q4⟩, ⟨st, q5⟩, hRun1, hCh2, hQ2, hRun2, hCh3, hW3Ord, hRun3, hCh5⟩

theorem waiterBelongs_continueItems (q : QueueData) (ids : List Nat) (cl id : Nat) :
    waiterBelongs (continueItems q ids) cl id = waiterBelongs q cl id := by
  have hOne : ∀ (d : QueueData) (wid : Nat),
      waiterBelongs (changePhase d wid .continued) cl id = waiterBelongs d cl id := by
    intro d wid
    unfold waiterBelongs itemAt changePhase
    dsimp only
    induction d.queues with
    | nil => rfl
    | cons entry rest ih =>
      simp only [List.map_cons, List.findSome?_cons]
      have hFind : (entry.2.map (fun it => if it.id == wid then { it with phase := .continued } else it)).find?
          (·.id == id) =
          (entry.2.find? (·.id == id)).map (fun it => if it.id == wid then { it with phase := .continued } else it) := by
        induction entry.2 with
        | nil => rfl
        | cons x xs ihx =>
          simp only [List.map_cons, List.find?_cons]
          by_cases hW : (x.id == wid) = true
          · simp only [hW, ↓reduceIte]
            cases hId : (x.id == id)
            · simp only [hId, Option.map_none, Bool.false_eq_true, ↓reduceIte]; exact ihx
            · simp only [hId, Option.map_some, ↓reduceIte, hW]
          · simp only [hW, Bool.false_eq_true, ↓reduceIte]
            cases hId : (x.id == id)
            · simp only [hId, Option.map_none, Bool.false_eq_true, ↓reduceIte]; exact ihx
            · simp only [hId, Option.map_some, ↓reduceIte, hW, Bool.false_eq_true]
      rw [hFind]
      cases hE : entry.2.find? (·.id == id) with
      | none => exact ih
      | some it =>
        simp only [Option.map_some]
        split <;> rfl
  have hFold : ∀ (xs : List Nat) (d : QueueData),
      waiterBelongs (xs.foldl (fun acc wid => changePhase acc wid .continued) d) cl id = waiterBelongs d cl id := by
    intro xs
    induction xs with
    | nil => intro _; rfl
    | cons wid rest ih => intro d; rw [List.foldl_cons, ih, hOne]
  unfold continueItems
  exact hFold ids q

theorem clientLost_clears_all_waits_keeps_locks (q : QueueData) (wf : q.WellFormed) (dead : Nat) :
    let q' := clientLost q dead
    q'.WellFormed ∧
    (∀ name ch, get q'.channels name = some ch →
      ∀ id ∈ ch.waiters ++ ch.lockers, waiterBelongs q' dead id = false) ∧
    (∀ w ∈ q'.eventWaiters, w.pane = none → waiterBelongs q' dead w.item = false) ∧
    (∀ name ch, get q.channels name = some ch → ch.locked = true →
      ∃ ch', get q'.channels name = some ch' ∧ ch'.locked = true) ∧
    (∀ name ch, get q.channels name = some ch →
      ∀ id ∈ ch.waiters, waiterBelongs q dead id = false →
        ∃ ch', get q'.channels name = some ch' ∧ id ∈ ch'.waiters) ∧
    (∀ name ch, get q.channels name = some ch →
      ∀ id ∈ ch.lockers, waiterBelongs q dead id = false →
        ∃ ch', get q'.channels name = some ch' ∧ id ∈ ch'.lockers) := by
  have hWf : (clientLost q dead).WellFormed := (clientLost_wellFormed wf dead).1
  let qEv := clientLostEvents q dead
  have hEvWb : ∀ id, waiterBelongs qEv dead id = waiterBelongs q dead id := fun id =>
    waiterBelongs_continueItems { q with eventWaiters := _ } _ dead id
  have hAllWb : ∀ id, waiterBelongs (clientLost q dead) dead id = waiterBelongs q dead id := fun id =>
    (waiterBelongs_continueItems { qEv with channels := _ } _ dead id).trans (hEvWb id)
  have hChEq : (clientLost q dead).channels = q.channels.filterMap (fun (name, ch) =>
      let ch' := ch.dropClient qEv dead
      if emptyChannel ch' then none else some (name, ch')) := by
    have hFoldCh : ∀ (xs : List Nat) (d : QueueData),
        (xs.foldl (fun acc wid => changePhase acc wid .continued) d).channels = d.channels := by
      intro xs; induction xs with
      | nil => intro _; rfl
      | cons _ _ ih => intro d; exact ih _
    have hEvCh : qEv.channels = q.channels := by
      unfold qEv clientLostEvents continueItems
      exact hFoldCh _ _
    unfold clientLost clientLostChannels continueItems
    rw [hFoldCh]
    dsimp only
    rw [hEvCh]
  have hKeysNodup : (q.channels.map Prod.fst).Nodup := wf.channelKeys
  have hFilterMapGet : ∀ (l : List (Bytes × Channel)) (name : Bytes) (ch : Channel),
      (l.map Prod.fst).Nodup →
      get l name = some ch →
      let ch' := ch.dropClient qEv dead
      get (l.filterMap (fun (n, c) =>
        let c' := c.dropClient qEv dead
        if emptyChannel c' then none else some (n, c'))) name =
        if emptyChannel ch' then none else some ch' := by
    intro l name ch hNd hG
    induction l with
    | nil => simp [get] at hG
    | cons pair rest ih =>
      simp only [List.map_cons, List.nodup_cons] at hNd
      simp only [get, List.find?_cons] at hG
      by_cases hEq : pair.1 = name
      · have hB : (pair.1 == name) = true := by simp [hEq]
        simp only [hB, Option.map_some, Option.some.injEq] at hG
        subst hG
        simp only [List.filterMap_cons]
        by_cases hEmp : emptyChannel (pair.2.dropClient qEv dead) = true
        · simp only [hEmp, ↓reduceIte]
          have hNotMem : name ∉ rest.map Prod.fst := hEq ▸ hNd.1
          have hNone : ∀ (xs : List (Bytes × Channel)), name ∉ xs.map Prod.fst →
              get (xs.filterMap (fun (n, c) =>
                let c' := c.dropClient qEv dead
                if emptyChannel c' then none else some (n, c'))) name = none := by
            intro xs hNm
            induction xs with
            | nil => rfl
            | cons p' rs ihr =>
              simp only [List.map_cons, List.mem_cons, not_or] at hNm
              simp only [List.filterMap_cons]
              by_cases hE' : emptyChannel (p'.2.dropClient qEv dead) = true
              · simp only [hE', ↓reduceIte]; exact ihr hNm.2
              · have hNeB : (p'.1 == name) = false := by simp [Ne.symm hNm.1]
                simp only [hE', Bool.false_eq_true, ↓reduceIte, get, List.find?_cons, hNeB]
                exact ihr hNm.2
          exact hNone rest hNotMem
        · simp only [hEmp, Bool.false_eq_true, ↓reduceIte, get, List.find?_cons, hB, Option.map_some]
      · have hB : (pair.1 == name) = false := by simp [hEq]
        simp only [hB] at hG
        simp only [List.filterMap_cons]
        by_cases hEmp : emptyChannel (pair.2.dropClient qEv dead) = true
        · simp only [hEmp, ↓reduceIte]; exact ih hNd.2 hG
        · simp only [hEmp, Bool.false_eq_true, ↓reduceIte, get, List.find?_cons, hB]
          exact ih hNd.2 hG
  refine ⟨hWf, ?_, ?_, ?_, ?_, ?_⟩
  · intro name ch hG id hId
    have hMem := (get_eq_some_iff_mem _ hWf.channelKeys name ch).mp hG
    rw [hChEq] at hMem
    obtain ⟨⟨n0, c0⟩, _, hMap⟩ := List.mem_filterMap.mp hMem
    dsimp only at hMap
    by_cases hEmp : emptyChannel (c0.dropClient qEv dead) = true
    · simp [hEmp] at hMap
    · simp only [hEmp, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hMap
      obtain ⟨_, rfl⟩ := hMap
      rw [hAllWb id]
      rcases List.mem_append.mp hId with hW | hL
      · have hF := (List.mem_filter.mp hW).2
        rw [hEvWb id] at hF
        simpa using hF
      · have hF := (List.mem_filter.mp hL).2
        rw [hEvWb id] at hF
        simpa using hF
  · intro w hw ordinary
    rw [hAllWb w.item]
    have hEvList : (clientLost q dead).eventWaiters =
        q.eventWaiters.filter (fun waiter => !(waiter.pane.isNone && (itemAt q waiter.item).any (·.client == some dead))) := by
      have hFoldEv : ∀ (xs : List Nat) (d : QueueData),
          (xs.foldl (fun acc wid => changePhase acc wid .continued) d).eventWaiters = d.eventWaiters := by
        intro xs; induction xs with
        | nil => intro _; rfl
        | cons _ _ ih => intro d; exact ih _
      unfold clientLost clientLostChannels clientLostEvents continueItems
      rw [hFoldEv]
      dsimp only
      rw [hFoldEv]
      dsimp only
      rw [List.partition_eq_filter_filter]
      rfl
    rw [hEvList] at hw
    have hF := (List.mem_filter.mp hw).2
    unfold waiterBelongs
    simpa [ordinary] using hF
  · intro name ch hG hLock
    have hEq := hFilterMapGet q.channels name ch hKeysNodup hG
    rw [← hChEq] at hEq
    have hNotEmp : emptyChannel (ch.dropClient qEv dead) = false := by
      simp [emptyChannel, Channel.dropClient, hLock]
    simp only [hNotEmp, Bool.false_eq_true, ↓reduceIte] at hEq
    exact ⟨ch.dropClient qEv dead, hEq, hLock⟩
  · intro name ch hG id hIn hNotDead
    have hEq := hFilterMapGet q.channels name ch hKeysNodup hG
    rw [← hChEq] at hEq
    have hInNew : id ∈ (ch.dropClient qEv dead).waiters := by
      simp only [Channel.dropClient, List.mem_filter]
      exact ⟨hIn, by rw [hEvWb id, hNotDead]; rfl⟩
    have hNotEmp : emptyChannel (ch.dropClient qEv dead) = false := by
      unfold emptyChannel
      cases hW : (ch.dropClient qEv dead).waiters with
      | nil => simp [hW] at hInNew
      | cons _ _ => simp
    simp only [hNotEmp, Bool.false_eq_true, ↓reduceIte] at hEq
    exact ⟨ch.dropClient qEv dead, hEq, hInNew⟩
  · intro name ch hG id hIn hNotDead
    have hEq := hFilterMapGet q.channels name ch hKeysNodup hG
    rw [← hChEq] at hEq
    have hInNew : id ∈ (ch.dropClient qEv dead).lockers := by
      simp only [Channel.dropClient, List.mem_filter]
      exact ⟨hIn, by rw [hEvWb id, hNotDead]; rfl⟩
    have hNotEmp : emptyChannel (ch.dropClient qEv dead) = false := by
      unfold emptyChannel
      cases hL : (ch.dropClient qEv dead).lockers with
      | nil => simp [hL] at hInNew
      | cons _ _ => simp
    simp only [hNotEmp, Bool.false_eq_true, ↓reduceIte] at hEq
    exact ⟨ch.dropClient qEv dead, hEq, hInNew⟩

theorem clientLost_drain_continues (p : Params) (st : State) (dead : Nat) (live : Client)
    (chW chL chHeld evName liveCh : Bytes) (itDead itLive : Item) (q : QueueData)
    (hMeta : p.metadata (bytes "wait-for") = {})
    (hClients : st.clients = [live])
    (hNe : dead ≠ 0)
    (hIdNe : itDead.id ≠ itLive.id)
    (hQueues : q.queues = [(some dead, [itDead]), (some 0, [itLive])])
    (hJobs : q.jobs = [])
    (hDeadItem : itDead.client = some dead ∧ itDead.phase = .waiting)
    (hLiveItem : itLive.client = some 0 ∧ itLive.phase = .fresh ∧
      itLive.body = .command (mkWaitCmd ['S'] liveCh))
    (hChannels : q.channels = [
      (chW, { waiters := [itDead.id] }),
      (chL, { locked := true, lockers := [itDead.id] }),
      (chHeld, { locked := true })])
    (hChNe3 : chL ≠ chHeld)
    (hLiveChNe1 : liveCh ≠ chL) (hLiveChNe2 : liveCh ≠ chHeld)
    (hEvents : q.eventWaiters = [⟨itDead.id, evName, none, false, none⟩])
    (hFuel : p.fuel = f + 5) :
    let q1 := clientLost q dead
    (∀ name ch, get q1.channels name = some ch →
      ∀ id ∈ ch.waiters ++ ch.lockers, waiterBelongs q1 dead id = false) ∧
    q1.eventWaiters = [] ∧
    get q1.channels chHeld = some { locked := true } ∧
    ∃ final : QState,
      drain p p.fuel ⟨st, q1⟩ ⟨some dead :: (startScan st).keys, false⟩ = .done final ∧
      get final.queue.channels chHeld = some { locked := true } ∧
      (∀ entry ∈ final.queue.queues, entry.2 = []) := by
  have hAtLive : clientAt st (some 0) = some live := by simp [clientAt, hClients]
  have hNEB : (some dead == some 0) = false := by simp [hNe]
  have hIdB' : (itLive.id == itDead.id) = false := by simp [Ne.symm hIdNe]
  obtain ⟨hPF, _, hPC⟩ := phase_ne_waiting
  have hAtDead : itemAt q itDead.id = some itDead := by simp [itemAt, hQueues]
  have hWbDead : waiterBelongs q dead itDead.id = true := by
    simp [waiterBelongs, hAtDead, hDeadItem.1]
  let qEv := clientLostEvents q dead
  have hEvEmpty : qEv.eventWaiters = [] := by
    simp [qEv, clientLostEvents, hEvents, hAtDead, hDeadItem.1, continueItems, changePhase]
  have hEvQ : qEv.queues = [(some dead, [{ itDead with phase := .continued }]), (some 0, [itLive])] := by
    simp [qEv, clientLostEvents, hEvents, hAtDead, hDeadItem.1, continueItems, changePhase, hQueues, Ne.symm hIdNe]
  have hEvWb : waiterBelongs qEv dead itDead.id = true := by
    unfold qEv clientLostEvents
    rw [waiterBelongs_continueItems]
    exact hWbDead
  let q1 := clientLost q dead
  have hQ1Ev : q1.eventWaiters = [] := by
    unfold q1 clientLost clientLostChannels continueItems
    have hFoldEv : ∀ (xs : List Nat) (d : QueueData),
        (xs.foldl (fun acc wid => changePhase acc wid .continued) d).eventWaiters = d.eventWaiters := by
      intro xs; induction xs with
      | nil => intro _; rfl
      | cons _ _ ih => intro d; exact ih _
    rw [hFoldEv]; exact hEvEmpty
  have hQ1Ch : q1.channels = [(chL, { locked := true }), (chHeld, { locked := true })] := by
    unfold q1 clientLost clientLostChannels continueItems
    have hFoldCh : ∀ (xs : List Nat) (d : QueueData),
        (xs.foldl (fun acc wid => changePhase acc wid .continued) d).channels = d.channels := by
      intro xs; induction xs with
      | nil => intro _; rfl
      | cons _ _ ih => intro d; exact ih _
    rw [hFoldCh]
    have hEvCh : qEv.channels = q.channels := by
      simp [qEv, clientLostEvents, continueItems, changePhase, hEvents, hAtDead, hDeadItem.1]
    change qEv.channels.filterMap (fun (name, ch) =>
      let ch' := ch.dropClient qEv dead
      if emptyChannel ch' then none else some (name, ch')) = _
    rw [hEvCh, hChannels]
    simp [Channel.dropClient, hEvWb, emptyChannel]
  have hQ1Queues : q1.queues = [(some dead, [{ itDead with phase := .continued }]), (some 0, [itLive])] := by
    unfold q1 clientLost clientLostChannels continueItems
    have hFoldQ : ∀ (xs : List Nat) (d : QueueData),
        (∀ x ∈ xs, x = itDead.id) →
        d.queues = [(some dead, [{ itDead with phase := .continued }]), (some 0, [itLive])] →
        (xs.foldl (fun acc wid => changePhase acc wid .continued) d).queues =
          [(some dead, [{ itDead with phase := .continued }]), (some 0, [itLive])] := by
      intro xs
      induction xs with
      | nil => intro d _ h; exact h
      | cons x rest ih =>
        intro d hAll hD
        rw [List.foldl_cons]
        apply ih _ (fun y hy => hAll y (List.mem_cons_of_mem _ hy))
        rw [hAll x (List.mem_cons_self ..)]
        simp [changePhase, hD, Ne.symm hIdNe]
    apply hFoldQ
    · intro x hx
      obtain ⟨pair, hP, hIn⟩ := List.mem_flatMap.mp hx
      have hPerm : (qEv.channels.mergeSort (fun a b => bytesLE a.1 b.1)).Perm qEv.channels :=
        List.mergeSort_perm _ _
      have hMem := hPerm.subset hP
      have hEvCh : qEv.channels = q.channels := by
        simp [qEv, clientLostEvents, continueItems, changePhase, hEvents, hAtDead, hDeadItem.1]
      rw [hEvCh, hChannels] at hMem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
      rcases hMem with rfl | rfl | rfl <;> simp at hIn
      · exact hIn.1
      · exact hIn.1
    · exact hEvQ
  have hQ1Jobs : q1.jobs = [] := by
    unfold q1 clientLost clientLostChannels continueItems
    have hFoldJ : ∀ (xs : List Nat) (d : QueueData),
        (xs.foldl (fun acc wid => changePhase acc wid .continued) d).jobs = d.jobs := by
      intro xs; induction xs with
      | nil => intro _; rfl
      | cons _ _ ih => intro d; exact ih _
    rw [hFoldJ]
    simp [qEv, clientLostEvents, continueItems, changePhase, hEvents, hAtDead, hDeadItem.1, hJobs]
  have hHeld1 : get q1.channels chHeld = some { locked := true } := by
    have hB : (chL == chHeld) = false := by simp [hChNe3]
    simp [hQ1Ch, get, hB]
  refine ⟨?_, hQ1Ev, hHeld1, ?_⟩
  · intro name ch hG id hIn
    rw [hQ1Ch] at hG
    simp only [get, List.find?_cons, List.find?_nil] at hG
    cases h1 : (chL == name) <;> cases h2 : (chHeld == name) <;> simp_all
    all_goals subst hG; simp at hIn
  · have hStart : startScan st = ⟨[none, some 0], false⟩ := by simp [startScan, hClients]
    let q2 := setItems q1 (some dead) []
    have hQ2 : q2.queues = [(some dead, []), (some 0, [itLive])] := by
      simp [q2, setItems, hQ1Queues, put]
    have hStep1 : advance p ⟨st, q1⟩ (action p q1 ⟨[some dead, none, some 0], false⟩)
        ⟨[some dead, none, some 0], false⟩ =
        .ok (⟨st, q2⟩, ⟨[some dead, none, some 0], false⟩) := by
      have hAct : action p q1 ⟨[some dead, none, some 0], false⟩ =
          .fire (some dead) { itDead with phase := .continued } [some dead, none, some 0] := by
        unfold action; simp [items, hQ1Queues, get, hPC]
      rw [hAct]
      unfold advance fireItem
      simp [q2, items, hQ1Queues, get]
    have hStep2 : ∃ q3,
        advance p ⟨st, q2⟩ (action p q2 ⟨[some dead, none, some 0], false⟩)
          ⟨[some dead, none, some 0], false⟩ =
          .ok (⟨st, q3⟩, ⟨[some 0], true⟩) ∧
        q3.queues = [(some dead, []), (some 0, [])] ∧
        q3.jobs = [] ∧ get q3.channels chHeld = some { locked := true } := by
      have hAct : action p q2 ⟨[some dead, none, some 0], false⟩ =
          .fire (some 0) itLive [some 0] := by
        unfold action; simp [items, hQ2, get, hNEB, hLiveItem.2.1, hPF]
      rw [hAct]
      let qBegin := guard p st (numbered q2) (some 0) "begin" (contextAt (numbered q2) itLive.context).control
      have hBG := guard_structSame p st (numbered q2) (some 0) "begin" (contextAt (numbered q2) itLive.context).control
      have hNoLiveCh : get qBegin.channels liveCh = none := by
        have hB1 : (chL == liveCh) = false := by simp [Ne.symm hLiveChNe1]
        have hB2 : (chHeld == liveCh) = false := by simp [Ne.symm hLiveChNe2]
        rw [hBG.channels]; change get q1.channels liveCh = none
        simp [hQ1Ch, get, hB1, hB2]
      let d3 := setChannel qBegin liveCh (some { woken := true })
      have hFire := waitFor_fire_step p st q2 0 live itLive ['S'] liveCh d3 .normal
        hMeta hAtLive hLiveItem.1 hLiveItem.2.1 hLiveItem.2.2 rfl (by simp) (fun prep hCl hPar hCmd => by
          change waitFor st qBegin prep = _
          simp [waitFor, hCmd, mkWaitCmd_arg, mkWaitCmd_flags_signal, mkWaitCmd_flag_none, hNoLiveCh, channelStep,
            d3, continueItems, pure, Except.pure])
      let qEnd := guard p st d3 (some 0) "end" (contextAt d3 itLive.context).control
      have hEG := guard_structSame p st d3 (some 0) "end" (contextAt d3 itLive.context).control
      have hEndQ : qEnd.queues = [(some dead, []), (some 0, [itLive])] :=
        hEG.queues.trans (hBG.queues.trans hQ2)
      let q3 := setItems qEnd (some 0) ((items qEnd (some 0)).drop 1)
      have hQ3 : q3.queues = [(some dead, []), (some 0, [])] := by
        simp [q3, setItems, items, hEndQ, get, hNEB, put]
      have hNoIt : itemAt q3 itLive.id = none := by simp [itemAt, hQ3]
      refine ⟨q3, ?_, hQ3, hEG.jobs.trans (hBG.jobs.trans hQ1Jobs), ?_⟩
      · unfold advance; dsimp only
        change (match fireItem p st q2 (some 0) itLive with | _ => _) = _
        rw [hFire]
        change (Except.ok (QState.mk st q3, Scan.mk [some 0] (false || (itLive.phase == .fresh && !((itemAt q3 itLive.id).any (·.phase == .waiting))))) : Except Result _) = _
        rw [hNoIt, hLiveItem.2.1]
        rfl
      · change get qEnd.channels chHeld = some { locked := true }
        rw [hEG.channels]
        dsimp only [d3, setChannel]
        rw [get_put_ne _ liveCh chHeld _ hLiveChNe2, hBG.channels]
        exact hHeld1
    obtain ⟨q3, hA2, hQ3, hJ3, hHeld3⟩ := hStep2
    have hStep3 : advance p ⟨st, q3⟩ (action p q3 ⟨[some 0], true⟩) ⟨[some 0], true⟩ =
        .ok (⟨st, q3⟩, ⟨[none, some 0], false⟩) := by
      have hAct : action p q3 ⟨[some 0], true⟩ = .rescan := by
        unfold action; simp [items, hQ3, get, hNEB]
      rw [hAct]; simp [advance, hStart]
    have hStep4 : advance p ⟨st, q3⟩ (action p q3 ⟨[none, some 0], false⟩)
        ⟨[none, some 0], false⟩ = .error (.done ⟨st, q3⟩) := by
      have hAct : action p q3 ⟨[none, some 0], false⟩ = .stop := by
        unfold action; simp [items, hQ3, get, hNEB, hJ3]
      rw [hAct]; simp [advance, stopped, hQ3]
    refine ⟨⟨st, q3⟩, ?_, hHeld3, ?_⟩
    · rw [hFuel, hStart]
      change drain p (f + 5) ⟨st, q1⟩ ⟨[some dead, none, some 0], false⟩ = .done ⟨st, q3⟩
      simp only [drain, hStep1, hA2, hStep3, hStep4]
    · intro entry hMem
      rw [hQ3] at hMem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
      rcases hMem with rfl | rfl <;> rfl

theorem waiterMatches_cli (st : State) (q : QueueData) (id : Nat) (client : Bytes)
    (cli : isCliWaiter q id = true) : waiterMatches st q id client = false := by
  simp [waiterMatches, cli]

theorem waiterMatches_nonCli (st : State) (q : QueueData) (id : Nat) (client : Bytes)
    (nonCli : isCliWaiter q id = false) :
    waiterMatches st q id client = (waiterName st q id == client) := by
  simp [waiterMatches, nonCli]

end Tmuxspec.Server.Queue
