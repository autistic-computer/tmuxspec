import Tmuxspec.Server.QueueWfPlan

namespace Tmuxspec.Server.Queue

variable {surplus : Option Nat → Nat}

open Parse (bytes)

theorem delegatedEvents_wf {q : QueueData} (wf : q.WellFormed surplus) (p : Params) (st : State)
    (prep : Prepared) (step : Step) (out : QueueData)
    (ran : delegatedEvents p st q prep step = .ok out) :
    out.WellFormed surplus ∧ out.cfgFinished = q.cfgFinished ∧
    (∀ entry ∈ q.queues, ∃ entry' ∈ out.queues, entry'.1 = entry.1 ∧
      (∀ x, entry.2.head? = some x → x.phase = .fresh → entry'.2.head? = some x)) := by
  unfold delegatedEvents at ran
  split at ran
  · simp only [Pure.pure, Except.pure, Except.ok.injEq] at ran
    subst ran
    exact ⟨wf, rfl, fun e he => ⟨e, he, rfl, fun _ h _ => h⟩⟩
  · have hFold : ∀ (evs : List Hooks.Payload) (d : QueueData) (hooks : Bool) (res : QueueData),
        d.WellFormed surplus → evs.foldlM (fun data event => enqueueEvent p step.state data event hooks) d = .ok res →
        res.WellFormed surplus ∧ res.cfgFinished = d.cfgFinished ∧
        (∀ entry ∈ d.queues, ∃ entry' ∈ res.queues, entry'.1 = entry.1 ∧
          (∀ x, entry.2.head? = some x → x.phase = .fresh → entry'.2.head? = some x)) := by
      intro evs
      induction evs with
      | nil =>
        intro d hooks res dwf h
        simp only [List.foldlM_nil, Pure.pure, Except.pure, Except.ok.injEq] at h
        subst h
        exact ⟨dwf, rfl, fun e he => ⟨e, he, rfl, fun _ h _ => h⟩⟩
      | cons ev rest ih =>
        intro d hooks res dwf h
        simp only [List.foldlM_cons, Bind.bind, Except.bind] at h
        cases hStep : enqueueEvent p step.state d ev hooks with
        | error _ => simp [hStep] at h
        | ok mid =>
          simp only [hStep] at h
          obtain ⟨hWf1, hCfg1, hEnt1⟩ := enqueueEvent_wf ((wellFormedWith_none_iff d).mpr dwf) p step.state ev hooks mid hStep
          obtain ⟨hWf2, hCfg2, hEnt2⟩ := ih mid hooks res ((wellFormedWith_none_iff mid).mp hWf1) h
          refine ⟨hWf2, hCfg2.trans hCfg1, fun e he => ?_⟩
          obtain ⟨e1, he1, hk1, hFr1⟩ := hEnt1 e he
          obtain ⟨e2, he2, hk2, hFr2⟩ := hEnt2 e1 he1
          exact ⟨e2, he2, hk2.trans hk1, fun x hx hFr => hFr2 x (hFr1 x hx hFr (by simp)) hFr⟩
    have hSame : StructSame q { monitorFilter step.state q with pendingHooks := none } :=
      ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
    have hWf0 : ({ monitorFilter step.state q with pendingHooks := none } : QueueData).WellFormed surplus :=
      (wellFormedWith_none_iff _).mp (((wellFormedWith_none_iff q).mpr wf).of_structSame hSame)
    obtain ⟨hWfR, hCfgR, hEntR⟩ := hFold _ _ _ out hWf0 ran
    exact ⟨hWfR, hCfgR, fun e he => hEntR e he⟩

theorem finishDelegated_wf {q : QueueData} (wf : q.WellFormed surplus) {key : Option Nat}
    {item : Item} {cmd : Command} (p : Params) (st : State) (prep : Prepared)
    (md : Metadata) (step : Step)
    (hParent : prep.parent = item) (hBody : item.body = .command cmd)
    (hHead : (items q key).head? = some item) (hFresh : item.phase = .fresh)
    (next : QState) (ran : finishDelegated p st q key prep md step = .ok next) :
    next.queue.WellFormed surplus ∧ next.queue.cfgFinished = q.cfgFinished := by
  unfold finishDelegated at ran
  cases hSt : step.status with
  | outside _ => simp [hSt, Bind.bind, Except.bind] at ran
  | ok | error =>
    simp only [hSt, Bind.bind, Except.bind] at ran
    let recQ := recordStep q st prep step
    have hWfRec : recQ.WellFormed surplus :=
      (wellFormedWith_none_iff recQ).mp (recordStep_wf ((wellFormedWith_none_iff q).mpr wf) st prep step)
    have hRecWork : WorkStill q recQ := record_work q st prep step
    have hRecCfg : recQ.cfgFinished = q.cfgFinished := by
      have h1 : (writeCurrent q prep.parent.context step.current
          (step.current.bind (saveContextTarget step.state))).cfgFinished = q.cfgFinished := by
        cases step.current <;> rfl
      have h2 := (foldl_structSame step.lines (fun d line => print st d prep.client line)
        (writeCurrent q prep.parent.context step.current (step.current.bind (saveContextTarget step.state)))
        (fun d line => print_structSame st d prep.client line)).cfgFinished
      unfold recQ recordStep
      cases step.error with
      | none =>
        simp only [Option.elim]
        split
        · exact (reply_structSame _ _ _).cfgFinished.trans (h2.trans h1)
        · exact h2.trans h1
      | some msg =>
        simp only [Option.elim, Option.isNone_some, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        exact (error_structSame st _ _ _ _).cfgFinished.trans (h2.trans h1)
    cases hDel : delegatedEvents p st recQ prep step with
    | error _ => simp [recQ, hDel] at ran
    | ok d1 =>
      simp only [recQ, hDel] at ran
      obtain ⟨hWf1, hCfg1, hEnt1⟩ := delegatedEvents_wf hWfRec p st prep step d1 hDel
      have hHd1 : (items d1 key).head? = some item := by
        cases hGq : get q.queues key with
        | none => simp [items, hGq] at hHead
        | some list =>
          have hMem := (get_eq_some_iff_mem q.queues wf.queueKeys key list).mp hGq
          obtain ⟨e', he', hk', hFr⟩ := hEnt1 (key, list) (hRecWork.queues.symm ▸ hMem)
          have hGe' := get_of_mem_fst hWf1.queueKeys he' hk'
          simp only [items, hGq, Option.getD_some] at hHead
          simp only [items, hGe', Option.getD_some]
          exact hFr item hHead hFresh
      have hFoldExtra : ∀ (names : List Bytes) (d : QueueData) (res : QueueData),
          d.WellFormed surplus → (items d key).head? = some item →
          names.foldlM (fun q name => fireCommandHook p step.state q prep name (eventTarget p st prep step name q) prep.client) d = .ok res →
          res.WellFormed surplus ∧ res.cfgFinished = d.cfgFinished ∧ (items res key).head? = some item := by
        intro names
        induction names with
        | nil =>
          intro d res dwf hHd h
          simp only [List.foldlM_nil, Pure.pure, Except.pure, Except.ok.injEq] at h
          subst h; exact ⟨dwf, rfl, hHd⟩
        | cons nm rest ih =>
          intro d res dwf hHd h
          simp only [List.foldlM_cons, Bind.bind, Except.bind] at h
          cases hF : fireCommandHook p step.state d prep nm (eventTarget p st prep step nm d) prep.client with
          | error _ => simp [hF] at h
          | ok mid =>
            simp only [hF] at h
            obtain ⟨hWfM, hCfgM, hEntM⟩ := fireCommandHook_wf_head ((wellFormedWith_none_iff d).mpr dwf)
              p step.state prep nm (eventTarget p st prep step nm d) prep.client mid hF
            have hHdM : (items mid key).head? = some item := by
              cases hGd : get d.queues key with
              | none => simp [items, hGd] at hHd
              | some l =>
                have hMem := (get_eq_some_iff_mem d.queues dwf.queueKeys key l).mp hGd
                obtain ⟨e', he', hk', _, hFr⟩ := hEntM (key, l) hMem
                have hGe' := get_of_mem_fst hWfM.queueKeys he' hk'
                simp only [items, hGd, Option.getD_some] at hHd
                simp only [items, hGe', Option.getD_some]
                exact hFr item hHd hFresh (by simp)
            obtain ⟨hWfR, hCfgR, hHdR⟩ := ih mid res ((wellFormedWith_none_iff mid).mp hWfM) hHdM h
            exact ⟨hWfR, hCfgR.trans hCfgM, hHdR⟩
      let automatic := bytes "after-" ++ prep.command.name
      let extra0 := step.events.filter fun name =>
        name != bytes "command-error" && (!md.afterHook || name != automatic)
      let extra := if p.literalCaller then extra0.filter ((bytes "after-").isPrefixOf ·) else extra0
      have afterEx : ∀ (pane : Option Nat) (disp : Disposition), (disp == .wait) = pane.isSome →
          (Except.bind (extra.foldlM (fun q name =>
              fireCommandHook p step.state q prep name (eventTarget p st prep step name q) prep.client) d1)
            (fun q => Except.bind (finish p step.state (registerPaneWait q prep.parent.id pane) key prep md disp) fun q =>
              if !p.literalCaller then pure ⟨step.state, q⟩
              else
                let q := if q.capture && (clientAt step.state prep.parent.client).isNone then
                  guard p st q prep.parent.client (if disp == .error then "error" else "end")
                    (contextAt q prep.parent.context).control else q
                pure ⟨step.state, if q.pendingNotices.isEmpty then q
                  else { q with notices := q.notices ++ q.pendingNotices, pendingNotices := [] }⟩)) = .ok next →
          next.queue.WellFormed surplus ∧ next.queue.cfgFinished = q.cfgFinished := by
        intro pane disp mode hRun
        cases hEx : extra.foldlM (fun q name => fireCommandHook p step.state q prep name (eventTarget p st prep step name q) prep.client) d1 with
        | error _ => simp [hEx, Except.bind] at hRun
        | ok d2 =>
          simp only [hEx, Except.bind] at hRun
          obtain ⟨hWf2, hCfg2, hHd2⟩ := hFoldExtra _ d1 d2 hWf1 hHd1 hEx
          cases hFin : finish p step.state (registerPaneWait d2 prep.parent.id pane) key prep md disp with
          | error _ => simp [hFin, Except.bind] at hRun
          | ok d3 =>
            simp only [hFin, Except.bind] at hRun
            have hWfD2 : (registerPaneWait d2 prep.parent.id pane).WellFormedWith
                (if disp == .wait then some prep.parent.id else none) surplus := by
              rw [mode, hParent]
              have wfWait := registerPaneWait_wf hWf2 pane hHd2 hFresh hBody
              cases pane <;> exact wfWait
            obtain ⟨hWf3, hCfg3⟩ := finish_wf p step.state key prep md disp item cmd
              hWfD2 hParent hBody hHd2 (fun _ => hFresh) d3 hFin
            have hCfgAll : d3.cfgFinished = q.cfgFinished := hCfg3.trans (hCfg2.trans (hCfg1.trans hRecCfg))
            split at hRun
            · simp only [Pure.pure, Except.pure, Except.ok.injEq] at hRun
              subst hRun
              exact ⟨hWf3, hCfgAll⟩
            · simp only [Pure.pure, Except.pure, Except.ok.injEq] at hRun
              subst hRun
              let d4 := if d3.capture && (clientAt step.state prep.parent.client).isNone then
                guard p st d3 prep.parent.client (if disp == .error then "error" else "end") (contextAt d3 prep.parent.context).control else d3
              have hs4 : StructSame d3 d4 := by
                dsimp only [d4]
                split
                · exact guard_structSame p st d3 _ _ _
                · exact StructSame.refl d3
              have hs5 : StructSame d4 (if d4.pendingNotices.isEmpty then d4
                  else { d4 with notices := d4.notices ++ d4.pendingNotices, pendingNotices := [] }) := by
                split <;> exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
              have s := hs4.trans hs5
              exact ⟨(wellFormedWith_none_iff _).mp (((wellFormedWith_none_iff d3).mpr hWf3).of_structSame s),
                s.cfgFinished.trans hCfgAll⟩
      refine afterEx _ _ ?_ ran
      first
      | rw [splitWaitPane_error st prep step hSt]
        rfl
      | cases splitWaitPane st prep step <;> rfl

theorem runDelegated_wf {q : QueueData} (wf : q.WellFormed surplus) (safe : QueueSafe p)
    {key : Option Nat} {item : Item} {cmd : Command} (st : State) (prep : Prepared)
    (inv : Invocation) (md : Metadata)
    (hParent : prep.parent = item) (hBody : item.body = .command cmd)
    (hHead : (items q key).head? = some item) (hFresh : item.phase = .fresh)
    (next : QState) (ran : runDelegated p st q key prep inv md = .ok next) :
    next.queue.WellFormed surplus ∧ next.queue.cfgFinished = q.cfgFinished := by
  unfold runDelegated at ran
  dsimp only at ran
  have hTakeRestore : ∀ (data : QueueData),
      StructSame (takeCommandDone p q key).1 data →
      StructSame q ((takeCommandDone p q key).2.elim data (fun it => setItems data key (items data key ++ [it]))) := by
    intro data hs
    unfold takeCommandDone at hs ⊢
    by_cases hMode : (p.literalCaller && key.isNone && p.execQueued.isSome)
    · simp only [hMode, ↓reduceIte] at hs ⊢
      cases hLast : (items q key).getLast? with
      | none =>
        simp only [hLast] at hs ⊢
        exact hs
      | some lastIt =>
        simp only [hLast] at hs ⊢
        cases hLB : lastIt.body with
        | command _ =>
          simp only [hLB] at hs ⊢
          exact hs
        | callback cb =>
          cases cb with
          | commandDone =>
            simp only [hLB, Option.elim] at hs ⊢
            have hGet : get q.queues key = some (items q key) := by
              cases hG : get q.queues key with
              | none => simp [items, hG] at hLast
              | some l => simp [items, hG]
            have hRejoin : (items q key).dropLast ++ [lastIt] = items q key := by
              have aux : ∀ (l : List Item) (x : Item), l.getLast? = some x → l.dropLast ++ [x] = l := by
                intro l
                induction l with
                | nil => intro x h; simp at h
                | cons a as ih =>
                  intro x h
                  cases as with
                  | nil => simp at h; subst h; simp
                  | cons b bs =>
                    simp only [List.getLast?_cons_cons] at h
                    simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil b bs), List.cons_append]
                    exact congrArg (a :: ·) (ih x h)
              exact aux (items q key) lastIt hLast
            have hQ1 : items data key = (items q key).dropLast := by
              simp [items, hs.queues, setItems, get_put_same]
            have hQ2 : (setItems data key (items data key ++ [lastIt])).queues = q.queues := by
              simp [setItems, hs.queues, hQ1, hRejoin, put_put_same, put_get_same _ _ _ hGet]
            exact ⟨⟨hQ2, hs.jobs, hs.channels, hs.depth, hs.eventWaiters⟩,
              hs.contexts, hs.nextId, hs.cfgFinished⟩
          | _ =>
            simp only [hLB] at hs ⊢
            exact hs
    · simp only [hMode, Bool.false_eq_true, ↓reduceIte] at hs ⊢
      exact hs
  cases hDel : delegated p st (takeCommandDone p q key).1 prep inv with
  | none => simp [hDel] at ran
  | some pair =>
    obtain ⟨step, data⟩ := pair
    simp only [hDel] at ran
    have hDelSafe : StructSame (takeCommandDone p q key).1 data := by
      unfold delegated at hDel
      cases hEq : p.execQueued with
      | none =>
        simp only [hEq] at hDel
        cases hEx : p.exec st inv prep.command.argv with
        | none => simp [hEx] at hDel
        | some s =>
          simp only [hEx, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hDel
          obtain ⟨_, rfl⟩ := hDel
          exact StructSame.refl _
      | some exec =>
        simp only [hEq] at hDel
        obtain ⟨hW, hC, hN, hCfg⟩ := safe exec hEq st _ prep inv step data hDel
        exact ⟨hW, hC, hN, hCfg⟩
    have hRestored := hTakeRestore data hDelSafe
    have hWfR : ((takeCommandDone p q key).2.elim data (fun it => setItems data key (items data key ++ [it]))).WellFormed surplus :=
      (wellFormedWith_none_iff _).mp (((wellFormedWith_none_iff q).mpr wf).of_structSame hRestored)
    have hHdR : (items ((takeCommandDone p q key).2.elim data (fun it => setItems data key (items data key ++ [it]))) key).head? = some item := by
      rw [items, hRestored.queues]; exact hHead
    obtain ⟨hWfF, hCfgF⟩ := finishDelegated_wf hWfR p st prep md step hParent hBody hHdR hFresh next ran
    exact ⟨hWfF, hCfgF.trans hRestored.cfgFinished⟩

theorem fireCommand_wf {q : QueueData} (wf : q.WellFormed surplus) (safe : QueueSafe p)
    (hCfg : q.cfgFinished = true) {key : Option Nat} {item : Item} {cmd : Command}
    (st : State) (hBody : item.body = .command cmd)
    (hHead : (items q key).head? = some item) (hFresh : item.phase = .fresh)
    (next : QState) (ran : fireCommand p st q key item cmd = .ok next) :
    next.queue.WellFormed surplus ∧ next.queue.cfgFinished = q.cfgFinished := by
  unfold fireCommand at ran
  dsimp only at ran
  let gq := guard p st q item.client "begin" (contextAt q item.context).control
  have hGS : StructSame q gq := guard_structSame p st q _ _ _
  cases hPrep : prepare p st gq item cmd (p.metadata cmd.name) with
  | error e => simp [gq, hPrep, Except.bind] at ran
  | ok det =>
    obtain ⟨q1, prep, inv, failed⟩ := det
    simp only [gq, hPrep, Except.bind] at ran
    obtain ⟨hPS, hParent, hCmd⟩ := prepare_structSame p st gq item cmd (p.metadata cmd.name) (q1, prep, inv, failed) hPrep
    have hAllS := hGS.trans hPS
    have hWf1 : q1.WellFormed surplus := (wellFormedWith_none_iff q1).mp (((wellFormedWith_none_iff q).mpr wf).of_structSame hAllS)
    have hCfg1 : q1.cfgFinished = true := hAllS.cfgFinished.trans hCfg
    have hHd1 : (items q1 key).head? = some item := by rw [items, hAllS.queues]; exact hHead
    cases failed with
    | true =>
      simp only [↓reduceIte, Except.bind, enact] at ran
      cases hFin : finish p st q1 key prep (p.metadata cmd.name) .error with
      | error e => simp [hFin, Except.map] at ran
      | ok out =>
        simp only [hFin, Except.map, Except.ok.injEq] at ran
        subst ran
        obtain ⟨hWfF, hCfgF⟩ := finish_wf p st key prep (p.metadata cmd.name) .error item cmd
          ((wellFormedWith_none_iff q1).mpr hWf1) hParent hBody hHd1 (fun _ => hFresh) out hFin
        exact ⟨hWfF, hCfgF.trans hAllS.cfgFinished⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at ran
      cases hPl : plan p st q1 prep with
      | error e => simp [hPl, Except.bind] at ran
      | ok choice =>
        simp only [hPl, Except.bind] at ran
        cases choice with
        | delegate =>
          obtain ⟨hWfD, hCfgD⟩ := runDelegated_wf hWf1 safe st prep inv (p.metadata cmd.name)
            hParent hBody hHd1 hFresh next ran
          exact ⟨hWfD, hCfgD.trans hAllS.cfgFinished⟩
        | complete data disp =>
          simp only [enact] at ran
          obtain ⟨hWfP, hCfgP, hHdP, hFrP⟩ := plan_wf hWf1 hCfg1 p st prep hParent hBody hHd1 hFresh data disp hPl
          cases hFin : finish p st data key prep (p.metadata cmd.name) disp with
          | error e => simp [hFin, Except.map] at ran
          | ok out =>
            simp only [hFin, Except.map, Except.ok.injEq] at ran
            subst ran
            obtain ⟨hWfF, hCfgF⟩ := finish_wf p st key prep (p.metadata cmd.name) disp item cmd
              hWfP hParent hBody hHdP hFrP out hFin
            exact ⟨hWfF, hCfgF.trans (hCfgP.trans hAllS.cfgFinished)⟩

theorem fireItem_wf_withCommand {q : QueueData} (wf : q.WellFormed surplus) {key : Option Nat} {item : Item}
    (st : State) (hHead : (items q key).head? = some item) (notWaiting : item.phase ≠ .waiting)
    (next : QState) (ran : fireItem p st q key item = .ok next)
    (commandWf : ∀ cmd, item.body = .command cmd → item.phase = .fresh →
      ¬(item.client.isSome && (clientAt st item.client).isNone) = true →
      fireCommand p st (numbered q) key item cmd = .ok next →
      next.queue.WellFormed surplus ∧ next.queue.cfgFinished = q.cfgFinished) :
    next.queue.WellFormed surplus ∧ next.queue.cfgFinished = q.cfgFinished := by
  cases hPh : item.phase with
  | waiting => exact (notWaiting hPh).elim
  | continued =>
    simp only [fireItem, hPh, Except.ok.injEq] at ran
    subst ran
    cases hList : items q key with
    | nil => simp [hList] at hHead
    | cons hd tl =>
      simp only [hList, List.head?_cons, Option.some.injEq] at hHead
      rw [hHead] at hList
      obtain ⟨_, _, _, _, _, hMem⟩ := head_pending_mem wf (by simp [hList] : (items q key).head? = some item)
      obtain ⟨cmd, hBody⟩ := wf.nonFreshCommand item hMem (by simp [hPh])
      exact ⟨dropHead_nonSource_wf wf key item tl tl hList notWaiting
        (fun owner eq => by rw [hBody] at eq; cases eq) (List.Sublist.refl _) (fun _ => rfl), rfl⟩
  | fresh =>
    let qNum := numbered q
    have hNumS : StructSame q qNum := numbered_structSame q
    have hWfN : qNum.WellFormed surplus := (wellFormedWith_none_iff qNum).mp (((wellFormedWith_none_iff q).mpr wf).of_structSame hNumS)
    cases hBody : item.body with
    | command cmd =>
      simp only [fireItem, hPh, hBody] at ran
      split at ran
      · simp only [Except.ok.injEq] at ran
        subst ran
        cases hList : items qNum key with
        | nil =>
          have hEmpty : items q key = [] := by rw [items, ← hNumS.queues]; exact hList
          simp [hEmpty] at hHead
        | cons hd tl =>
          have hEqHd : hd = item := by
            have : (items qNum key).head? = some item := by rw [items, hNumS.queues]; exact hHead
            simp only [hList, List.head?_cons, Option.some.injEq] at this
            exact this
          rw [hEqHd] at hList
          change (setItems qNum key (prune item.group ((items qNum key).drop 1))).WellFormed surplus ∧
            (setItems qNum key (prune item.group ((items qNum key).drop 1))).cfgFinished = q.cfgFinished
          rw [hList]
          simp only [List.drop_succ_cons, List.drop_zero]
          exact ⟨dropHead_nonSource_wf hWfN key item tl (prune item.group tl) hList notWaiting
            (fun owner eq => by rw [hBody] at eq; cases eq) (prune_sublist _ _) (prune_countsSource _ _), rfl⟩
      · rename_i live
        exact commandWf cmd hBody hPh live ran
    | callback cb =>
      simp only [fireItem, hPh, hBody] at ran
      cases hCb : runCallback p st qNum item cb with
      | error e =>
        change (Except.map (fun q => QState.mk st (setItems q key ((items q key).drop 1)))
          (runCallback p st qNum item cb)) = .ok next at ran
        simp [hCb, Except.map] at ran
      | ok qAfter =>
        change (Except.map (fun q => QState.mk st (setItems q key ((items q key).drop 1)))
          (runCallback p st qNum item cb)) = .ok next at ran
        simp only [hCb, Except.map, Except.ok.injEq] at ran
        obtain rfl : next = { state := st, queue := setItems qAfter key ((items qAfter key).drop 1) } := ran.symm
        have finishNonSource : StructSame qNum qAfter →
            (∀ owner, item.body ≠ .callback (.sourceComplete owner)) →
            (setItems qAfter key ((items qAfter key).drop 1)).WellFormed surplus ∧
            (setItems qAfter key ((items qAfter key).drop 1)).cfgFinished = q.cfgFinished := by
          intro hCbSame hNotSrc
          have hWfA : qAfter.WellFormed surplus := (wellFormedWith_none_iff qAfter).mp (((wellFormedWith_none_iff qNum).mpr hWfN).of_structSame hCbSame)
          have hHdA : (items qAfter key).head? = some item := by
            rw [items, hCbSame.queues, hNumS.queues]; exact hHead
          cases hList : items qAfter key with
          | nil => simp [hList] at hHdA
          | cons hd tl =>
            simp only [hList, List.head?_cons, Option.some.injEq] at hHdA
            rw [hHdA] at hList
            rw [hHdA]
            simp only [List.drop_succ_cons, List.drop_zero]
            exact ⟨dropHead_nonSource_wf hWfA key item tl tl hList notWaiting hNotSrc (List.Sublist.refl _) (fun _ => rfl), hCbSame.cfgFinished⟩
        cases cb with
        | noop =>
          unfold runCallback at hCb; cases hCb
          exact finishNonSource (StructSame.refl _) (fun _ eq => by rw [hBody] at eq; cases eq)
        | print line =>
          unfold runCallback at hCb; cases hCb
          exact finishNonSource (print_structSame st qNum item.client line) (fun _ eq => by rw [hBody] at eq; cases eq)
        | parseError msg ctrl =>
          have hCbSame : StructSame qNum qAfter := by
            cases ctrl with
            | true =>
              simp only [runCallback, Except.ok.injEq] at hCb
              subst hCb
              let g1 := guard p st qNum item.client "begin" true
              let g2 := if (clientAt st item.client).any (·.control) then
                  controlLine g1 item.client (bytes "parse error: " ++ msg)
                else g1
              have s1 : StructSame qNum g1 := guard_structSame p st qNum item.client "begin" true
              have s2 : StructSame g1 g2 := by
                dsimp only [g2]
                split
                · exact controlLine_structSame g1 item.client _
                · exact StructSame.refl g1
              have s3 : StructSame g2 (if g2.capture then { g2 with replies := g2.replies ++ [(item.client, .error (some msg))] } else g2) := by
                split <;> exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
              exact ((s1.trans s2).trans s3).trans (guard_structSame p st _ item.client "error" true)
            | false =>
              simp only [runCallback] at hCb
              split at hCb
              · cases hCb; exact reply_structSame _ _ _
              · split at hCb
                · cases hCb
                · split at hCb
                  · cases hCb; exact StructSame.refl _
                  · cases hCb; exact error_structSame st qNum item.client none msg
          exact finishNonSource hCbSame (fun _ eq => by rw [hBody] at eq; cases eq)
        | commandDone =>
          have hCbSame : StructSame qNum qAfter := by
            unfold runCallback at hCb
            cases hCb
            let diagnosed := qNum.replies.any (fun
              | (none, .error (some _)) => true
              | _ => false)
            have s1 : StructSame qNum (if qNum.cliSourceFailed && !diagnosed then reply qNum none (.error (some [])) else qNum) := by
              split
              · exact reply_structSame _ _ _
              · exact StructSame.refl _
            exact s1.trans ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
          exact finishNonSource hCbSame (fun _ eq => by rw [hBody] at eq; cases eq)
        | sourceComplete owner =>
          unfold runCallback at hCb
          simp only [Except.ok.injEq] at hCb
          let printCause := fun (data : QueueData) cause =>
            if (clientAt st item.client).any (·.control) then
              controlLine data item.client (bytes "%config-error " ++ cause)
            else print st data item.client cause
          let printed := qNum.causes.foldl printCause qNum
          have hPrS : StructSame qNum printed :=
            foldl_structSame qNum.causes printCause qNum fun d cause => by
              unfold printCause
              split
              · exact controlLine_structSame d item.client _
              · exact print_structSame st d item.client cause
          have hWfP : printed.WellFormed surplus :=
            (wellFormedWith_none_iff printed).mp (((wellFormedWith_none_iff qNum).mpr hWfN).of_structSame hPrS)
          have hHdP : (items printed key).head? = some item := by
            rw [items, hPrS.queues, hNumS.queues]; exact hHead
          cases hList : items printed key with
          | nil => simp [hList] at hHdP
          | cons hd tl =>
            simp only [hList, List.head?_cons, Option.some.injEq] at hHdP
            rw [hHdP] at hList
            have hGet : get printed.queues key = some (item :: tl) := by
              unfold items at hList
              cases h : get printed.queues key <;> simp_all
            obtain ⟨segPre, segPost, hOldAll, hNewAll⟩ := put_flatMap_segment printed.queues key tl
            have hOldItems : printed.allItems = segPre ++ (item :: tl) ++ segPost := by
              unfold QueueData.allItems; rw [hOldAll, hGet]; rfl
            have hNewItems : (setItems printed key tl).allItems = segPre ++ tl ++ segPost := hNewAll
            have hDropWf : (setItems { printed with causes := [], sourceDepth := put printed.sourceDepth owner ((get printed.sourceDepth owner).getD 0 - 1) } key tl).WellFormed surplus := by
              have hDecWf : ({ printed with causes := [], sourceDepth := put printed.sourceDepth owner ((get printed.sourceDepth owner).getD 0 - 1) } : QueueData).WellFormed surplus →
                  True := fun _ => trivial
              have hSameDrop : setItems { printed with causes := [], sourceDepth := put printed.sourceDepth owner ((get printed.sourceDepth owner).getD 0 - 1) } key tl =
                  { setItems printed key tl with causes := [], sourceDepth := put printed.sourceDepth owner ((get printed.sourceDepth owner).getD 0 - 1) } := rfl
              rw [hSameDrop]
              have hCore := dropHead_wf hWfP key item tl tl hList notWaiting (List.Sublist.refl _)
              have hNotW : ∀ x ∈ item :: tl, x.phase ≠ .waiting := by
                have hMemK := (get_eq_some_iff_mem printed.queues hWfP.queueKeys key (item :: tl)).mp hGet
                intro x hx
                rcases List.mem_cons.mp hx with rfl | htl
                · exact notWaiting
                · have := hWfP.tailFresh (key, item :: tl) hMemK x (by simpa using htl); simp [this]
              have hSubAll : (setItems printed key tl).allItems.Sublist printed.allItems := by
                rw [hNewItems, hOldItems]
                exact ((List.sublist_cons_self item tl).append_left segPre).append_right segPost
              have hDist : ((setItems printed key tl).allItems.map Item.id).Nodup :=
                (hSubAll.map Item.id).nodup hWfP.distinct
              have hRet : ∀ id x, itemAt printed id = some x → x.phase = .waiting → itemAt (setItems printed key tl) id = some x := by
                intro id x hat hW
                obtain ⟨hM, hid⟩ := (itemAt_eq_some_iff printed hWfP.distinct id x).mp hat
                apply (itemAt_eq_some_iff _ hDist id x).mpr
                refine ⟨?_, hid⟩
                rw [hOldItems] at hM; rw [hNewItems]
                rcases List.mem_append.mp hM with hL | hR
                · rcases List.mem_append.mp hL with hPre | hMid
                  · exact List.mem_append_left _ (List.mem_append_left _ hPre)
                  · exact (hNotW x hMid hW).elim
                · exact List.mem_append_right _ hR
              refine ⟨hDist, fun x hx c hb => hWfP.contexts x (hSubAll.subset hx) c hb,
                fun n c hg id hid => let ⟨x, ha, hw⟩ := hWfP.waiters n c hg id hid; ⟨x, hRet id x ha hw, hw⟩,
                fun j hj hb => let ⟨x, ha, hw⟩ := hWfP.foreground j hj hb; ⟨x, hRet _ x ha hw, hw⟩,
                ?_,
                fun w hw => let ⟨x, ha, hw⟩ := hWfP.events w hw; ⟨x, hRet _ x ha hw, hw⟩,
                put_keys_nodup printed.queues key tl hWfP.queueKeys, hWfP.channelKeys,
                fun x hx => hWfP.idBound x (hSubAll.subset hx), hWfP.jobIds, hWfP.jobBound, hWfP.jobContexts,
                ?_, fun x hx hnf => hWfP.nonFreshCommand x (hSubAll.subset hx) hnf, hWfP.uniqueWaits, ?_⟩
              · intro k
                have hCnt : printed.allItems.countP (sourceCallbackFor k) =
                    (setItems printed key tl).allItems.countP (sourceCallbackFor k) + (if owner == k then 1 else 0) := by
                  rw [hOldItems, hNewItems]
                  simp [List.countP_append, List.countP_cons, sourceCallbackFor, hBody]
                  omega
                by_cases hEq : owner = k
                · subst hEq
                  simp only [get_put_same, Option.getD_some]
                  rw [hWfP.sourceDepth]
                  unfold QueueData.openSources
                  rw [hCnt]
                  simp only [beq_self_eq_true, ↓reduceIte]
                  change (printed.jobs.countP (sourceJobFor owner) +
                    ((setItems printed key tl).allItems.countP (sourceCallbackFor owner) + 1) + surplus owner) - 1 =
                    printed.jobs.countP (sourceJobFor owner) +
                    (setItems printed key tl).allItems.countP (sourceCallbackFor owner) + surplus owner
                  omega
                · simp only [get_put_ne _ owner k _ hEq]
                  rw [hWfP.sourceDepth]
                  unfold QueueData.openSources
                  rw [hCnt]
                  simp only [hEq, beq_iff_eq, ↓reduceIte, Nat.add_zero]
                  rfl
              · intro e he x hx
                have hMemK := (get_eq_some_iff_mem printed.queues hWfP.queueKeys key (item :: tl)).mp hGet
                rcases put_mem_nodup printed.queues hWfP.queueKeys key tl e he with rfl | ⟨hOldE, _⟩
                · exact hWfP.tailFresh (key, item :: tl) hMemK x (by simpa using List.mem_of_mem_drop hx)
                · exact hWfP.tailFresh e hOldE x hx
              · intro j hj b hw
                obtain ⟨hbg, e, he, ⟨x1, hx1, hid1⟩, ⟨x2, hx2, hid2⟩⟩ := hWfP.sourceJobs j hj b hw
                have hNeKey : e.1 ≠ key := by
                  intro hEq
                  have h1 := (get_eq_some_iff_mem printed.queues hWfP.queueKeys e.1 e.2).mpr he
                  rw [hEq, hGet] at h1
                  have hEqL : e.2 = item :: tl := Option.some.inj h1.symm
                  obtain ⟨xW, hAtW, hPW⟩ := hWfP.foreground j hj hbg
                  have hx1M : x1 ∈ printed.allItems := (mem_allItems_iff printed x1).mpr ⟨e, he, hx1⟩
                  obtain ⟨hxWM, hxWId⟩ := (itemAt_eq_some_iff printed hWfP.distinct _ xW).mp hAtW
                  have hSameX : x1 = xW := mem_allItems_unique_id printed hWfP.distinct hx1M hxWM (hid1.trans hxWId.symm)
                  subst hSameX
                  rw [hEqL] at hx1
                  exact hNotW x1 hx1 hPW
                exact ⟨hbg, e, put_mem_ne printed.queues key tl e he hNeKey, ⟨x1, hx1, hid1⟩, ⟨x2, hx2, hid2⟩⟩
            have hAftEq : qAfter = { printed with causes := [], sourceDepth := put printed.sourceDepth owner ((get printed.sourceDepth owner).getD 0 - 1) } := hCb.symm
            change (setItems qAfter key ((items qAfter key).drop 1)).WellFormed surplus ∧
              (setItems qAfter key ((items qAfter key).drop 1)).cfgFinished = q.cfgFinished
            rw [hAftEq]
            have hItEq : items { printed with causes := [], sourceDepth := put printed.sourceDepth owner ((get printed.sourceDepth owner).getD 0 - 1) } key = item :: tl := hList
            rw [hItEq]
            simp only [List.drop_succ_cons, List.drop_zero]
            exact ⟨hDropWf, hPrS.cfgFinished⟩

theorem fireItem_wf {q : QueueData} (wf : q.WellFormed surplus) (safe : QueueSafe p)
    (hCfg : q.cfgFinished = true) {key : Option Nat} {item : Item}
    (st : State) (hHead : (items q key).head? = some item) (notWaiting : item.phase ≠ .waiting)
    (next : QState) (ran : fireItem p st q key item = .ok next) :
    next.queue.WellFormed surplus ∧ next.queue.cfgFinished = q.cfgFinished := by
  apply fireItem_wf_withCommand wf st hHead notWaiting next ran
  intro cmd body fresh _ fire
  have numberedSame := numbered_structSame q
  have wfNum := (wellFormedWith_none_iff (numbered q)).mp (((wellFormedWith_none_iff q).mpr wf).of_structSame numberedSame)
  exact fireCommand_wf wfNum safe (numberedSame.cfgFinished.trans hCfg) st body
    (by rw [items, numberedSame.queues]; exact hHead) fresh next fire

theorem completeSourceFile_wf {pending : Option Nat} {q : QueueData}
    {sd : List (Option Nat × Nat)}
    (wf : ({ q with sourceDepth := sd } : QueueData).WellFormedWith pending surplus)
    (p : Params) (st : State) (prep : Prepared)
    (batch : SourceBatch) (path : Bytes) (out : QueueData × SourceBatch)
    (ran : completeSourceFile p st prep q batch path = .ok out) :
    ({ out.1 with sourceDepth := sd } : QueueData).WellFormedWith pending surplus ∧
    out.1.sourceDepth = q.sourceDepth ∧ out.1.jobs = q.jobs ∧
    out.1.channels = q.channels ∧ out.1.eventWaiters = q.eventWaiters ∧
    out.1.cfgFinished = q.cfgFinished ∧ q.nextId ≤ out.1.nextId ∧
    (∀ cid, (get q.contexts cid).isSome = true → (get out.1.contexts cid).isSome = true) ∧
    (∀ entry ∈ q.queues, ∃ entry' ∈ out.1.queues,
      entry'.1 = entry.1 ∧ (∀ x ∈ entry.2, x ∈ entry'.2) ∧
      (∀ x, entry.2.head? = some x → entry'.2.head? = some x)) ∧
    (∀ entry ∈ q.queues, (∃ x ∈ entry.2, x.id = batch.tail) →
      ∃ entry' ∈ out.1.queues, entry'.1 = entry.1 ∧
        (∀ x ∈ entry.2, x ∈ entry'.2) ∧ (∃ y ∈ entry'.2, y.id = out.2.tail)) := by
  have fromStruct : ∀ {d : QueueData}, StructSame q d →
      ({ d with sourceDepth := sd } : QueueData).WellFormedWith pending surplus ∧
      d.sourceDepth = q.sourceDepth ∧ d.jobs = q.jobs ∧
      d.channels = q.channels ∧ d.eventWaiters = q.eventWaiters ∧
      d.cfgFinished = q.cfgFinished ∧ q.nextId ≤ d.nextId ∧
      (∀ cid, (get q.contexts cid).isSome = true → (get d.contexts cid).isSome = true) ∧
      (∀ entry ∈ q.queues, ∃ entry' ∈ d.queues,
        entry'.1 = entry.1 ∧ (∀ x ∈ entry.2, x ∈ entry'.2) ∧
        (∀ x, entry.2.head? = some x → entry'.2.head? = some x)) ∧
      (∀ entry ∈ q.queues, (∃ x ∈ entry.2, x.id = batch.tail) →
        ∃ entry' ∈ d.queues, entry'.1 = entry.1 ∧
          (∀ x ∈ entry.2, x ∈ entry'.2) ∧ (∃ y ∈ entry'.2, y.id = batch.tail)) := by
    intro d s
    have sSD : StructSame { q with sourceDepth := sd } { d with sourceDepth := sd } :=
      ⟨⟨s.queues, s.jobs, s.channels, rfl, s.eventWaiters⟩, s.contexts, s.nextId, s.cfgFinished⟩
    exact ⟨wf.of_structSame sSD, s.depth, s.jobs, s.channels, s.eventWaiters, s.cfgFinished,
      by rw [s.nextId]; exact Nat.le_refl _, fun cid h => by rwa [s.contexts],
      fun e he => ⟨e, s.queues.symm ▸ he, rfl, fun _ h => h, fun _ h => h⟩,
      fun e he h => ⟨e, s.queues.symm ▸ he, rfl, fun _ h => h, h⟩⟩
  unfold completeSourceFile at ran
  dsimp only at ran
  split at ran
  · simp only [Pure.pure, Except.pure, Except.ok.injEq] at ran
    subst ran
    exact fromStruct (error_structSame st q prep.parent.client (some prep.command) (bytes "Bad file descriptor: -"))
  · cases hRead : readSource p st prep.client path with
    | none => simp [hRead] at ran
    | some result =>
      simp only [hRead] at ran
      cases result with
      | error cause =>
        simp only [Pure.pure, Except.pure, Except.ok.injEq] at ran
        subst ran
        exact fromStruct (error_structSame st q prep.parent.client (some prep.command) _)
      | ok text =>
        dsimp only at ran
        split at ran
        · simp only [Pure.pure, Except.pure, Except.ok.injEq] at ran
          subst ran
          exact fromStruct (StructSame.refl q)
        · let basePctx := withParseFormat p st q (p.parseContext st { client := prep.client, current := prep.target } prep.target) prep.client {} (some ((itemAt q batch.tail).getD prep.parent))
          let pctx := { basePctx with
            file := some path, firstLine := 1,
            flags := { basePctx.flags with oneGroup := false, parseOnly := batch.parseOnly } }
          have hPS := parseInto_structSame p pctx q batch.verbose text
          let parsed := parseInto p pctx q batch.verbose text
          have hPrS := foldl_structSame parsed.2.2 (fun d line => print st d prep.parent.client line) parsed.1
            (fun d line => print_structSame st d prep.parent.client line)
          have hAllS := hPS.trans hPrS
          let qPr := parsed.2.2.foldl (fun d line => print st d prep.parent.client line) parsed.1
          change (match parsed.2.1 with
            | .error message => Except.ok ({ qPr with causes := qPr.causes ++ [message] }, { batch with failed := true })
            | .ok cmds =>
              if batch.parseOnly then Except.ok (qPr, batch)
              else
                let ctx := (itemAt qPr batch.tail).map (fun (item : Item) => contextAt qPr item.context) |>.getD {}
                let current := validCurrent (toFind p.given st) prep.target
                let (q3, ctxId) := freshContext qPr { ctx with current, savedTarget := saveContextTarget st current, formats := [(bytes "current_file", path)] }
                let (q4, tail) := insertAfter q3 batch.tail prep.parent.client ctxId (commandBodies cmds)
                Except.ok (q4, { batch with tail })) = Except.ok out at ran
          cases hRes : parsed.2.1 with
          | error msg =>
            simp only [hRes, Pure.pure, Except.pure, Except.ok.injEq] at ran
            subst ran
            exact fromStruct (hAllS.trans ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩)
          | ok cmds =>
            simp only [hRes] at ran
            split at ran
            · simp only [Pure.pure, Except.pure, Except.ok.injEq] at ran
              subst ran
              exact fromStruct hAllS
            · simp only [Pure.pure, Except.pure, Except.ok.injEq] at ran
              subst ran
              have hPrSD : StructSame { q with sourceDepth := sd } { qPr with sourceDepth := sd } :=
                ⟨⟨hAllS.queues, hAllS.jobs, hAllS.channels, rfl, hAllS.eventWaiters⟩,
                  hAllS.contexts, hAllS.nextId, hAllS.cfgFinished⟩
              have hWfPr := wf.of_structSame hPrSD
              let ctxNew : Context :=
                { ((itemAt qPr batch.tail).map (fun item => contextAt qPr item.context)).getD {} with
                  current := validCurrent (toFind p.given st) prep.target,
                  savedTarget := saveContextTarget st (validCurrent (toFind p.given st) prep.target),
                  formats := [(bytes "current_file", path)] }
              obtain ⟨hWfC, hHasC, hQEqC, hCfgC⟩ := freshContext_wf hWfPr ctxNew
              have hFcEq : ({ (freshContext qPr ctxNew).1 with sourceDepth := sd } : QueueData) =
                  (freshContext { qPr with sourceDepth := sd } ctxNew).1 := rfl
              have hFcId : (freshContext qPr ctxNew).2 = (freshContext { qPr with sourceDepth := sd } ctxNew).2 := rfl
              obtain ⟨hWfI, hCfgI, _, hEntI, hTailI⟩ := insertAfter_wf hWfC batch.tail prep.parent.client
                (freshContext { qPr with sourceDepth := sd } ctxNew).2 (commandBodies cmds)
                (commandBodies_ctxValid _ _ cmds hHasC) (commandBodies_noSource cmds)
              have hInsSD : ∀ (d : QueueData) (anc : Nat) (cl : Option Nat) (cid : Nat) (bs : List Body),
                  ({ (insertAfter d anc cl cid bs).1 with sourceDepth := sd } : QueueData) =
                    (insertAfter { d with sourceDepth := sd } anc cl cid bs).1 ∧
                  (insertAfter d anc cl cid bs).2 = (insertAfter { d with sourceDepth := sd } anc cl cid bs).2 ∧
                  (insertAfter d anc cl cid bs).1.sourceDepth = d.sourceDepth ∧
                  (insertAfter d anc cl cid bs).1.jobs = d.jobs ∧
                  (insertAfter d anc cl cid bs).1.channels = d.channels ∧
                  (insertAfter d anc cl cid bs).1.eventWaiters = d.eventWaiters ∧
                  (insertAfter d anc cl cid bs).1.cfgFinished = d.cfgFinished ∧
                  (insertAfter d anc cl cid bs).1.contexts = d.contexts ∧
                  d.nextId ≤ (insertAfter d anc cl cid bs).1.nextId := by
                intro d anc cl cid bs
                unfold insertAfter
                cases d.queues.find? (fun entry => entry.2.any (·.id == anc)) with
                | none => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _⟩
                | some found =>
                  obtain ⟨k, l⟩ := found
                  dsimp only
                  have hMk := mkItems_spec d cl cid bs
                  exact ⟨rfl, rfl, hMk.2.2.2.2.1, hMk.2.2.2.1, hMk.2.2.1, hMk.2.2.2.2.2.1,
                    hMk.2.2.2.2.2.2.1, hMk.2.1, by simp [setItems, hMk.2.2.2.2.2.2.2.1]; exact Nat.le_add_right _ _⟩
              obtain ⟨hIEq, hITail, hISD, hIJ, hICh, hIEv, hICfg, hICtx, hINid⟩ :=
                hInsSD (freshContext qPr ctxNew).1 batch.tail prep.parent.client (freshContext qPr ctxNew).2 (commandBodies cmds)
              have hFcSd : (freshContext qPr ctxNew).1.sourceDepth = qPr.sourceDepth := rfl
              have hFcJ : (freshContext qPr ctxNew).1.jobs = qPr.jobs := rfl
              have hFcCh : (freshContext qPr ctxNew).1.channels = qPr.channels := rfl
              have hFcEv : (freshContext qPr ctxNew).1.eventWaiters = qPr.eventWaiters := rfl
              have hFcCfg : (freshContext qPr ctxNew).1.cfgFinished = qPr.cfgFinished := rfl
              refine ⟨by rw [hIEq, hFcEq, hFcId]; exact hWfI,
                hISD.trans (hFcSd.trans hAllS.depth),
                hIJ.trans (hFcJ.trans hAllS.jobs),
                hICh.trans (hFcCh.trans hAllS.channels),
                hIEv.trans (hFcEv.trans hAllS.eventWaiters),
                hICfg.trans (hFcCfg.trans hAllS.cfgFinished),
                by
                  have h1 : q.nextId ≤ (freshContext qPr ctxNew).1.nextId := by
                    change q.nextId ≤ qPr.nextId + 1
                    rw [hAllS.nextId]
                    exact Nat.le_succ _
                  exact Nat.le_trans h1 hINid,
                fun cid hcid => by
                  rw [hICtx]
                  exact get_put_some _ _ _ _ (hAllS.contexts.symm ▸ hcid),
                fun e he => by
                  have hE := hEntI e (hQEqC.symm ▸ hAllS.queues.symm ▸ he)
                  have hQSame : (insertAfter (freshContext qPr ctxNew).1 batch.tail prep.parent.client
                      (freshContext qPr ctxNew).2 (commandBodies cmds)).1.queues =
                    (insertAfter (freshContext { qPr with sourceDepth := sd } ctxNew).1 batch.tail prep.parent.client
                      (freshContext { qPr with sourceDepth := sd } ctxNew).2 (commandBodies cmds)).1.queues := by
                    have := congrArg QueueData.queues (hIEq.trans (by rw [hFcEq, hFcId]))
                    exact this
                  rwa [hQSame],
                fun e he h => by
                  have hT := hTailI e (hQEqC.symm ▸ hAllS.queues.symm ▸ he) h
                  have hQSame : (insertAfter (freshContext qPr ctxNew).1 batch.tail prep.parent.client
                      (freshContext qPr ctxNew).2 (commandBodies cmds)).1.queues =
                    (insertAfter (freshContext { qPr with sourceDepth := sd } ctxNew).1 batch.tail prep.parent.client
                      (freshContext { qPr with sourceDepth := sd } ctxNew).2 (commandBodies cmds)).1.queues := by
                    have := congrArg QueueData.queues (hIEq.trans (by rw [hFcEq, hFcId]))
                    exact this
                  have hTEq : (insertAfter (freshContext qPr ctxNew).1 batch.tail prep.parent.client
                      (freshContext qPr ctxNew).2 (commandBodies cmds)).2 =
                    (insertAfter (freshContext { qPr with sourceDepth := sd } ctxNew).1 batch.tail prep.parent.client
                      (freshContext { qPr with sourceDepth := sd } ctxNew).2 (commandBodies cmds)).2 := by
                    rw [hITail, hFcEq, hFcId]
                  rwa [hQSame, hTEq]⟩

def completeJobSurplus (q : QueueData) (job : Job) (surplus : Option Nat → Nat) : Option Nat → Nat :=
  match job.work with
  | .source batch =>
    match batch.files with
    | [] | [_] => if q.cfgFinished then surplus else addSourceSurplus surplus job.prepared.client
    | _ => surplus
  | _ => surplus

theorem completeJob_wf_phase {q : QueueData} (wf : q.WellFormed surplus)
    (p : Params) (st : State) (job : Job) (hMem : job ∈ q.jobs)
    (out : QueueData) (ran : completeJob p st q job = .ok out) :
    out.WellFormed (completeJobSurplus q job surplus) ∧ out.cfgFinished = q.cfgFinished := by
  let q1 : QueueData := { q with jobs := q.jobs.filter (·.id != job.id) }
  have hSubJ : q1.jobs.Sublist q.jobs := List.filter_sublist
  have hSubWR : q1.waitRefs.Sublist q.waitRefs := by
    unfold QueueData.waitRefs
    exact ((List.Sublist.refl _).append ((hSubJ.filter (!·.background)).map _)).append (List.Sublist.refl _)
  have hCountJob : ∀ k, q1.jobs.countP (sourceJobFor k) + (if sourceJobFor k job then 1 else 0) =
      q.jobs.countP (sourceJobFor k) :=
    fun k => countP_filter_remove Job.id wf.jobIds hMem (sourceJobFor k)
  have hNotRefParent : job.background = false → job.prepared.parent.id ∉ q1.waitRefs := by
    intro hbg hIn
    have hPermAux : ∀ (js : List Job), (js.map Job.id).Nodup → job ∈ js →
        js.Perm (job :: js.filter (·.id != job.id)) := by
      intro js hNd hM
      induction js with
      | nil => simp at hM
      | cons y ys ih =>
        obtain ⟨hFr, hRest⟩ := List.nodup_cons.mp hNd
        rcases List.mem_cons.mp hM with hEq | hM'
        · subst hEq
          have hKeep : ys.filter (·.id != job.id) = ys := by
            apply List.filter_eq_self.mpr
            intro z hz; simp only [bne_iff_ne, ne_eq]; intro eq
            exact hFr (eq ▸ List.mem_map_of_mem (f := Job.id) hz)
          simp [List.filter_cons, hKeep]
        · have hNeId : y.id ≠ job.id := fun eq => hFr (eq ▸ List.mem_map_of_mem (f := Job.id) hM')
          have hNeIdB : (y.id != job.id) = true := by simp [hNeId]
          simpa [List.filter_cons, hNeIdB] using
            ((ih hRest hM').cons y).trans (List.Perm.swap job y _)
    have hPermJ : q.jobs.Perm (job :: q1.jobs) := hPermAux q.jobs wf.jobIds hMem
    have hPermF : (q.jobs.filter (!·.background)).Perm (job :: q1.jobs.filter (!·.background)) := by
      simpa [List.filter_cons, hbg] using hPermJ.filter (!·.background)
    have hPermWR : q.waitRefs.Perm (job.prepared.parent.id :: q1.waitRefs) := by
      unfold QueueData.waitRefs
      have p1 := ((hPermF.map (fun j => j.prepared.parent.id)).append_left
        (q.channels.flatMap (fun (_, ch) => ch.waiters ++ ch.lockers))).append_right
        (q.eventWaiters.map EventWaiter.item)
      have p2 : (q.channels.flatMap (fun (_, ch) => ch.waiters ++ ch.lockers) ++
          (job.prepared.parent.id :: (q1.jobs.filter (!·.background)).map (fun j => j.prepared.parent.id)) ++
          q.eventWaiters.map EventWaiter.item).Perm
          (job.prepared.parent.id :: (q.channels.flatMap (fun (_, ch) => ch.waiters ++ ch.lockers) ++
            (q1.jobs.filter (!·.background)).map (fun j => j.prepared.parent.id) ++
            q.eventWaiters.map EventWaiter.item)) := by
        have pa := List.perm_middle (a := job.prepared.parent.id)
          (l₁ := q.channels.flatMap (fun (_, ch) => ch.waiters ++ ch.lockers))
          (l₂ := (q1.jobs.filter (!·.background)).map (fun j => j.prepared.parent.id))
        exact pa.append_right _
      exact p1.trans p2
    exact (List.nodup_cons.mp (hPermWR.nodup_iff.mp wf.uniqueWaits)).1 hIn
  have hParentHead : job.background = false →
      ∀ x, itemAt q1 job.prepared.parent.id = some x →
      ∃ entry ∈ q1.queues, entry.2.head? = some x ∧ (∃ cmd, x.body = .command cmd) := by
    intro hbg x hat
    have hInOld : job.prepared.parent.id ∈ q.waitRefs :=
      List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨job, List.mem_filter.mpr ⟨hMem, by simp [hbg]⟩, rfl⟩))
    obtain ⟨e, he, y, hH, hyid, hC⟩ := ((wellFormedWith_none_iff q).mpr wf).waitRef_head hInOld
    have hyMem : y ∈ q.allItems := by
      cases hL : e.2 with
      | nil => simp [hL] at hH
      | cons hd tl =>
        simp only [hL, List.head?_cons, Option.some.injEq] at hH
        rw [hH] at hL
        exact (mem_allItems_iff q y).mpr ⟨e, he, by simp [hL]⟩
    have hAtY := itemAt_eq_some_of_mem q wf.distinct hyMem
    rw [hyid] at hAtY
    have hEqY : x = y := Option.some.inj (hat.symm.trans hAtY)
    subst hEqY
    exact ⟨e, he, hH, hC⟩
  unfold completeJob at ran
  dsimp only at ran
  cases hWork : job.work with
  | commands command =>
    simp only [completeJobSurplus, hWork]
    simp only [hWork, Pure.pure, Except.pure, Except.ok.injEq] at ran
    subst ran
    have hNonSrc : ∀ k, sourceJobFor k job = false := fun k => by simp [sourceJobFor, hWork]
    have hWf1 : q1.WellFormedWith none surplus :=
      { (wellFormedWith_none_iff q).mpr wf with
        foreground := fun j hj hbg => ((wellFormedWith_none_iff q).mpr wf).foreground j (hSubJ.subset hj) hbg
        sourceDepth := fun k => by
          rw [wf.sourceDepth]
          unfold QueueData.openSources
          have hC := hCountJob k
          rw [hNonSrc k] at hC
          simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hC
          change q.jobs.countP (sourceJobFor k) + q.allItems.countP (sourceCallbackFor k) + surplus k =
            q1.jobs.countP (sourceJobFor k) + q1.allItems.countP (sourceCallbackFor k) + surplus k
          have hAI : q1.allItems = q.allItems := rfl
          rw [hAI, hC]
        jobIds := (hSubJ.map Job.id).nodup wf.jobIds
        jobBound := fun j hj => wf.jobBound j (hSubJ.subset hj)
        jobContexts := fun j hj hbg => wf.jobContexts j (hSubJ.subset hj) hbg
        uniqueWaits := hSubWR.nodup wf.uniqueWaits
        sourceJobs := fun j hj b hw => wf.sourceJobs j (hSubJ.subset hj) b hw }
    cases hBg : job.background with
    | true =>
      obtain ⟨hWfB, hCfgB, _⟩ := insertBranch_wf hWf1 p st job.prepared command (some true)
        (fun hNe => by simp at hNe)
      exact ⟨(wellFormedWith_none_iff _).mp hWfB, hCfgB⟩
    | false =>
      obtain ⟨hWfB, hCfgB, hEntB⟩ := insertBranch_wf hWf1 p st job.prepared command (some false)
        (fun _ => wf.jobContexts job hMem hBg)
      have hNotRefB : job.prepared.parent.id ∉ (insertBranch p st q1 job.prepared command (some false)).1.waitRefs := by
        have hSameWR : (insertBranch p st q1 job.prepared command (some false)).1.waitRefs = q1.waitRefs := by
          unfold insertBranch
          cases command with
          | none => rfl
          | some v =>
            dsimp only
            simp only [beq_self_eq_true, ↓reduceIte, Option.isNone_some, Bool.false_eq_true, Option.some.injEq]
            have hPS : StructSame q1 (parseBranch p st q1 job.prepared v (some job.prepared.parent)).1 := by
              cases v with
              | block _ => exact StructSame.refl q1
              | text _ => exact parseInto_structSame p _ q1 false _
            cases hPB : (parseBranch p st q1 job.prepared v (some job.prepared.parent)).2 with
            | error msg =>
              simp only [hPB]
              have hNeB : (some false == some true) = false := rfl
              simp only [hNeB, Bool.false_eq_true, ↓reduceIte]
              have s := hPS.trans (error_structSame st _ job.prepared.parent.client (some job.prepared.command) msg)
              simp [QueueData.waitRefs, s.channels, s.jobs, s.eventWaiters]
            | ok cmds =>
              simp only [hPB]
              have hNeB : (some false == some true) = false := rfl
              simp only [hNeB, Bool.false_eq_true, ↓reduceIte]
              have hI : (insertAfter (parseBranch p st q1 job.prepared v (some job.prepared.parent)).1
                  job.prepared.parent.id job.prepared.parent.client job.prepared.parent.context (commandBodies cmds)).1.waitRefs =
                  (parseBranch p st q1 job.prepared v (some job.prepared.parent)).1.waitRefs := by
                unfold insertAfter
                cases (parseBranch p st q1 job.prepared v (some job.prepared.parent)).1.queues.find? _ <;>
                  simp [QueueData.waitRefs, setItems, mkItems]
              rw [hI]
              simp [QueueData.waitRefs, hPS.channels, hPS.jobs, hPS.eventWaiters]
        rw [hSameWR]
        exact hNotRefParent hBg
      have hHeadB : ∀ x, itemAt (insertBranch p st q1 job.prepared command (some false)).1 job.prepared.parent.id = some x →
          ∃ e ∈ (insertBranch p st q1 job.prepared command (some false)).1.queues,
            e.2.head? = some x ∧ (∃ c, x.body = .command c) := by
        intro x hat
        obtain ⟨y, hatOld, _⟩ := wf.foreground job hMem hBg
        obtain ⟨eOld, heOld, hHdOld, hCmdOld⟩ := hParentHead hBg y hatOld
        obtain ⟨e', he', _, _, hHd'⟩ := hEntB eOld heOld
        have hEqXY : x = y := by
          have hyM : y ∈ (insertBranch p st q1 job.prepared command (some false)).1.allItems := by
            cases hL : e'.2 with
            | nil => exact absurd (hHd' y hHdOld) (by simp [hL])
            | cons hd tl =>
              have hH := hHd' y hHdOld
              simp only [hL, List.head?_cons, Option.some.injEq] at hH
              rw [hH] at hL
              exact (mem_allItems_iff _ y).mpr ⟨e', he', by simp [hL]⟩
          have hyId := (itemAt_eq_some_iff q wf.distinct _ y).mp hatOld |>.2
          exact Option.some.inj (hat.symm.trans ((itemAt_eq_some_iff _ hWfB.distinct _ y).mpr ⟨hyM, hyId⟩))
        subst hEqXY
        exact ⟨e', he', hHd' x hHdOld, hCmdOld⟩
      obtain ⟨hWfC, hCfgC, _⟩ := continueItems_one_wf hWfB job.prepared.parent.id hNotRefB hHeadB
      exact ⟨(wellFormedWith_none_iff _).mp hWfC, hCfgC.trans hCfgB⟩
  | shell command result =>
    simp only [completeJobSurplus, hWork]
    simp only [hWork, Pure.pure, Except.pure, Except.ok.injEq] at ran
    subst ran
    have hNonSrc : ∀ k, sourceJobFor k job = false := fun k => by simp [sourceJobFor, hWork]
    have hWf1 : q1.WellFormedWith none surplus :=
      { (wellFormedWith_none_iff q).mpr wf with
        foreground := fun j hj hbg => ((wellFormedWith_none_iff q).mpr wf).foreground j (hSubJ.subset hj) hbg
        sourceDepth := fun k => by
          rw [wf.sourceDepth]
          unfold QueueData.openSources
          have hC := hCountJob k
          rw [hNonSrc k] at hC
          simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hC
          change q.jobs.countP (sourceJobFor k) + q.allItems.countP (sourceCallbackFor k) + surplus k =
            q1.jobs.countP (sourceJobFor k) + q1.allItems.countP (sourceCallbackFor k) + surplus k
          have hAI : q1.allItems = q.allItems := rfl
          rw [hAI, hC]
        jobIds := (hSubJ.map Job.id).nodup wf.jobIds
        jobBound := fun j hj => wf.jobBound j (hSubJ.subset hj)
        jobContexts := fun j hj hbg => wf.jobContexts j (hSubJ.subset hj) hbg
        uniqueWaits := hSubWR.nodup wf.uniqueWaits
        sourceJobs := fun j hj b hw => wf.sourceJobs j (hSubJ.subset hj) b hw }
    have hShS : StructSame q1 (shellOutput p st q1 job command result) := by
      unfold shellOutput
      dsimp only
      let lines := (match result with
        | .exited code lines => (code, if code == 0 then lines else
            lines ++ [bytes "'" ++ command ++ bytes s!"' returned {code}"])
        | .signaled signal lines =>
            (128 + signal, lines ++ [bytes "'" ++ command ++ bytes s!"' terminated by signal {signal}"])).2
      have s1 := foldl_structSame lines (fun q line =>
          match (if job.prepared.command.has 't' then
            job.prepared.target.pane.filter (fun id => (paneById st id).isSome) else none) with
          | some pane => emit q none (.pane pane) line
          | none =>
            if job.background then
              match (Find.fromClient (toFind p.given st)
                (job.prepared.targetClient.filter (fun id => (clientAt st (some id)).any (·.session.isSome))) {}).bind (·.pane) with
              | none => q
              | some pane => emit q none (.pane pane) line
            else print st q job.prepared.parent.client line) q1
        (fun d line => by
          split
          · exact emit_structSame d _ _ _
          · split
            · split
              · exact StructSame.refl d
              · exact emit_structSame d _ _ _
            · exact print_structSame st d _ _)
      apply s1.trans
      by_cases hRet : (!job.background && (clientAt st job.prepared.parent.client).any (·.session.isNone))
      · simp only [hRet, ↓reduceIte]
        cases job.prepared.parent.client with
        | none => exact StructSame.refl _
        | some id => exact setRetval_structSame _ id _
      · simp only [hRet, ↓reduceIte]
        exact StructSame.refl _
    have hWfSh := hWf1.of_structSame hShS
    cases hBg : job.background with
    | true => exact ⟨(wellFormedWith_none_iff _).mp hWfSh, hShS.cfgFinished⟩
    | false =>
      have hNotRefS : job.prepared.parent.id ∉ (shellOutput p st q1 job command result).waitRefs := by
        have : (shellOutput p st q1 job command result).waitRefs = q1.waitRefs := by
          simp [QueueData.waitRefs, hShS.channels, hShS.jobs, hShS.eventWaiters]
        rw [this]
        exact hNotRefParent hBg
      have hHeadS : ∀ x, itemAt (shellOutput p st q1 job command result) job.prepared.parent.id = some x →
          ∃ e ∈ (shellOutput p st q1 job command result).queues, e.2.head? = some x ∧ (∃ c, x.body = .command c) := by
        intro x hat
        rw [hShS.queues]
        exact hParentHead hBg x (by simpa [itemAt, hShS.queues] using hat)
      obtain ⟨hWfC, hCfgC, _⟩ := continueItems_one_wf hWfSh job.prepared.parent.id hNotRefS hHeadS
      exact ⟨(wellFormedWith_none_iff _).mp hWfC, hCfgC.trans hShS.cfgFinished⟩
  | source batch =>
    obtain ⟨hBg, entryS, heS, hParInS, hTailInS⟩ := wf.sourceJobs job hMem batch hWork
    have hDepthShift : ∀ k, (get q1.sourceDepth k).getD 0 =
        q1.openSources k + surplus k + (if job.prepared.client == k then 1 else 0) := by
      intro k
      change (get q.sourceDepth k).getD 0 = q1.jobs.countP (sourceJobFor k) + q.allItems.countP (sourceCallbackFor k) + surplus k +
        (if job.prepared.client == k then 1 else 0)
      rw [wf.sourceDepth]
      unfold QueueData.openSources
      have := hCountJob k
      simp only [sourceJobFor, hWork] at this
      omega
    let q1Base : QueueData := { q1 with sourceDepth := (put q1.sourceDepth job.prepared.client
        ((get q1.sourceDepth job.prepared.client).getD 0 - 1)) }
    have hWf1Base : q1Base.WellFormedWith none surplus := by
      refine { (wellFormedWith_none_iff q).mpr wf with
        foreground := fun j hj hb => ((wellFormedWith_none_iff q).mpr wf).foreground j (hSubJ.subset hj) hb
        sourceDepth := fun k => by
          by_cases hEq : job.prepared.client = k
          · subst hEq
            simp only [q1Base, get_put_same, Option.getD_some]
            have := hDepthShift job.prepared.client
            simp only [beq_self_eq_true, ↓reduceIte] at this
            change (get q1.sourceDepth job.prepared.client).getD 0 - 1 = q1.openSources job.prepared.client + surplus job.prepared.client
            omega
          · simp only [q1Base, get_put_ne _ job.prepared.client k _ hEq]
            have := hDepthShift k
            simp only [hEq, beq_iff_eq, ↓reduceIte, Nat.add_zero] at this
            exact this
        jobIds := (hSubJ.map Job.id).nodup wf.jobIds
        jobBound := fun j hj => wf.jobBound j (hSubJ.subset hj)
        jobContexts := fun j hj hb => wf.jobContexts j (hSubJ.subset hj) hb
        uniqueWaits := hSubWR.nodup wf.uniqueWaits
        sourceJobs := fun j hj b hw => wf.sourceJobs j (hSubJ.subset hj) b hw }
    have finishBatch : ∀ (d : QueueData) (tail : Nat) (failed : Bool),
        ({ d with sourceDepth := q1Base.sourceDepth } : QueueData).WellFormedWith none surplus →
        d.sourceDepth = q1.sourceDepth → d.cfgFinished = q.cfgFinished →
        d.jobs = q1.jobs → d.channels = q1.channels → d.eventWaiters = q1.eventWaiters →
        (∃ e ∈ d.queues, ∃ x ∈ e.2, x.id = tail) →
        (∃ e ∈ d.queues, ∃ y, e.2.head? = some y ∧ y.id = job.prepared.parent.id ∧ (∃ c, y.body = .command c)) →
        (changePhase (sourceCompleted p st d job.prepared tail failed job.prepared.parent.client)
          job.prepared.parent.id .continued).WellFormed
            (if q.cfgFinished then surplus else addSourceSurplus surplus job.prepared.client) ∧
        (changePhase (sourceCompleted p st d job.prepared tail failed job.prepared.parent.client)
          job.prepared.parent.id .continued).cfgFinished = q.cfgFinished := by
      intro d tail failed hWfD hSD hCfgD hDJ hDCh hDEv hHasTail hHdPar
      cases hCfg : q.cfgFinished with
      | false =>
        have hD0 : d.cfgFinished = false := hCfgD.trans hCfg
        have hBaseOpen (k : Option Nat) :
            (get q1Base.sourceDepth k).getD 0 = d.openSources k + surplus k :=
          hWfD.sourceDepth k
        have adjusted : d.WellFormedWith none (addSourceSurplus surplus job.prepared.client) := by
          refine { hWfD with sourceDepth := ?_ }
          intro k
          have base := hBaseOpen k
          rw [hSD]
          by_cases isOwner : job.prepared.client = k
          · subst k
            simp only [q1Base, get_put_same, Option.getD_some] at base
            have shift := hDepthShift job.prepared.client
            simp only [beq_self_eq_true, ↓reduceIte] at shift
            simp only [addSourceSurplus, beq_self_eq_true, ↓reduceIte]
            omega
          · simp only [q1Base, get_put_ne _ job.prepared.client k _ isOwner] at base
            simp only [addSourceSurplus, beq_iff_eq, isOwner, ite_false, Nat.add_zero]
            exact base
        have noRef : job.prepared.parent.id ∉ d.waitRefs := by
          simpa only [QueueData.waitRefs, hDJ, hDCh, hDEv] using hNotRefParent hBg
        have parentHead : ∀ x, itemAt d job.prepared.parent.id = some x →
            ∃ e ∈ d.queues, e.2.head? = some x ∧ ∃ c, x.body = .command c := by
          intro x found
          obtain ⟨e, he, y, hy, hid, hc⟩ := hHdPar
          have my : y ∈ d.allItems :=
            (mem_allItems_iff d y).mpr ⟨e, he, List.mem_of_head? (show e.2.head? = some y from hy)⟩
          have eq : x = y := Option.some.inj (found.symm.trans
            ((itemAt_eq_some_iff d adjusted.distinct _ y).mpr ⟨my, hid⟩))
          subst x
          exact ⟨e, he, hy, hc⟩
        obtain ⟨valid, cfg, _⟩ := continueItems_one_wf adjusted job.prepared.parent.id noRef parentHead
        exact (by
          simp only [sourceCompleted, hD0, Bool.not_false, ↓reduceIte, hCfg, Bool.false_eq_true]
          exact ⟨(wellFormedWith_none_iff _).mp valid, cfg.trans hD0⟩)
      | true =>
        simp only [hCfg, ite_true]
        have hSc : sourceCompleted p st d job.prepared tail failed job.prepared.parent.client =
            (insertAfter (if !failed then d else
              match job.prepared.client with
              | some id => if (clientAt st job.prepared.client).any (·.session.isNone) then setRetval d id 1 else d
              | none => if p.literalCaller then { d with cliSourceFailed := true } else d)
              tail job.prepared.parent.client 0 [.callback (.sourceComplete job.prepared.client)]).1 := by
          unfold sourceCompleted
          rw [hCfgD, hCfg]
          rfl
        let dRet := if !failed then d else
          match job.prepared.client with
          | some id => if (clientAt st job.prepared.client).any (·.session.isNone) then setRetval d id 1 else d
          | none => if p.literalCaller then { d with cliSourceFailed := true } else d
        have hRetS : StructSame d dRet := by
          dsimp only [dRet]
          cases hF : failed with
          | false => exact StructSame.refl d
          | true =>
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            cases hCl : job.prepared.client with
            | some id =>
              simp only
              split
              · exact setRetval_structSame d id 1
              · exact StructSame.refl d
            | none =>
              simp only
              split <;> exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
        have hWfDB : ({ dRet with sourceDepth := q1Base.sourceDepth } : QueueData).WellFormedWith none surplus :=
          hWfD.of_structSame ⟨⟨hRetS.queues, hRetS.jobs, hRetS.channels, rfl, hRetS.eventWaiters⟩,
            hRetS.contexts, hRetS.nextId, hRetS.cfgFinished⟩
        have hIns := insertAfter_sourceComplete_wf hWfDB tail job.prepared.parent.client job.prepared.client
          (by rwa [hRetS.queues])
        obtain ⟨hNd, hCtx, hWait, hFg, hCnt, hEv, hQk, hCk, hIdB, hJid, hJb, hJc, hTf, hNf, hUw, hSj, _, hJobs, _, hCfgI, hEnt⟩ := hIns
        let dIns := (insertAfter dRet tail job.prepared.parent.client 0 [.callback (.sourceComplete job.prepared.client)]).1
        have hInsEq : dIns = { (insertAfter { dRet with sourceDepth := q1Base.sourceDepth } tail job.prepared.parent.client 0 [.callback (.sourceComplete job.prepared.client)]).1 with
            sourceDepth := dRet.sourceDepth } := by
          dsimp only [dIns]
          unfold insertAfter
          cases dRet.queues.find? (fun entry => entry.2.any (·.id == tail)) <;> rfl
        have hWfIns : dIns.WellFormedWith none surplus := by
          rw [hInsEq]
          refine ⟨hNd, hCtx, hWait, hFg, ?_, hEv, hQk, hCk, hIdB, hJid, hJb, hJc, hTf, hNf, hUw, hSj, fun _ h => by simp at h⟩
          intro k
          have hDBDepth := hWfDB.sourceDepth k
          change (get q1Base.sourceDepth k).getD 0 =
            dRet.jobs.countP (sourceJobFor k) + dRet.allItems.countP (sourceCallbackFor k) + surplus k at hDBDepth
          change (get dRet.sourceDepth k).getD 0 =
            _ + (insertAfter { dRet with sourceDepth := q1Base.sourceDepth } tail job.prepared.parent.client 0
              [.callback (.sourceComplete job.prepared.client)]).1.allItems.countP (sourceCallbackFor k) + surplus k
          rw [hJobs, hCnt k, hRetS.depth, hSD]
          by_cases hEq : job.prepared.client = k
          · subst hEq
            have h1 := hDepthShift job.prepared.client
            simp only [beq_self_eq_true, ↓reduceIte] at h1 ⊢
            simp only [q1Base, get_put_same, Option.getD_some] at hDBDepth
            change (get q1.sourceDepth job.prepared.client).getD 0 =
              dRet.jobs.countP (sourceJobFor job.prepared.client) +
              dRet.allItems.countP (sourceCallbackFor job.prepared.client) + 1 + surplus job.prepared.client
            omega
          · simp only [q1Base, get_put_ne _ job.prepared.client k _ hEq] at hDBDepth
            simp only [hEq, beq_iff_eq, ↓reduceIte, Nat.add_zero]
            exact hDBDepth
        have hNotRefIns : job.prepared.parent.id ∉ dIns.waitRefs := by
          have hWR : dIns.waitRefs = q1.waitRefs := by
            rw [hInsEq]
            unfold QueueData.waitRefs
            have hChI : (insertAfter { dRet with sourceDepth := q1Base.sourceDepth } tail job.prepared.parent.client 0
                [.callback (.sourceComplete job.prepared.client)]).1.channels = q1.channels := by
              rw [← hDCh, ← hRetS.channels]
              unfold insertAfter; cases dRet.queues.find? _ <;> rfl
            have hEvI : (insertAfter { dRet with sourceDepth := q1Base.sourceDepth } tail job.prepared.parent.client 0
                [.callback (.sourceComplete job.prepared.client)]).1.eventWaiters = q1.eventWaiters := by
              rw [← hDEv, ← hRetS.eventWaiters]
              unfold insertAfter; cases dRet.queues.find? _ <;> rfl
            have hJI : (insertAfter { dRet with sourceDepth := q1Base.sourceDepth } tail job.prepared.parent.client 0
                [.callback (.sourceComplete job.prepared.client)]).1.jobs = q1.jobs :=
              hJobs.trans (hRetS.jobs.trans hDJ)
            dsimp only
            rw [hChI, hJI, hEvI]
          rw [hWR]
          exact hNotRefParent hBg
        have hHeadIns : ∀ x, itemAt dIns job.prepared.parent.id = some x →
            ∃ e ∈ dIns.queues, e.2.head? = some x ∧ (∃ c, x.body = .command c) := by
          intro x hat
          obtain ⟨eOld, heOld, y, hHdY, hyId, hCmdY⟩ := hHdPar
          obtain ⟨e', he', _, _, hHd'⟩ := hEnt eOld (hRetS.queues.symm ▸ heOld)
          have hEqQ : dIns.queues = (insertAfter { dRet with sourceDepth := q1Base.sourceDepth } tail
              job.prepared.parent.client 0 [.callback (.sourceComplete job.prepared.client)]).1.queues := by
            rw [hInsEq]
          have hyIn : y ∈ dIns.allItems := by
            cases hL : e'.2 with
            | nil => exact absurd (hHd' y hHdY) (by simp [hL])
            | cons hd tl =>
              have hH := hHd' y hHdY
              simp only [hL, List.head?_cons, Option.some.injEq] at hH
              rw [hH] at hL
              exact (mem_allItems_iff dIns y).mpr ⟨e', hEqQ.symm ▸ he', by simp [hL]⟩
          have hEqXY : x = y := Option.some.inj (hat.symm.trans ((itemAt_eq_some_iff dIns hWfIns.distinct _ y).mpr ⟨hyIn, hyId⟩))
          subst hEqXY
          exact ⟨e', hEqQ.symm ▸ he', hHd' x hHdY, hCmdY⟩
        obtain ⟨hWfC, hCfgC, _⟩ := continueItems_one_wf hWfIns job.prepared.parent.id hNotRefIns hHeadIns
        have hCfgIns : dIns.cfgFinished = dRet.cfgFinished := by rw [hInsEq]; exact hCfgI
        rw [hSc]
        exact ⟨(wellFormedWith_none_iff _).mp hWfC, hCfgC.trans (hCfgIns.trans (hRetS.cfgFinished.trans (hCfgD.trans hCfg)))⟩
    have hParWitness : ∃ e ∈ q1.queues, ∃ y, e.2.head? = some y ∧ y.id = job.prepared.parent.id ∧ (∃ c, y.body = .command c) := by
      obtain ⟨y, hatY, _⟩ := wf.foreground job hMem hBg
      obtain ⟨e, he, hHd, hCmd⟩ := hParentHead hBg y hatY
      exact ⟨e, he, y, hHd, (itemAt_eq_some_iff q wf.distinct _ y).mp hatY |>.2, hCmd⟩
    simp only [hWork] at ran
    cases hFiles : batch.files with
    | nil =>
      simp only [hFiles, hBg, Bool.false_eq_true, ↓reduceIte, Pure.pure, Except.pure, Except.ok.injEq] at ran
      subst ran
      simpa only [completeJobSurplus, hWork, hFiles] using
        finishBatch q1 batch.tail batch.failed hWf1Base rfl rfl rfl rfl rfl ⟨entryS, heS, hTailInS⟩ hParWitness
    | cons path rest =>
      simp only [hFiles] at ran
      cases hComp : completeSourceFile p st job.prepared q1 batch path with
      | error _ => simp [q1, hComp, Bind.bind, Except.bind] at ran
      | ok res =>
        obtain ⟨d2, batch2⟩ := res
        simp only [q1, hComp, Bind.bind, Except.bind] at ran
        obtain ⟨hWf2B, hD2SD, hD2J, hD2Ch, hD2Ev, hD2Cfg, hNidLe, hCtxPres, hEnt2, hTail2⟩ :=
          completeSourceFile_wf (sd := q1Base.sourceDepth) hWf1Base p st job.prepared batch path (d2, batch2) hComp
        cases hRest : rest with
        | nil =>
          simp only [hRest, List.isEmpty_nil, ↓reduceIte, hBg, Bool.false_eq_true, Pure.pure, Except.pure, Except.ok.injEq] at ran
          subst ran
          obtain ⟨e', he', _, _, hTailIn'⟩ := hTail2 entryS heS hTailInS
          obtain ⟨eOld, heOld, y, hHdOld, hyId, hCmdOld⟩ := hParWitness
          obtain ⟨e1, he1, _, _, hHd1⟩ := hEnt2 eOld heOld
          simpa only [completeJobSurplus, hWork, hFiles, hRest] using
            finishBatch d2 batch2.tail batch2.failed hWf2B hD2SD hD2Cfg
            hD2J hD2Ch hD2Ev ⟨e', he', hTailIn'⟩ ⟨e1, he1, y, hHd1 y hHdOld, hyId, hCmdOld⟩
        | cons nextP nextRest =>
          simp only [hRest, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, Pure.pure, Except.pure, Except.ok.injEq] at ran
          subst ran
          let job2 : Job := { job with work := .source { batch2 with files := nextP :: nextRest } }
          let final : QueueData := { d2 with jobs := d2.jobs ++ [job2] }
          obtain ⟨e', he', _, hSubS, hTailIn'⟩ := hTail2 entryS heS hTailInS
          obtain ⟨xp, hxpIn, hxpId⟩ := hParInS
          have hWfFinal : final.WellFormed surplus := by
            refine ⟨hWf2B.distinct, hWf2B.contexts,
              fun n c hg id hid => let ⟨x, ha, hw⟩ := hWf2B.waiters n c hg id hid; ⟨x, ha, hw.resolve_right (by simp)⟩,
              ?_, ?_,
              fun w hw => let ⟨x, ha, hw⟩ := hWf2B.events w hw; ⟨x, ha, hw.resolve_right (by simp)⟩,
              hWf2B.queueKeys, hWf2B.channelKeys, hWf2B.idBound, ?_, ?_, ?_, hWf2B.tailFresh,
              hWf2B.nonFreshCommand, ?_, ?_⟩
            · intro j hj hb
              rcases List.mem_append.mp hj with hOld | hNew
              · obtain ⟨x, ha, hw⟩ := hWf2B.foreground j hOld hb
                exact ⟨x, ha, hw.resolve_right (by simp)⟩
              · simp only [List.mem_singleton] at hNew; subst hNew
                obtain ⟨y, hatY, hW⟩ := wf.foreground job hMem hBg
                obtain ⟨eOld, heOld, hHdOld, _⟩ := hParentHead hBg y hatY
                obtain ⟨e1, he1, _, _, hHd1⟩ := hEnt2 eOld heOld
                have hyIn : y ∈ d2.allItems := by
                  cases hL : e1.2 with
                  | nil => exact absurd (hHd1 y hHdOld) (by simp [hL])
                  | cons hd tl =>
                    have hH := hHd1 y hHdOld
                    simp only [hL, List.head?_cons, Option.some.injEq] at hH
                    rw [hH] at hL
                    exact (mem_allItems_iff d2 y).mpr ⟨e1, he1, by simp [hL]⟩
                have hyId := (itemAt_eq_some_iff q wf.distinct _ y).mp hatY |>.2
                exact ⟨y, (itemAt_eq_some_iff d2 hWf2B.distinct _ y).mpr ⟨hyIn, hyId⟩, hW⟩
            · intro k
              have hDB := hWf2B.sourceDepth k
              change (get q1Base.sourceDepth k).getD 0 = d2.jobs.countP (sourceJobFor k) + d2.allItems.countP (sourceCallbackFor k) + surplus k at hDB
              change (get d2.sourceDepth k).getD 0 = (d2.jobs ++ [job2]).countP (sourceJobFor k) + d2.allItems.countP (sourceCallbackFor k) + surplus k
              rw [hD2SD, List.countP_append]
              by_cases hEq : job.prepared.client = k
              · subst hEq
                have h1 := hDepthShift job.prepared.client
                simp only [beq_self_eq_true, ↓reduceIte] at h1
                simp only [q1Base, get_put_same, Option.getD_some] at hDB
                simp only [job2, sourceJobFor, List.countP_cons, List.countP_nil, beq_self_eq_true, ↓reduceIte]
                omega
              · simp only [q1Base, get_put_ne _ job.prepared.client k _ hEq] at hDB
                simp only [job2, sourceJobFor, List.countP_cons, List.countP_nil, hEq, beq_iff_eq, ↓reduceIte, Nat.add_zero]
                exact hDB
            · rw [List.map_append, List.map_singleton]
              refine List.nodup_append.mpr ⟨hWf2B.jobIds, by simp, ?_⟩
              intro a ha b hb eq
              subst eq
              simp only [List.mem_singleton] at hb
              obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ha
              rw [hD2J] at hj
              have hNe := (List.mem_filter.mp hj).2
              simp [job2] at hb
              simp [hb] at hNe
            · intro j hj
              rcases List.mem_append.mp hj with hOld | hNew
              · exact hWf2B.jobBound j hOld
              · simp only [List.mem_singleton] at hNew; subst hNew
                exact Nat.lt_of_lt_of_le (wf.jobBound job hMem) hNidLe
            · intro j hj hb
              rcases List.mem_append.mp hj with hOld | hNew
              · exact hWf2B.jobContexts j hOld hb
              · simp only [List.mem_singleton] at hNew; subst hNew
                exact hCtxPres job.prepared.parent.context (wf.jobContexts job hMem hBg)
            · have hPermW : final.waitRefs.Perm (q1.waitRefs ++ [job.prepared.parent.id]) := by
                unfold QueueData.waitRefs
                dsimp only [final, job2]
                rw [hD2J, hD2Ch, hD2Ev]
                simp only [hBg, List.filter_append, List.filter_cons, Bool.not_false, ↓reduceIte,
                  List.filter_nil, List.map_append, List.map_cons, List.map_nil]
                have p1 := List.Perm.append_left
                  (q1.channels.flatMap (fun (_, ch) => ch.waiters ++ ch.lockers) ++
                    (q1.jobs.filter (!·.background)).map (fun j => j.prepared.parent.id))
                  (List.perm_append_comm (l₁ := [job.prepared.parent.id]) (l₂ := q1.eventWaiters.map EventWaiter.item))
                simp only [List.append_assoc] at p1 ⊢
                exact p1
              apply hPermW.symm.nodup
              refine List.nodup_append.mpr ⟨hWf1Base.uniqueWaits, by simp, ?_⟩
              intro a ha b hb eq
              subst eq
              simp only [List.mem_singleton] at hb
              subst hb
              exact hNotRefParent hBg ha
            · intro j hj b hw
              rcases List.mem_append.mp hj with hOld | hNew
              · exact hWf2B.sourceJobs j hOld b hw
              · simp only [List.mem_singleton] at hNew; subst hNew
                simp only [job2, Work.source.injEq] at hw
                subst hw
                exact ⟨hBg, e', he', ⟨xp, hSubS xp hxpIn, hxpId⟩, hTailIn'⟩
          simpa only [completeJobSurplus, hWork, hFiles, hRest] using And.intro hWfFinal hD2Cfg

theorem completeJob_wf {q : QueueData} (wf : q.WellFormed surplus) (hCfg : q.cfgFinished = true)
    (p : Params) (st : State) (job : Job) (hMem : job ∈ q.jobs)
    (out : QueueData) (ran : completeJob p st q job = .ok out) :
    out.WellFormed surplus ∧ out.cfgFinished = q.cfgFinished := by
  obtain ⟨valid, cfg⟩ := completeJob_wf_phase wf p st job hMem out ran
  refine ⟨?_, cfg⟩
  revert valid
  unfold completeJobSurplus
  split
  · split <;> simp [hCfg]
  · exact id

end Tmuxspec.Server.Queue
