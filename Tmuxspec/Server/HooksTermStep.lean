import Tmuxspec.Server.HooksTermFire
import Tmuxspec.Server.QueueSourceThm

namespace Tmuxspec.Server.Queue

open Parse (bytes)

theorem dropWhile_split {α : Type} (f : α → Bool) (xs : List α) :
    xs = xs.takeWhile f ++ xs.dropWhile f ∧
    (∀ x ∈ xs.takeWhile f, f x = true) ∧
    (∀ k rest, xs.dropWhile f = k :: rest → f k = false) := by
  induction xs with
  | nil => exact ⟨rfl, (fun _ h => by cases h), (fun _ _ h => by cases h)⟩
  | cons a as ih =>
    cases hfa : f a with
    | true =>
      obtain ⟨hEq, hTake, hDrop⟩ := ih
      refine ⟨?_, ?_, ?_⟩
      · simp only [List.takeWhile_cons, List.dropWhile_cons, hfa, ↓reduceIte, List.cons_append]
        exact congrArg (a :: ·) hEq
      · intro x hx
        simp only [List.takeWhile_cons, hfa, ↓reduceIte, List.mem_cons] at hx
        rcases hx with rfl | hx'
        · exact hfa
        · exact hTake x hx'
      · intro k rest hD
        simp only [List.dropWhile_cons, hfa, ↓reduceIte] at hD
        exact hDrop k rest hD
    | false =>
      refine ⟨?_, ?_, ?_⟩
      · simp [hfa]
      · intro x hx
        simp [hfa] at hx
      · intro k rest hD
        simp only [List.dropWhile_cons, hfa, Bool.false_eq_true, ↓reduceIte, List.cons.injEq] at hD
        exact hD.1 ▸ hfa

theorem not_ready_to_waiting {q : QueueData} {k : Option Nat}
    (h : (!((items q k).head?.any (·.phase != .waiting))) = true) :
    (items q k).head?.all (·.phase == .waiting) = true := by
  cases hHd : (items q k).head? with
  | none => rfl
  | some it =>
    rw [hHd] at h
    cases hPh : it.phase with
    | waiting => simp [hPh]
    | fresh => simp [hPh] at h
    | continued => simp [hPh] at h

theorem ready_head_some {q : QueueData} {k : Option Nat}
    (h : (!((items q k).head?.any (·.phase != .waiting))) = false) :
    (items q k).head?.isSome = true := by
  cases hHd : (items q k).head? with
  | none => simp [hHd] at h
  | some _ => rfl

theorem startScan_keys_nodup (st : State) : (startScan st).keys.Nodup := by
  have hAux : ∀ (cs : List Client) (n : Nat),
      ((cs.zipIdx n).map (fun (_, id) => some id)).Nodup ∧
      ∀ k ∈ (cs.zipIdx n).map (fun (_, id) => some id), ∃ m, n ≤ m ∧ k = some m := by
    intro cs
    induction cs with
    | nil => intro n; exact ⟨List.nodup_nil, fun _ h => by cases h⟩
    | cons c cs ih =>
      intro n
      obtain ⟨hNd, hGe⟩ := ih (n + 1)
      simp only [List.zipIdx_cons, List.map_cons]
      refine ⟨List.nodup_cons.mpr ⟨fun hMem => ?_, hNd⟩, fun k hk => ?_⟩
      · obtain ⟨m, hm, hEq⟩ := hGe (some n) hMem
        cases Option.some.inj hEq
        omega
      · rcases List.mem_cons.mp hk with rfl | hIn
        · exact ⟨n, Nat.le_refl n, rfl⟩
        · obtain ⟨m, hm, hEq⟩ := hGe k hIn
          exact ⟨m, Nat.le_of_succ_le hm, hEq⟩
  obtain ⟨hNd, hGe⟩ := hAux st.clients 0
  unfold startScan
  dsimp only
  refine List.nodup_cons.mpr ⟨fun hMem => ?_, hNd⟩
  obtain ⟨_, _, hEq⟩ := hGe none hMem
  cases hEq

theorem action_fire_dropped (p : Params) (q : QueueData) (scan : Scan)
    (key : Option Nat) (item : Item) (rest : List (Option Nat))
    (hAct : action p q scan = .fire key item rest) :
    ∃ tl dropped, rest = key :: tl ∧ scan.keys = dropped ++ rest ∧
      ∀ k ∈ dropped, (items q k).head?.all (·.phase == .waiting) = true := by
  unfold action at hAct
  dsimp only at hAct
  let pred : Option Nat → Bool := fun k => !((items q k).head?.any (·.phase != .waiting))
  obtain ⟨hSplit, hTake, _⟩ := dropWhile_split pred scan.keys
  cases hDrop : scan.keys.dropWhile pred with
  | nil =>
    change (match scan.keys.dropWhile pred with | _ => _) = _ at hAct
    rw [hDrop] at hAct
    dsimp only at hAct
    split at hAct
    · cases hAct
    · split at hAct
      · cases hAct
      · cases hJ : (p.chooseJob (q.jobs.map (·.id))).bind (fun id => q.jobs.find? (·.id == id)) <;> simp [hJ] at hAct
  | cons k ks =>
    change (match scan.keys.dropWhile pred with | _ => _) = _ at hAct
    rw [hDrop] at hAct
    dsimp only at hAct
    cases hHd : (items q k).head? with
    | none => simp [hHd] at hAct
    | some it =>
      simp only [hHd, Action.fire.injEq] at hAct
      obtain ⟨rfl, rfl, rfl⟩ := hAct
      refine ⟨ks, scan.keys.takeWhile pred, rfl, hDrop ▸ hSplit, fun x hx => ?_⟩
      exact not_ready_to_waiting (hTake x hx)

theorem action_rescan_progressed (p : Params) (q : QueueData) (scan : Scan)
    (hAct : action p q scan = .rescan) : scan.progressed = true := by
  unfold action at hAct
  dsimp only at hAct
  cases hDrop : scan.keys.dropWhile (fun k => !((items q k).head?.any (·.phase != .waiting))) with
  | cons k ks =>
    simp only [hDrop] at hAct
    cases hHd : (items q k).head? <;> simp [hHd] at hAct
  | nil =>
    simp only [hDrop] at hAct
    cases hPr : scan.progressed with
    | true => rfl
    | false =>
      simp only [hPr, Bool.false_eq_true, ↓reduceIte] at hAct
      split at hAct
      · cases hAct
      · cases hJ : (p.chooseJob (q.jobs.map (·.id))).bind (fun id => q.jobs.find? (·.id == id)) <;> simp [hJ] at hAct

theorem action_no_outside {StateOk : State → Prop} {p : Params} {tree : SourceTree} {hooks : List Bytes}
    {calls : Bytes → Bytes → Prop}
    (inp : TermInputs StateOk p tree hooks calls) (q : QueueData) (scan : Scan) (reason : Bytes) :
    action p q scan ≠ .outside reason := by
  intro hAct
  unfold action at hAct
  dsimp only at hAct
  cases hDrop : scan.keys.dropWhile (fun k => !((items q k).head?.any (·.phase != .waiting))) with
  | cons k ks =>
    simp only [hDrop] at hAct
    cases hHd : (items q k).head? <;> simp [hHd] at hAct
  | nil =>
    simp only [hDrop] at hAct
    cases hPr : scan.progressed with
    | true => simp [hPr] at hAct
    | false =>
      simp only [hPr, Bool.false_eq_true, ↓reduceIte] at hAct
      cases hEmp : q.jobs.isEmpty with
      | true => simp [hEmp] at hAct
      | false =>
        simp only [hEmp, Bool.false_eq_true, ↓reduceIte] at hAct
        have hNe : q.jobs ≠ [] := fun h => by simp [h] at hEmp
        have hIdsNe : q.jobs.map (·.id) ≠ [] := fun h => hNe (List.map_eq_nil_iff.mp h)
        obtain ⟨id, hIdIn, hChoose⟩ := inp.chooseJobTotal (q.jobs.map (·.id)) hIdsNe
        obtain ⟨j, hJIn, hJId⟩ := List.mem_map.mp hIdIn
        cases hFind : q.jobs.find? (·.id == id) with
        | some job => simp [hChoose, hFind] at hAct
        | none =>
          have hFalse := List.find?_eq_none.mp hFind j hJIn
          simp [hJId] at hFalse

theorem action_stop_spec_phase {StateOk : State → Prop} {p : Params} {hooks : List Bytes} {calls : Bytes → Bytes → Prop}
    {maxClients : Nat} {finished : Bool} {surplus : Option Nat → Nat} (s : QState) (scan : Scan)
    (inv : TermInv StateOk p hooks calls maxClients s scan (surplus := surplus) (finished := finished))
    (hAct : action p s.queue scan = .stop) :
    s.queue.WellFormed surplus ∧ s.queue.cfgFinished = finished ∧ s.queue.jobs = [] ∧
    ∀ k ∈ (startScan s.state).keys, (items s.queue k).head?.all (·.phase == .waiting) = true := by
  unfold action at hAct
  dsimp only at hAct
  let pred : Option Nat → Bool := fun k => !((items s.queue k).head?.any (·.phase != .waiting))
  obtain ⟨hSplit, hTake, hDropFalse⟩ := dropWhile_split pred scan.keys
  cases hDrop : scan.keys.dropWhile pred with
  | cons k ks =>
    change (match scan.keys.dropWhile pred with | _ => _) = _ at hAct
    rw [hDrop] at hAct
    dsimp only at hAct
    have hSome := ready_head_some (hDropFalse k ks hDrop)
    cases hHd : (items s.queue k).head? with
    | none => simp [hHd] at hSome
    | some it => simp [hHd] at hAct
  | nil =>
    change (match scan.keys.dropWhile pred with | _ => _) = _ at hAct
    rw [hDrop] at hAct
    dsimp only at hAct
    cases hPr : scan.progressed with
    | true => simp [hPr] at hAct
    | false =>
      simp only [hPr, Bool.false_eq_true, ↓reduceIte] at hAct
      cases hEmp : s.queue.jobs.isEmpty with
      | false =>
        simp only [hEmp, Bool.false_eq_true, ↓reduceIte] at hAct
        cases hJ : (p.chooseJob (s.queue.jobs.map (·.id))).bind (fun id => s.queue.jobs.find? (·.id == id)) <;> simp [hJ] at hAct
      | true =>
        have hJobsNil : s.queue.jobs = [] := by
          cases hJ : s.queue.jobs with
          | nil => rfl
          | cons _ _ => simp [hJ] at hEmp
        obtain ⟨pre, hKeys, hPre⟩ := inv.scanInv hPr
        refine ⟨inv.wf, inv.cfg, hJobsNil, fun k hk => ?_⟩
        rw [hKeys] at hk
        rcases List.mem_append.mp hk with hInPre | hInScan
        · exact hPre k hInPre
        · rw [hDrop, List.append_nil] at hSplit
          rw [hSplit] at hInScan
          exact not_ready_to_waiting (hTake k hInScan)

theorem action_stop_spec {StateOk : State → Prop} {p : Params} {hooks : List Bytes} {calls : Bytes → Bytes → Prop}
    {maxClients : Nat} (s : QState) (scan : Scan)
    (inv : TermInv StateOk p hooks calls maxClients s scan)
    (hAct : action p s.queue scan = .stop) :
    s.queue.WellFormed ∧ s.queue.cfgFinished = true ∧ s.queue.jobs = [] ∧
    ∀ k ∈ (startScan s.state).keys, (items s.queue k).head?.all (·.phase == .waiting) = true :=
  action_stop_spec_phase s scan inv hAct

theorem advance_no_outside_phase {StateOk : State → Prop} {p : Params} {tree : SourceTree} {hooks : List Bytes}
    {calls : Bytes → Bytes → Prop} {rank : Bytes → Nat} {maxClients : Nat} {finished : Bool} {surplus : Option Nat → Nat}
    (inp : TermInputs StateOk p tree hooks calls)
    (hRankLt : ∀ h ∈ hooks, rank h < hooks.length)
    (hRankDec : ∀ a ∈ hooks, ∀ b ∈ hooks, calls a b → rank b < rank a)
    (s : QState) (scan : Scan) (inv : TermInv StateOk p hooks calls maxClients s scan (surplus := surplus) (finished := finished))
    (reason : Bytes) :
    advance p s (action p s.queue scan) scan ≠ .error (.outside reason) := by
  intro hAdv
  cases hAct : action p s.queue scan with
  | stop =>
    rw [hAct] at hAdv
    simp only [advance, Except.error.injEq] at hAdv
    unfold stopped at hAdv
    split at hAdv <;> cases hAdv
  | outside r => exact action_no_outside inp s.queue scan r hAct
  | rescan =>
    rw [hAct] at hAdv
    simp [advance] at hAdv
  | complete job =>
    rw [hAct] at hAdv
    have hMem := action_complete_mem p s.queue scan job hAct
    obtain ⟨out, hComp, _, _⟩ := completeJob_step_phase (rank := rank) inp inv hMem
    simp [advance, hComp] at hAdv
  | fire key item rest =>
    rw [hAct] at hAdv
    obtain ⟨hHd, hNW⟩ := action_fire_spec p s.queue scan key item rest hAct
    obtain ⟨next, _, hFire, _⟩ := fireItem_step_phase inp hRankLt hRankDec inv hHd hNW
    simp [advance, hFire] at hAdv

theorem advance_no_outside {StateOk : State → Prop} {p : Params} {tree : SourceTree} {hooks : List Bytes}
    {calls : Bytes → Bytes → Prop} {rank : Bytes → Nat} {maxClients : Nat}
    (inp : TermInputs StateOk p tree hooks calls)
    (hRankLt : ∀ h ∈ hooks, rank h < hooks.length)
    (hRankDec : ∀ a ∈ hooks, ∀ b ∈ hooks, calls a b → rank b < rank a)
    (s : QState) (scan : Scan) (inv : TermInv StateOk p hooks calls maxClients s scan)
    (reason : Bytes) :
    advance p s (action p s.queue scan) scan ≠ .error (.outside reason) :=
  advance_no_outside_phase inp hRankLt hRankDec s scan inv reason

theorem advance_step {StateOk : State → Prop} {p : Params} {tree : SourceTree} {hooks : List Bytes}
    {calls : Bytes → Bytes → Prop} {rank : Bytes → Nat} {maxClients : Nat}
    (inp : TermInputs StateOk p tree hooks calls)
    (hRankLt : ∀ h ∈ hooks, rank h < hooks.length)
    (hRankDec : ∀ a ∈ hooks, ∀ b ∈ hooks, calls a b → rank b < rank a)
    (s : QState) (scan : Scan) (next : QState) (sc' : Scan)
    (inv : TermInv StateOk p hooks calls maxClients s scan)
    (hAdv : advance p s (action p s.queue scan) scan = .ok (next, sc')) :
    TermInv StateOk p hooks calls maxClients next sc' ∧
    DrainPairLt (queueElems (50 * (maxClients + 1)) (ctxRankOf hooks rank) next.queue, if sc'.progressed then 1 else 0)
      (queueElems (50 * (maxClients + 1)) (ctxRankOf hooks rank) s.queue, if scan.progressed then 1 else 0) := by
  cases hAct : action p s.queue scan with
  | stop | outside _ =>
    rw [hAct] at hAdv
    simp [advance] at hAdv
  | rescan =>
    have hProg := action_rescan_progressed p s.queue scan hAct
    rw [hAct] at hAdv
    simp only [advance, Except.ok.injEq, Prod.mk.injEq] at hAdv
    obtain ⟨rfl, rfl⟩ := hAdv
    refine ⟨⟨inv.wf, inv.cfg, inv.cb, inv.stateOk, inv.pendingHooksOk, inv.clientsLe, inv.openClients, inv.openLe,
      inv.noClientlessErr, inv.cmdsOk, inv.jobsOk, scanInv_startScan s⟩, ?_⟩
    exact Or.inr ⟨rfl, by simp [startScan, hProg]⟩
  | complete job =>
    have hMem := action_complete_mem p s.queue scan job hAct
    obtain ⟨out, hComp, hMSet, hInvOut⟩ := completeJob_step (rank := rank) inp inv hMem
    rw [hAct] at hAdv
    simp only [advance, hComp, Except.ok.injEq, Prod.mk.injEq] at hAdv
    obtain ⟨rfl, rfl⟩ := hAdv
    exact ⟨hInvOut, Or.inl hMSet⟩
  | fire key item rest =>
    obtain ⟨hHd, hNW⟩ := action_fire_spec p s.queue scan key item rest hAct
    obtain ⟨tl, dropped, hRestEq, hKeysDrop, hDroppedWait⟩ := action_fire_dropped p s.queue scan key item rest hAct
    obtain ⟨next0, hFire, hMSet, hWfN, hCfgN, hCbN, hStN, hPendN, hClN, hOClN, hOLeN, hNoErrN, hCmdsN, hJobsN, hNotProg⟩ :=
      fireItem_step inp hRankLt hRankDec inv hHd hNW
    rw [hAct] at hAdv
    simp only [advance, hFire, Except.ok.injEq, Prod.mk.injEq] at hAdv
    obtain ⟨rfl, rfl⟩ := hAdv
    have hScanInv : ScanInv next0 ⟨rest, scan.progressed || (item.phase == .fresh && !((itemAt next0.queue item.id).any (·.phase == .waiting)))⟩ := by
      intro hProgF
      have hScanF : scan.progressed = false := by
        cases h : scan.progressed <;> simp_all
      have hItemF : (item.phase == .fresh && !((itemAt next0.queue item.id).any (·.phase == .waiting))) = false := by
        cases h : (item.phase == .fresh && !((itemAt next0.queue item.id).any (·.phase == .waiting))) <;> simp_all
      obtain ⟨hStEq, hOtherQ⟩ := hNotProg hItemF
      obtain ⟨pre, hPreKeys, hPreWait⟩ := inv.scanInv hScanF
      have hAllKeys : (startScan next0.state).keys = (pre ++ dropped) ++ rest := by
        rw [hStEq, hPreKeys, hKeysDrop, List.append_assoc]
      refine ⟨pre ++ dropped, hAllKeys, fun k hk => ?_⟩
      have hNd : ((pre ++ dropped) ++ (key :: tl)).Nodup := by
        rw [← hRestEq, ← hAllKeys]
        exact startScan_keys_nodup next0.state
      have hNeKey : k ≠ key := by
        intro hEq
        subst hEq
        have hDisj := (List.nodup_append.mp hNd).2.2 k hk k (List.mem_cons_self ..)
        exact hDisj rfl
      rw [hOtherQ k hNeKey]
      rcases List.mem_append.mp hk with hInPre | hInDrop
      · exact hPreWait k hInPre
      · exact hDroppedWait k hInDrop
    exact ⟨⟨hWfN, hCfgN, hCbN, hStN, hPendN, hClN, hOClN, hOLeN, hNoErrN, hCmdsN, hJobsN, hScanInv⟩, Or.inl hMSet⟩

def startupDrainRank (maxClients : Nat) (ctxRank : Context → Nat) (s : QState) (scan : Scan)
    (surplus : Option Nat → Nat) : Nat × Nat × (List ElemKey × Nat) :=
  (startupReadBudget maxClients s.queue surplus, startupSourceWork s.queue,
    queueElems (50 * (maxClients + 1)) ctxRank s.queue, if scan.progressed then 1 else 0)

theorem startupDrainRank_of_queuePhaseLt {maxClients : Nat} {ctxRank : Context → Nat}
    {after before : QState} {afterScan beforeScan : Scan}
    {afterSurplus beforeSurplus : Option Nat → Nat}
    (lt : QueuePhaseLt false maxClients ctxRank after.queue before.queue afterSurplus beforeSurplus) :
    StartupBudgetLt DrainPairLt
      (startupDrainRank maxClients ctxRank after afterScan afterSurplus)
      (startupDrainRank maxClients ctxRank before beforeScan beforeSurplus) := by
  rcases lt with budget | ⟨sameBudget, work | ⟨sameWork, queueLt⟩⟩
  · exact Prod.Lex.left _ _ budget
  · unfold startupDrainRank
    rw [sameBudget]
    exact Prod.Lex.right _ (Prod.Lex.left _ _ work)
  · unfold startupDrainRank
    rw [sameBudget, sameWork]
    exact Prod.Lex.right _ (Prod.Lex.right _ (Or.inl queueLt))

theorem advance_step_startup {StateOk : State → Prop} {p : Params} {tree : SourceTree} {hooks : List Bytes}
    {calls : Bytes → Bytes → Prop} {rank : Bytes → Nat} {maxClients : Nat} {surplus : Option Nat → Nat}
    (inp : TermInputs StateOk p tree hooks calls)
    (hRankLt : ∀ h ∈ hooks, rank h < hooks.length)
    (hRankDec : ∀ a ∈ hooks, ∀ b ∈ hooks, calls a b → rank b < rank a)
    (s : QState) (scan : Scan) (next : QState) (sc' : Scan)
    (inv : TermInv StateOk p hooks calls maxClients s scan (surplus := surplus) (finished := false))
    (hAdv : advance p s (action p s.queue scan) scan = .ok (next, sc')) :
    ∃ nextSurplus,
      TermInv StateOk p hooks calls maxClients next sc' (surplus := nextSurplus) (finished := false) ∧
      StartupBudgetLt DrainPairLt
        (startupDrainRank maxClients (ctxRankOf hooks rank) next sc' nextSurplus)
        (startupDrainRank maxClients (ctxRankOf hooks rank) s scan surplus) := by
  cases hAct : action p s.queue scan with
  | stop | outside _ =>
    rw [hAct] at hAdv
    simp [advance] at hAdv
  | rescan =>
    have hProg := action_rescan_progressed p s.queue scan hAct
    rw [hAct] at hAdv
    simp only [advance, Except.ok.injEq, Prod.mk.injEq] at hAdv
    obtain ⟨rfl, rfl⟩ := hAdv
    refine ⟨surplus, ⟨inv.wf, inv.cfg, inv.cb, inv.stateOk, inv.pendingHooksOk, inv.clientsLe, inv.openClients, inv.openLe,
      inv.noClientlessErr, inv.cmdsOk, inv.jobsOk, scanInv_startScan s⟩, ?_⟩
    apply Prod.Lex.right
    apply Prod.Lex.right
    exact Or.inr ⟨rfl, by simp [startScan, hProg]⟩
  | complete job =>
    have hMem := action_complete_mem p s.queue scan job hAct
    obtain ⟨out, hComp, hMSet, hInvOut⟩ := completeJob_step_phase (rank := rank) inp inv hMem
    rw [hAct] at hAdv
    simp only [advance, hComp, Except.ok.injEq, Prod.mk.injEq] at hAdv
    obtain ⟨rfl, rfl⟩ := hAdv
    exact ⟨_, hInvOut, startupDrainRank_of_queuePhaseLt hMSet⟩
  | fire key item rest =>
    obtain ⟨hHd, hNW⟩ := action_fire_spec p s.queue scan key item rest hAct
    obtain ⟨tl, dropped, hRestEq, hKeysDrop, hDroppedWait⟩ := action_fire_dropped p s.queue scan key item rest hAct
    obtain ⟨next0, nextSurplus, hFire, hMSet, hWfN, hCfgN, hCbN, hStN, hPendN, hClN, hOClN, hOLeN, hNoErrN, hCmdsN, hJobsN, hNotProg⟩ :=
      fireItem_step_phase inp hRankLt hRankDec inv hHd hNW
    rw [hAct] at hAdv
    simp only [advance, hFire, Except.ok.injEq, Prod.mk.injEq] at hAdv
    obtain ⟨rfl, rfl⟩ := hAdv
    have hScanInv : ScanInv next0 ⟨rest, scan.progressed || (item.phase == .fresh && !((itemAt next0.queue item.id).any (·.phase == .waiting)))⟩ := by
      intro hProgF
      have hScanF : scan.progressed = false := by
        cases h : scan.progressed <;> simp_all
      have hItemF : (item.phase == .fresh && !((itemAt next0.queue item.id).any (·.phase == .waiting))) = false := by
        cases h : (item.phase == .fresh && !((itemAt next0.queue item.id).any (·.phase == .waiting))) <;> simp_all
      obtain ⟨hStEq, hOtherQ⟩ := hNotProg hItemF
      obtain ⟨pre, hPreKeys, hPreWait⟩ := inv.scanInv hScanF
      have hAllKeys : (startScan next0.state).keys = (pre ++ dropped) ++ rest := by
        rw [hStEq, hPreKeys, hKeysDrop, List.append_assoc]
      refine ⟨pre ++ dropped, hAllKeys, fun k hk => ?_⟩
      have hNd : ((pre ++ dropped) ++ (key :: tl)).Nodup := by
        rw [← hRestEq, ← hAllKeys]
        exact startScan_keys_nodup next0.state
      have hNeKey : k ≠ key := by
        intro hEq
        subst hEq
        have hDisj := (List.nodup_append.mp hNd).2.2 k hk k (List.mem_cons_self ..)
        exact hDisj rfl
      rw [hOtherQ k hNeKey]
      rcases List.mem_append.mp hk with hInPre | hInDrop
      · exact hPreWait k hInPre
      · exact hDroppedWait k hInDrop
    exact ⟨nextSurplus, ⟨hWfN, hCfgN, hCbN, hStN, hPendN, hClN, hOClN, hOLeN, hNoErrN, hCmdsN, hJobsN, hScanInv⟩, startupDrainRank_of_queuePhaseLt hMSet⟩

theorem drain_terminates {StateOk : State → Prop} {p : Params} {tree : SourceTree} {hooks : List Bytes}
    {calls : Bytes → Bytes → Prop}
    (inp : TermInputs StateOk p tree hooks calls)
    (q : QState)
    (wf : q.queue.WellFormed) (hCfg : q.queue.cfgFinished = true) (cb : CtxBound q.queue)
    (hStateOk : StateOk q.state) (hPendingHooks : PendingHooksOk StateOk q.queue)
    (hOpenClients : ∀ cid, q.queue.openSources (some cid) > 0 → cid < q.state.clients.length)
    (hOpenLe : ∀ k, q.queue.openSources k ≤ 50)
    (hNoErr : NoClientlessParseError q.queue)
    (hCmds : ∀ it ∈ q.queue.allItems, ∀ cmd, it.body = .command cmd →
      CmdInGraph p hooks calls (contextAt q.queue it.context) cmd)
    (hJobs : ∀ j ∈ q.queue.jobs, JobOk p hooks calls q.queue j) :
    ∃ f final,
      (drain p f q (startScan q.state) = .done final ∨
        drain p f q (startScan q.state) = .blocked final) ∧
      final.queue.WellFormed ∧
      final.queue.cfgFinished = true ∧
      final.queue.jobs = [] ∧
      (∀ k ∈ (startScan final.state).keys,
        (items final.queue k).head?.all (·.phase == .waiting) = true) ∧
      (drain p f q (startScan q.state) = .done final → ∀ e ∈ final.queue.queues, e.2 = []) ∧
      (drain p f q (startScan q.state) = .blocked final → ∃ e ∈ final.queue.queues, e.2 ≠ []) := by
  obtain ⟨rank, hRankLt, hRankDec⟩ := acyclic_rank hooks calls inp.acyclic
  exact drain_terminates_of_mset p (50 * (q.state.clients.length + 1)) (ctxRankOf hooks rank)
    (TermInv StateOk p hooks calls q.state.clients.length)
    (advance_no_outside inp hRankLt hRankDec)
    action_stop_spec
    (advance_step inp hRankLt hRankDec)
    q (startScan q.state)
    ⟨wf, hCfg, cb, hStateOk, hPendingHooks, Nat.le_refl _, hOpenClients, hOpenLe, hNoErr, hCmds, hJobs, scanInv_startScan q⟩

def QueueData.sourceDepthSurplus (q : QueueData) (owner : Option Nat) : Nat :=
  (get q.sourceDepth owner).getD 0 - q.openSources owner

def QueueData.StartupWellFormed (q : QueueData) : Prop :=
  q.WellFormed q.sourceDepthSurplus

theorem QueueData.WellFormed.sourceDepthSurplus_eq {q : QueueData} {surplus : Option Nat → Nat}
    (wf : q.WellFormed surplus) : q.sourceDepthSurplus = surplus := by
  funext owner
  simp [QueueData.sourceDepthSurplus, wf.sourceDepth owner]

theorem QueueData.startupWellFormed_iff {q : QueueData} :
    q.StartupWellFormed ↔ ∃ surplus, q.WellFormed surplus := by
  constructor
  · exact fun wf => ⟨q.sourceDepthSurplus, wf⟩
  · rintro ⟨_, wf⟩
    unfold QueueData.StartupWellFormed
    rw [wf.sourceDepthSurplus_eq]
    exact wf

theorem QueueData.StartupWellFormed.sourceDepthCovers {q : QueueData} (wf : q.StartupWellFormed) :
    q.SourceDepthCovers :=
  QueueData.WellFormed.sourceDepthCovers wf

theorem startupReadBudget_eq_recorded (maxClients : Nat) {q : QueueData} {surplus : Option Nat → Nat}
    (wf : q.WellFormed surplus) :
    startupReadBudget maxClients q surplus =
      ((sourceOwners maxClients).map fun k =>
        50 - ((get q.sourceDepth k).getD 0 - q.allItems.countP (sourceCallbackFor k))).sum := by
  unfold startupReadBudget
  congr 1
  apply List.map_congr_left
  intro k _
  rw [wf.sourceDepth, QueueData.openSources]
  omega

theorem drain_startup_terminates {StateOk : State → Prop} {p : Params} {tree : SourceTree} {hooks : List Bytes}
    {calls : Bytes → Bytes → Prop}
    (inp : TermInputs StateOk p tree hooks calls)
    (q : QState)
    (wf : q.queue.StartupWellFormed) (hCfg : q.queue.cfgFinished = false) (cb : CtxBound q.queue)
    (hStateOk : StateOk q.state) (hPendingHooks : PendingHooksOk StateOk q.queue)
    (hOpenClients : ∀ cid, q.queue.openSources (some cid) > 0 → cid < q.state.clients.length)
    (hOpenLe : ∀ k, q.queue.openSources k ≤ 50)
    (hNoErr : NoClientlessParseError q.queue)
    (hCmds : ∀ it ∈ q.queue.allItems, ∀ cmd, it.body = .command cmd →
      CmdInGraph p hooks calls (contextAt q.queue it.context) cmd)
    (hJobs : ∀ j ∈ q.queue.jobs, JobOk p hooks calls q.queue j) :
    ∃ f final,
      (drain p f q (startScan q.state) = .done final ∨
        drain p f q (startScan q.state) = .blocked final) ∧
      final.queue.StartupWellFormed ∧
      final.queue.cfgFinished = false ∧
      final.queue.jobs = [] ∧
      (∀ k ∈ (startScan final.state).keys,
        (items final.queue k).head?.all (·.phase == .waiting) = true) ∧
      (drain p f q (startScan q.state) = .done final → ∀ e ∈ final.queue.queues, e.2 = []) ∧
      (drain p f q (startScan q.state) = .blocked final → ∃ e ∈ final.queue.queues, e.2 ≠ []) := by
  obtain ⟨rank, hRankLt, hRankDec⟩ := acyclic_rank hooks calls inp.acyclic
  let maxClients := q.state.clients.length
  let inv : QState → Scan → Prop := fun s scan =>
    TermInv StateOk p hooks calls maxClients s scan (surplus := s.queue.sourceDepthSurplus) (finished := false)
  obtain ⟨fuel, final, result, ⟨wellFormed, phase⟩, rest⟩ :=
    drain_terminates_of_rank (startupBudgetLt_wf drainPairLt_wf) p
      (fun s scan => startupDrainRank maxClients (ctxRankOf hooks rank) s scan s.queue.sourceDepthSurplus) inv
      (fun s => s.queue.StartupWellFormed ∧ s.queue.cfgFinished = false)
      (fun s scan hInv reason => advance_no_outside_phase inp hRankLt hRankDec s scan hInv reason)
      (fun s scan hInv stopped => by
        obtain ⟨valid, phase, rest⟩ := action_stop_spec_phase s scan hInv stopped
        exact ⟨⟨valid, phase⟩, rest⟩)
      (fun s scan next scan' hInv advanced => by
        obtain ⟨surplus, nextInv, decreases⟩ := advance_step_startup inp hRankLt hRankDec s scan next scan' hInv advanced
        have same := nextInv.wf.sourceDepthSurplus_eq
        constructor
        · change TermInv StateOk p hooks calls maxClients next scan'
            (surplus := next.queue.sourceDepthSurplus) (finished := false)
          rw [same]
          exact nextInv
        · simpa only [same] using decreases)
      q (startScan q.state)
      ⟨wf, hCfg, cb, hStateOk, hPendingHooks, Nat.le_refl _, hOpenClients, hOpenLe, hNoErr, hCmds, hJobs, scanInv_startScan q⟩
  exact ⟨fuel, final, result, wellFormed, phase, rest⟩

end Tmuxspec.Server.Queue
