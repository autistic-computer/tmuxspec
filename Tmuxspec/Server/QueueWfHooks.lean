import Tmuxspec.Server.QueueWfBase

namespace Tmuxspec.Server.Queue

variable {surplus : Option Nat → Nat}

open Parse (bytes)

theorem commandBodies_ctxValid (q : QueueData) (ctx : Nat) (cmds : List Command)
    (hasCtx : (get q.contexts ctx).isSome = true) :
    ∀ b ∈ commandBodies cmds, ∀ cmd, b = .command cmd → (get q.contexts ctx).isSome = true :=
  fun _ _ _ _ => hasCtx

theorem get_of_mem_fst {α β : Type} [BEq α] [LawfulBEq α] {xs : List (α × β)}
    (nodup : (xs.map Prod.fst).Nodup) {e : α × β} (he : e ∈ xs) {k : α} (hk : e.1 = k) :
    get xs k = some e.2 := by
  cases e with
  | mk k' v =>
    dsimp only at hk
    subst hk
    exact (get_eq_some_iff_mem xs nodup k' v).mpr he

theorem head_preserved_of_entries {q next : QueueData} {key : Option Nat} {item : Item}
    (atHead : (items q key).head? = some item)
    (hKeys : (q.queues.map Prod.fst).Nodup)
    (hNextKeys : (next.queues.map Prod.fst).Nodup)
    (hEntries : ∀ entry ∈ q.queues, ∃ entry' ∈ next.queues,
      entry'.1 = entry.1 ∧ (∀ x ∈ entry.2, x ∈ entry'.2) ∧
      (∀ x, entry.2.head? = some x → entry'.2.head? = some x)) :
    (items next key).head? = some item := by
  cases hG : get q.queues key with
  | none => simp [items, hG] at atHead
  | some list =>
    have hMem := (get_eq_some_iff_mem q.queues hKeys key list).mp hG
    obtain ⟨entry', he', hk, _, hHead⟩ := hEntries (key, list) hMem
    have hG' : get next.queues key = some entry'.2 := get_of_mem_fst hNextKeys he' hk
    simp only [items, hG, Option.getD_some] at atHead
    simp only [items, hG', Option.getD_some]
    exact hHead item atHead

theorem setChannel_keys_nodup (q : QueueData) (name : Bytes) (ch : Option Channel)
    (nodup : (q.channels.map Prod.fst).Nodup) :
    ((setChannel q name ch).channels.map Prod.fst).Nodup := by
  cases ch with
  | none => exact filter_keys_nodup q.channels _ nodup
  | some c => exact put_keys_nodup q.channels name c nodup

theorem setChannel_waitRefs_segment_list (xs : List (Bytes × Channel)) (name : Bytes)
    (ch : Option Channel) (nodup : (xs.map Prod.fst).Nodup) :
    let oldList := (get xs name).elim [] (fun c => c.waiters ++ c.lockers)
    let newList := ch.elim [] (fun c => c.waiters ++ c.lockers)
    ∃ before after : List Nat,
      xs.flatMap (fun (kv : Bytes × Channel) => kv.2.waiters ++ kv.2.lockers) = before ++ oldList ++ after ∧
      (match ch with | some c => put xs name c | none => xs.filter (·.1 != name)).flatMap
        (fun (kv : Bytes × Channel) => kv.2.waiters ++ kv.2.lockers) = before ++ newList ++ after := by
  dsimp only
  cases ch with
  | some c =>
    dsimp only [Option.elim]
    induction xs with
    | nil => exact ⟨[], [], by simp [get], by simp [put]⟩
    | cons entry rest ih =>
      obtain ⟨k, v⟩ := entry
      obtain ⟨_, hRest⟩ := List.nodup_cons.mp nodup
      by_cases hEq : k = name
      · subst k
        exact ⟨[], rest.flatMap (fun (kv : Bytes × Channel) => kv.2.waiters ++ kv.2.lockers),
          by simp [get], by simp [put]⟩
      · obtain ⟨before, after, hOld, hNew⟩ := ih hRest
        refine ⟨(v.waiters ++ v.lockers) ++ before, after, ?_, ?_⟩
        · simp [get, hEq, hOld, List.append_assoc]
        · simp [put, hEq, hNew, List.append_assoc]
  | none =>
    dsimp only [Option.elim]
    induction xs with
    | nil => exact ⟨[], [], by simp [get], by simp⟩
    | cons entry rest ih =>
      obtain ⟨k, v⟩ := entry
      obtain ⟨hFresh, hRest⟩ := List.nodup_cons.mp nodup
      by_cases hEq : k = name
      · subst k
        have hKeep : rest.filter (fun x => x.1 != name) = rest := by
          apply List.filter_eq_self.mpr
          intro p hp
          simp only [bne_iff_ne, ne_eq]
          intro eq
          exact hFresh (List.mem_map.mpr ⟨p, hp, eq⟩)
        exact ⟨[], rest.flatMap (fun (kv : Bytes × Channel) => kv.2.waiters ++ kv.2.lockers),
          by simp [get], by simp [hKeep]⟩
      · obtain ⟨before, after, hOld, hNew⟩ := ih hRest
        have hNeB : (k != name) = true := by simp [hEq]
        refine ⟨(v.waiters ++ v.lockers) ++ before, after, ?_, ?_⟩
        · simp [get, hEq, hOld, List.append_assoc]
        · simp [hNeB, hNew, List.append_assoc]

theorem setChannel_waitRefs_segment (q : QueueData) (name : Bytes) (ch : Option Channel)
    (nodup : (q.channels.map Prod.fst).Nodup) :
    let oldList := (get q.channels name).elim [] (fun c => c.waiters ++ c.lockers)
    let newList := ch.elim [] (fun c => c.waiters ++ c.lockers)
    ∃ before after : List Nat,
      q.channels.flatMap (fun (_, c) => c.waiters ++ c.lockers) = before ++ oldList ++ after ∧
      (setChannel q name ch).channels.flatMap (fun (_, c) => c.waiters ++ c.lockers) =
        before ++ newList ++ after := by
  cases ch with
  | none => exact setChannel_waitRefs_segment_list q.channels name none nodup
  | some c => exact setChannel_waitRefs_segment_list q.channels name (some c) nodup

theorem insertBranch_wf {pending : Option Nat} {q : QueueData} (wf : q.WellFormedWith pending surplus)
    (p : Params) (st : State) (prep : Prepared) (branch : Option Parse.Value)
    (timing : Option Bool)
    (hasCtx : timing ≠ some true → (get q.contexts prep.parent.context).isSome = true) :
    let next := (insertBranch p st q prep branch timing).1
    next.WellFormedWith pending surplus ∧ next.cfgFinished = q.cfgFinished ∧
    (∀ entry ∈ q.queues, ∃ entry' ∈ next.queues,
      entry'.1 = entry.1 ∧ (∀ x ∈ entry.2, x ∈ entry'.2) ∧
      (∀ x, entry.2.head? = some x → entry'.2.head? = some x)) := by
  cases branch with
  | none =>
    exact ⟨wf, rfl, fun e he => ⟨e, he, rfl, fun _ h => h, fun _ h => h⟩⟩
  | some value =>
    have hParseSame : StructSame q (parseBranch p st q prep value
        (if timing == some false then some prep.parent else none)).1 := by
      cases value with
      | block list => exact StructSame.refl q
      | text text => exact parseInto_structSame p _ q false text
    unfold insertBranch
    dsimp only
    cases hPB : parseBranch p st q prep value
        (if timing == some false then some prep.parent else none) with
    | mk qP resP =>
      rw [hPB] at hParseSame
      have hWfP : qP.WellFormedWith pending surplus := wf.of_structSame hParseSame
      cases resP with
      | error msg =>
        dsimp only
        split
        · dsimp only
          by_cases hs : prep.targetClient.isSome = true
          · simp only [hs, ↓reduceIte]
            have s := hParseSame.trans (emit_structSame qP prep.targetClient .status (capitalize msg))
            exact ⟨wf.of_structSame s, s.cfgFinished, fun e he => ⟨e, s.queues.symm ▸ he, rfl, fun _ h => h, fun _ h => h⟩⟩
          · simp only [hs, Bool.false_eq_true, ↓reduceIte]
            exact ⟨hWfP, hParseSame.cfgFinished, fun e he => ⟨e, hParseSame.queues.symm ▸ he, rfl, fun _ h => h, fun _ h => h⟩⟩
        · dsimp only
          have s := hParseSame.trans (error_structSame st qP (if timing.isNone then prep.client else prep.parent.client) (some prep.command) msg)
          exact ⟨wf.of_structSame s, s.cfgFinished, fun e he => ⟨e, s.queues.symm ▸ he, rfl, fun _ h => h, fun _ h => h⟩⟩
      | ok cmds =>
        by_cases hBg : timing = some true
        · simp only [hBg, beq_self_eq_true, ↓reduceIte]
          obtain ⟨hWfC, hHasC, hQEq, hCfgC⟩ := freshContext_wf hWfP {}
          obtain ⟨hWfA, hCfgA, _, hEntA⟩ := append_wf hWfC prep.targetClient _ (commandBodies cmds)
            (commandBodies_ctxValid _ _ cmds hHasC) (commandBodies_noSource cmds)
          refine ⟨hWfA, hCfgA.trans (hCfgC.trans hParseSame.cfgFinished), ?_⟩
          intro e he
          exact hEntA e (hQEq.symm ▸ hParseSame.queues.symm ▸ he)
        · have hBgF : (timing == some true) = false := by simp [hBg]
          simp only [hBgF, Bool.false_eq_true, ↓reduceIte]
          have hCtxP : (get qP.contexts prep.parent.context).isSome = true := by
            rw [hParseSame.contexts]
            exact hasCtx hBg
          obtain ⟨hWfI, hCfgI, _, hEntI, _⟩ := insertAfter_wf hWfP prep.parent.id
            (if timing.isNone then prep.client else prep.parent.client)
            prep.parent.context (commandBodies cmds)
            (commandBodies_ctxValid _ _ cmds hCtxP) (commandBodies_noSource cmds)
          refine ⟨hWfI, hCfgI.trans hParseSame.cfgFinished, ?_⟩
          intro e he
          exact hEntI e (hParseSame.queues.symm ▸ he)

theorem insertHook_wf {pending : Option Nat} {q : QueueData} (wf : q.WellFormedWith pending surplus)
    (p : Params) (st : State) (prep : Prepared) (name : Bytes) (target : Option Find.FindState)
    (client : Option Nat) (out : QueueData)
    (ran : insertHook p st q prep name target client = .ok out) :
    out.WellFormedWith pending surplus ∧ out.cfgFinished = q.cfgFinished ∧
    (∀ entry ∈ q.queues, ∃ entry' ∈ out.queues,
      entry'.1 = entry.1 ∧ (∀ x ∈ entry.2, x ∈ entry'.2) ∧
      (∀ x, entry.2.head? = some x → entry'.2.head? = some x)) := by
  unfold insertHook at ran
  dsimp only at ran
  split at ran
  · simp only [Pure.pure, Except.pure, Except.ok.injEq] at ran
    subst ran
    exact ⟨wf, rfl, fun e he => ⟨e, he, rfl, fun _ h => h, fun _ h => h⟩⟩
  · cases hOpt : hookOption st ((target.orElse fun _ => Find.Resolution.fromNothing (toFind p.given st) {}).getD {}) name with
    | none =>
      simp only [hOpt, Pure.pure, Except.pure, Except.ok.injEq] at ran
      subst ran
      exact ⟨wf, rfl, fun e he => ⟨e, he, rfl, fun _ h => h, fun _ h => h⟩⟩
    | some pair =>
      obtain ⟨owner, entry⟩ := pair
      simp only [hOpt] at ran
      let tracked := trackHook p q owner name
      have hTrack : StructSame q tracked := trackHook_structSame p q owner name
      have hWfT : tracked.WellFormedWith pending surplus := wf.of_structSame hTrack
      let hookCur := validCurrent (toFind p.given st) ((target.orElse fun _ => Find.Resolution.fromNothing (toFind p.given st) {}).getD {})
      let hookCtx : Context :=
        { current := hookCur
          savedTarget := if p.literalCaller then saveContextTarget st hookCur else none
          noHooks := true
          formats := hookFormats name prep.command
          commandLine := (contextAt q prep.parent.context).commandLine }
      obtain ⟨hWfC, hHasC, hQEqC, hCfgC⟩ := freshContext_wf hWfT hookCtx
      let ctx := (freshContext tracked hookCtx).2
      let parseCtx := { p.parseContext st { client := client, current := (target.orElse fun _ => Find.Resolution.fromNothing (toFind p.given st) {}).getD {} }
          ((target.orElse fun _ => Find.Resolution.fromNothing (toFind p.given st) {}).getD {}) with
        flags := { oneGroup := true, noAlias := true, parseOnly := true } }
      have foldStep : ∀ (vals : List (Options.Key × Options.Scalar)) (d : QueueData) (tail : Nat) (res : QueueData × Nat),
          d.WellFormedWith pending surplus → (get d.contexts ctx).isSome = true →
          vals.foldlM (fun (q, tail) pair => do
            let (.index index, .command text) := pair | return ← Except.error (bytes "invalid hook option value")
            if let some cmds := p.hookCommands st owner name index text then
              return insertAfter q tail client ctx (commandBodies cmds)
            let (q, result, _) := parseInto p parseCtx q false text
            match result with
            | .error _ => Except.error (bytes "stored hook command list unavailable")
            | .ok cmds => Except.ok (insertAfter q tail client ctx (commandBodies cmds))) (d, tail) = .ok res →
          res.1.WellFormedWith pending surplus ∧ res.1.cfgFinished = d.cfgFinished ∧
          (∀ entry ∈ d.queues, ∃ entry' ∈ res.1.queues,
            entry'.1 = entry.1 ∧ (∀ x ∈ entry.2, x ∈ entry'.2) ∧
            (∀ x, entry.2.head? = some x → entry'.2.head? = some x)) := by
        intro vals
        induction vals with
        | nil =>
          intro d tail res dwf _ hFold
          simp only [List.foldlM_nil, Pure.pure, Except.pure, Except.ok.injEq] at hFold
          subst hFold
          exact ⟨dwf, rfl, fun e he => ⟨e, he, rfl, fun _ h => h, fun _ h => h⟩⟩
        | cons v vs ih =>
          intro d tail res dwf hCtxD hFold
          simp only [List.foldlM_cons, Bind.bind, Except.bind] at hFold
          cases v with
          | mk k sc =>
            cases k with
            | text _ => simp at hFold
            | index index =>
              cases sc with
              | command text =>
                dsimp only at hFold
                cases hPre : p.hookCommands st owner name index text with
                | some cmds =>
                  simp only [hPre, Pure.pure, Except.pure] at hFold
                  obtain ⟨hWfI, hCfgI, _, hEntI, _⟩ := insertAfter_wf dwf tail client ctx (commandBodies cmds)
                    (commandBodies_ctxValid d ctx cmds hCtxD) (commandBodies_noSource cmds)
                  have hCtxI : (get (insertAfter d tail client ctx (commandBodies cmds)).1.contexts ctx).isSome = true := by
                    unfold insertAfter
                    cases d.queues.find? _ <;> exact hCtxD
                  obtain ⟨hWfR, hCfgR, hEntR⟩ := ih _ _ res hWfI hCtxI hFold
                  refine ⟨hWfR, hCfgR.trans hCfgI, fun e he => ?_⟩
                  obtain ⟨e1, he1, hk1, hSub1, hHd1⟩ := hEntI e he
                  obtain ⟨e2, he2, hk2, hSub2, hHd2⟩ := hEntR e1 he1
                  exact ⟨e2, he2, hk2.trans hk1, fun x hx => hSub2 x (hSub1 x hx), fun x hx => hHd2 x (hHd1 x hx)⟩
                | none =>
                  simp only [hPre] at hFold
                  have hPS := parseInto_structSame p parseCtx d false text
                  cases hPR : (parseInto p parseCtx d false text).2.1 with
                  | error _ => simp [hPR] at hFold
                  | ok cmds =>
                    simp only [hPR] at hFold
                    have hWfP := dwf.of_structSame hPS
                    have hCtxP : (get (parseInto p parseCtx d false text).1.contexts ctx).isSome = true :=
                      hPS.contexts.symm ▸ hCtxD
                    obtain ⟨hWfI, hCfgI, _, hEntI, _⟩ := insertAfter_wf hWfP tail client ctx (commandBodies cmds)
                      (commandBodies_ctxValid _ ctx cmds hCtxP) (commandBodies_noSource cmds)
                    have hCtxI : (get (insertAfter (parseInto p parseCtx d false text).1 tail client ctx (commandBodies cmds)).1.contexts ctx).isSome = true := by
                      unfold insertAfter
                      cases (parseInto p parseCtx d false text).1.queues.find? _ <;> exact hCtxP
                    obtain ⟨hWfR, hCfgR, hEntR⟩ := ih _ _ res hWfI hCtxI hFold
                    refine ⟨hWfR, hCfgR.trans (hCfgI.trans hPS.cfgFinished), fun e he => ?_⟩
                    obtain ⟨e1, he1, hk1, hSub1, hHd1⟩ := hEntI e (hPS.queues.symm ▸ he)
                    obtain ⟨e2, he2, hk2, hSub2, hHd2⟩ := hEntR e1 he1
                    exact ⟨e2, he2, hk2.trans hk1, fun x hx => hSub2 x (hSub1 x hx), fun x hx => hHd2 x (hHd1 x hx)⟩
              | _ => simp at hFold
      let keyFn := fun (pair : Options.Key × Options.Scalar) => match pair.1 with | .index n => n | .text _ => 0
      let values := (Options.options_array_items entry).mergeSort (fun a b => keyFn a ≤ keyFn b)
      let bodyFn : QueueData × Nat → Options.Key × Options.Scalar → Except Bytes (QueueData × Nat) :=
        fun (q, tail) pair => do
          let (.index index, .command text) := pair | return ← Except.error (bytes "invalid hook option value")
          if let some cmds := p.hookCommands st owner name index text then
            return insertAfter q tail client ctx (commandBodies cmds)
          let (q, result, _) := parseInto p parseCtx q false text
          match result with
          | .error _ => Except.error (bytes "stored hook command list unavailable")
          | .ok cmds => Except.ok (insertAfter q tail client ctx (commandBodies cmds))
      have ran' : (do
          let (q, _) ← values.foldlM bodyFn ((freshContext tracked hookCtx).1, prep.parent.id)
          return q) = .ok out := ran
      cases hF : values.foldlM bodyFn ((freshContext tracked hookCtx).1, prep.parent.id) with
      | error e =>
        rw [hF] at ran'
        simp [Bind.bind, Except.bind] at ran'
      | ok res =>
        rw [hF] at ran'
        simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, Except.ok.injEq] at ran'
        rw [← ran']
        obtain ⟨hWfR, hCfgR, hEntR⟩ := foldStep values _ prep.parent.id res hWfC hHasC hF
        refine ⟨hWfR, hCfgR.trans (hCfgC.trans hTrack.cfgFinished), ?_⟩
        intro e he
        exact hEntR e (hQEqC.symm ▸ hTrack.queues.symm ▸ he)

theorem enqueueHook_wf {pending : Option Nat} {q : QueueData} (wf : q.WellFormedWith pending surplus)
    (p : Params) (st : State) (name : Bytes) (target : Find.FindState) (formats : Hooks.Fields)
    (anchor : Option Item) (onlyOwner : Option Options.Node) (expandText : Bool) (out : QueueData)
    (ran : enqueueHook p st q name target formats anchor onlyOwner expandText = .ok out) :
    out.WellFormedWith pending surplus ∧ out.cfgFinished = q.cfgFinished ∧
    (∀ entry ∈ q.queues, ∃ entry' ∈ out.queues,
      entry'.1 = entry.1 ∧ (∀ x ∈ entry.2, x ∈ entry'.2) ∧
      (∀ x, entry.2.head? = some x → entry'.2.head? = some x)) := by
  unfold enqueueHook at ran
  dsimp only at ran
  let current := validCurrent (toFind p.given st) (Hooks.recover p.given st target)
  split at ran
  · rename_i owner entry hEntry
    let counted := countHook p q owner name
    have hCount : StructSame q counted := countHook_structSame p q owner name
    have hWfCnt : counted.WellFormedWith pending surplus := wf.of_structSame hCount
    let globalHook := anchor.all (fun item => (contextAt counted item.context).globalHook)
    let commandLine := anchor.any (fun item => (contextAt counted item.context).commandLine)
    let savedTarget := saveContextTarget st current
    obtain ⟨hWfC, hHasC, hQEqC, hCfgC⟩ := freshContext_wf hWfCnt { current, savedTarget, noHooks := true, formats, globalHook, commandLine }
    let ctx := (freshContext counted { current, savedTarget, noHooks := true, formats, globalHook, commandLine }).2
    let client := anchor.bind Item.client
    let inv : Invocation := { client, current }
    let parseCtx := { p.parseContext st inv current with
      flags := if Options.isUser name then { (p.parseContext st inv current).flags with oneGroup := true }
        else { oneGroup := true, noAlias := true, parseOnly := true } }
    let stepBody : QueueData → Option Nat → Nat → Bytes → Except Bytes (QueueData × Option Nat) :=
      fun q tail index text =>
        let (q, result) : QueueData × Except Bytes (List Command) :=
          match if expandText then none else p.hookCommands st owner name index text with
          | some cmds => (q, .ok cmds)
          | none =>
            let (q, result, _) := parseInto p parseCtx q false text
            (q, result)
        match result with
        | .error _ =>
          if Options.isUser name then Except.ok (q, tail)
          else Except.error (bytes "stored hook command list unavailable")
        | .ok cmds =>
          match tail with
          | none => Except.ok (append q none ctx (commandBodies cmds), none)
          | some id =>
            let (q, id) := insertAfter q id client ctx (commandBodies cmds)
            Except.ok (q, some id)
    let stepFn : QueueData × Option Nat → Nat × Bytes → Except Bytes (QueueData × Option Nat) :=
      fun (q, tail) (index, text) => do
        let text ← if expandText then
          match p.expand p.given st q inv current formats text with
          | none => Except.error (bytes "hook monitor command expansion")
          | some expanded => Except.ok expanded
        else Except.ok text
        stepBody q tail index text
    have foldStep : ∀ (vals : List (Nat × Bytes)) (d : QueueData) (tail : Option Nat) (res : QueueData × Option Nat),
        d.WellFormedWith pending surplus → (get d.contexts ctx).isSome = true →
        vals.foldlM stepFn (d, tail) = .ok res →
        res.1.WellFormedWith pending surplus ∧ res.1.cfgFinished = d.cfgFinished ∧
        (∀ entry ∈ d.queues, ∃ entry' ∈ res.1.queues,
          entry'.1 = entry.1 ∧ (∀ x ∈ entry.2, x ∈ entry'.2) ∧
          (∀ x, entry.2.head? = some x → entry'.2.head? = some x)) := by
      intro vals
      induction vals with
      | nil =>
        intro d tail res dwf _ hFold
        simp only [List.foldlM_nil, Pure.pure, Except.pure, Except.ok.injEq] at hFold
        subst hFold
        exact ⟨dwf, rfl, fun e he => ⟨e, he, rfl, fun _ h => h, fun _ h => h⟩⟩
      | cons pair vs ih =>
        intro d tail res dwf hCtxD hFold
        obtain ⟨index, text⟩ := pair
        simp only [List.foldlM_cons, Bind.bind, Except.bind] at hFold
        cases hStep : stepFn (d, tail) (index, text) with
        | error _ => simp [hStep] at hFold
        | ok mid =>
          simp only [hStep] at hFold
          have hExists : ∃ text', stepBody d tail index text' = .ok mid := by
            dsimp only [stepFn] at hStep
            by_cases hE : expandText = true
            · simp only [hE, ↓reduceIte] at hStep
              cases hP : p.expand p.given st d inv current formats text with
              | none => simp [hP, Bind.bind, Except.bind] at hStep
              | some expanded =>
                simp only [hP, Bind.bind, Except.bind] at hStep
                exact ⟨expanded, hStep⟩
            · simp only [hE, Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind] at hStep
              exact ⟨text, hStep⟩
          obtain ⟨text', hBody⟩ := hExists
          dsimp only [stepBody] at hBody
          let parsed : QueueData × Except Bytes (List Command) :=
            match if expandText then none else p.hookCommands st owner name index text' with
            | some cmds => (d, .ok cmds)
            | none =>
              let (q, result, _) := parseInto p parseCtx d false text'
              (q, result)
          have hPS : StructSame d parsed.1 := by
            unfold parsed
            cases (if expandText then none else p.hookCommands st owner name index text') with
            | some _ => exact StructSame.refl d
            | none => exact parseInto_structSame p parseCtx d false text'
          have hWfP := dwf.of_structSame hPS
          have hCtxP : (get parsed.1.contexts ctx).isSome = true := hPS.contexts.symm ▸ hCtxD
          have hBody' : (match parsed.2 with
            | .error _ =>
              if Options.isUser name then Except.ok (parsed.1, tail)
              else Except.error (bytes "stored hook command list unavailable")
            | .ok cmds =>
              match (generalizing := false) tail with
              | none => Except.ok (append parsed.1 none ctx (commandBodies cmds), none)
              | some id =>
                let (q, id) := insertAfter parsed.1 id client ctx (commandBodies cmds)
                Except.ok (q, some id)) = .ok mid := hBody
          cases hRes : parsed.2 with
          | error e =>
            simp only [hRes] at hBody'
            split at hBody'
            · simp only [Except.ok.injEq] at hBody'
              rw [← hBody'] at hFold
              obtain ⟨hWfR, hCfgR, hEntR⟩ := ih parsed.1 tail res hWfP hCtxP hFold
              exact ⟨hWfR, hCfgR.trans hPS.cfgFinished, fun e he => hEntR e (hPS.queues.symm ▸ he)⟩
            · simp at hBody'
          | ok cmds =>
            simp only [hRes] at hBody'
            cases tail with
            | none =>
              simp only [Except.ok.injEq] at hBody'
              rw [← hBody'] at hFold
              obtain ⟨hWfA, hCfgA, _, hEntA⟩ := append_wf hWfP none ctx (commandBodies cmds)
                (commandBodies_ctxValid parsed.1 ctx cmds hCtxP) (commandBodies_noSource cmds)
              have hCtxA : (get (append parsed.1 none ctx (commandBodies cmds)).contexts ctx).isSome = true := hCtxP
              obtain ⟨hWfR, hCfgR, hEntR⟩ := ih _ none res hWfA hCtxA hFold
              refine ⟨hWfR, hCfgR.trans (hCfgA.trans hPS.cfgFinished), fun e he => ?_⟩
              obtain ⟨e1, he1, hk1, hSub1, hHd1⟩ := hEntA e (hPS.queues.symm ▸ he)
              obtain ⟨e2, he2, hk2, hSub2, hHd2⟩ := hEntR e1 he1
              exact ⟨e2, he2, hk2.trans hk1, fun x hx => hSub2 x (hSub1 x hx), fun x hx => hHd2 x (hHd1 x hx)⟩
            | some id =>
              simp only [Except.ok.injEq] at hBody'
              rw [← hBody'] at hFold
              obtain ⟨hWfI, hCfgI, _, hEntI, _⟩ := insertAfter_wf hWfP id client ctx (commandBodies cmds)
                (commandBodies_ctxValid parsed.1 ctx cmds hCtxP) (commandBodies_noSource cmds)
              have hCtxI : (get (insertAfter parsed.1 id client ctx (commandBodies cmds)).1.contexts ctx).isSome = true := by
                unfold insertAfter
                cases parsed.1.queues.find? _ <;> exact hCtxP
              obtain ⟨hWfR, hCfgR, hEntR⟩ := ih _ _ res hWfI hCtxI hFold
              refine ⟨hWfR, hCfgR.trans (hCfgI.trans hPS.cfgFinished), fun e he => ?_⟩
              obtain ⟨e1, he1, hk1, hSub1, hHd1⟩ := hEntI e (hPS.queues.symm ▸ he)
              obtain ⟨e2, he2, hk2, hSub2, hHd2⟩ := hEntR e1 he1
              exact ⟨e2, he2, hk2.trans hk1, fun x hx => hSub2 x (hSub1 x hx), fun x hx => hHd2 x (hHd1 x hx)⟩
    have ran' : (do
        let (q, _) ← (hookEntryValues entry).foldlM stepFn
          ((freshContext counted { current, savedTarget, noHooks := true, formats, globalHook, commandLine }).1, anchor.map Item.id)
        return q) = .ok out := ran
    cases hF : (hookEntryValues entry).foldlM stepFn
        ((freshContext counted { current, savedTarget, noHooks := true, formats, globalHook, commandLine }).1, anchor.map Item.id) with
    | error e =>
      rw [hF] at ran'
      simp [Bind.bind, Except.bind] at ran'
    | ok res =>
      rw [hF] at ran'
      simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, Except.ok.injEq] at ran'
      rw [← ran']
      obtain ⟨hWfR, hCfgR, hEntR⟩ := foldStep _ _ (anchor.map Item.id) res hWfC hHasC hF
      refine ⟨hWfR, hCfgR.trans (hCfgC.trans hCount.cfgFinished), ?_⟩
      intro e he
      exact hEntR e (hQEqC.symm ▸ hCount.queues.symm ▸ he)
  · simp only [Pure.pure, Except.pure, Except.ok.injEq] at ran
    subst ran
    exact ⟨wf, rfl, fun e he => ⟨e, he, rfl, fun _ h => h, fun _ h => h⟩⟩

theorem changePhase_queues_comm (q1 q2 : QueueData) (id : Nat) (ph : Phase)
    (same : q1.queues = q2.queues) :
    (changePhase q1 id ph).queues = (changePhase q2 id ph).queues := by
  simp [changePhase, same]

theorem continueItems_queues_comm (q1 q2 : QueueData) (ids : List Nat)
    (same : q1.queues = q2.queues) :
    (continueItems q1 ids).queues = (continueItems q2 ids).queues := by
  have fold (a b : QueueData) (xs : List Nat) (h : a.queues = b.queues) :
      (xs.foldl (fun acc id => changePhase acc id .continued) a).queues =
      (xs.foldl (fun acc id => changePhase acc id .continued) b).queues := by
    induction xs generalizing a b with
    | nil => exact h
    | cons id rest ih => exact ih _ _ (changePhase_queues_comm a b id .continued h)
  exact fold q1 q2 ids same

theorem continueItems_cons_queues (q : QueueData) (id : Nat) (ids : List Nat) :
    (continueItems (changePhase q id .continued) ids).queues = (continueItems q (id :: ids)).queues :=
  rfl

theorem continueItems_struct_other (q : QueueData) (ids : List Nat) :
    (continueItems q ids).contexts = q.contexts ∧
    (continueItems q ids).channels = q.channels ∧
    (continueItems q ids).jobs = q.jobs ∧
    (continueItems q ids).nextId = q.nextId ∧
    (continueItems q ids).sourceDepth = q.sourceDepth ∧
    (continueItems q ids).eventWaiters = q.eventWaiters ∧
    (continueItems q ids).cfgFinished = q.cfgFinished := by
  have fold (d : QueueData) (xs : List Nat) :
      (xs.foldl (fun acc id => changePhase acc id .continued) d).contexts = d.contexts ∧
      (xs.foldl (fun acc id => changePhase acc id .continued) d).channels = d.channels ∧
      (xs.foldl (fun acc id => changePhase acc id .continued) d).jobs = d.jobs ∧
      (xs.foldl (fun acc id => changePhase acc id .continued) d).nextId = d.nextId ∧
      (xs.foldl (fun acc id => changePhase acc id .continued) d).sourceDepth = d.sourceDepth ∧
      (xs.foldl (fun acc id => changePhase acc id .continued) d).eventWaiters = d.eventWaiters ∧
      (xs.foldl (fun acc id => changePhase acc id .continued) d).cfgFinished = d.cfgFinished := by
    induction xs generalizing d with
    | nil => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    | cons id rest ih => exact ih (changePhase d id .continued)
  exact fold q ids

theorem continueItems_head_preserved (q : QueueData) (ids : List Nat) (entry : Option Nat × List Item)
    (he : entry ∈ q.queues) (x : Item) (hHead : entry.2.head? = some x) (notIn : x.id ∉ ids) :
    ∃ entry' ∈ (continueItems q ids).queues, entry'.1 = entry.1 ∧ entry'.2.head? = some x := by
  have fold (d : QueueData) (xs : List Nat) (e : Option Nat × List Item) (hE : e ∈ d.queues)
      (hH : e.2.head? = some x) (hNot : x.id ∉ xs) :
      ∃ e' ∈ (xs.foldl (fun acc id => changePhase acc id .continued) d).queues,
        e'.1 = e.1 ∧ e'.2.head? = some x := by
    induction xs generalizing d e with
    | nil => exact ⟨e, hE, rfl, hH⟩
    | cons id rest ih =>
      have hNe : x.id ≠ id := fun eq => hNot (eq ▸ List.mem_cons_self ..)
      have hNotR : x.id ∉ rest := fun hm => hNot (List.mem_cons_of_mem _ hm)
      let e1 : Option Nat × List Item :=
        (e.1, e.2.map fun item => if item.id == id then { item with phase := .continued } else item)
      have hE1 : e1 ∈ (changePhase d id .continued).queues := List.mem_map.mpr ⟨e, hE, rfl⟩
      have hH1 : e1.2.head? = some x := by
        cases hL : e.2 with
        | nil => simp [hL] at hH
        | cons hd tl =>
          simp only [hL, List.head?_cons, Option.some.injEq] at hH
          rw [hH] at hL
          simp [e1, hL, hNe]
      exact ih (changePhase d id .continued) e1 hE1 hH1 hNotR
  exact fold q ids entry he hHead notIn

theorem notifyEventWaiters_waits {pending : Option Nat} {q : QueueData} (wf : q.WellFormedWith pending surplus)
    (p : Params) (st : State) (payload : Hooks.Payload) (out : QueueData)
    (ran : notifyEventWaiters p st q payload = .ok out) :
    out.WellFormedWith pending surplus ∧ out.cfgFinished = q.cfgFinished ∧
    (∀ entry ∈ q.queues, ∃ entry' ∈ out.queues, entry'.1 = entry.1 ∧
      entry'.2.map Item.id = entry.2.map Item.id ∧
      entry'.2.map Item.body = entry.2.map Item.body ∧
      (∀ x, entry.2.head? = some x → x.id ∉ q.eventWaiters.map EventWaiter.item → entry'.2.head? = some x)) ∧
    ∃ woken : List Nat, woken.Nodup ∧ out.queues = (continueItems q woken).queues ∧
      (out.eventWaiters.map EventWaiter.item ++ woken).Perm (q.eventWaiters.map EventWaiter.item) ∧
      (∀ w ∈ out.eventWaiters, ignoresWaitEvent st payload w = true ∨ w.filter.isSome = true) ∧
      (∀ w ∈ q.eventWaiters, ignoresWaitEvent st payload w = false → w.filter = none →
        w.item ∈ woken) := by
  let stepFn : QueueData × List EventWaiter → EventWaiter → Except Bytes (QueueData × List EventWaiter) :=
    fun (q, kept) w => do
      if ignoresWaitEvent st payload w then return (q, w :: kept)
      let item := itemAt q w.item
      let client := item.bind Item.client
      let q := if w.verbose then (eventPrintFields payload).foldl (fun (q : QueueData) (kv : Bytes × Bytes) =>
        print st q client (kv.1 ++ [61] ++ kv.2)) q else q
      let accepted ← match w.filter with
        | none => Except.ok true
        | some template =>
          let locals := Hooks.field "command" (bytes "wait-for") ++
            (item.map (fun (it : Item) => (contextAt q it.context).formats)).getD [] ++ eventFields payload
          let expanded := match p.eventFilter with
            | some expand => expand st q client locals template
            | none => p.expand p.given st q {} {} locals template
          match expanded with
          | none => Except.error (bytes "wait-for event filter expansion")
          | some value => Except.ok (!value.isEmpty && value != [48])
      if accepted then return (continueItems q [w.item], kept)
      return (q, w :: kept)
  have foldSpec : ∀ (ws : List EventWaiter) (d : QueueData) (kept : List EventWaiter)
      (res : QueueData × List EventWaiter),
      ws.foldlM stepFn (d, kept) = .ok res →
      ∃ (woken : List Nat) (keptNew : List EventWaiter),
        res.2 = keptNew.reverse ++ kept ∧
        keptNew.Sublist ws ∧
        (keptNew.map EventWaiter.item ++ woken).Perm (ws.map EventWaiter.item) ∧
        res.1.queues = (continueItems d woken).queues ∧
        res.1.contexts = d.contexts ∧ res.1.channels = d.channels ∧ res.1.jobs = d.jobs ∧
        res.1.nextId = d.nextId ∧ res.1.sourceDepth = d.sourceDepth ∧
        res.1.eventWaiters = d.eventWaiters ∧ res.1.cfgFinished = d.cfgFinished ∧
        (∀ w ∈ keptNew, ignoresWaitEvent st payload w = true ∨ w.filter.isSome = true) ∧
        (∀ w ∈ ws, ignoresWaitEvent st payload w = false → w.filter = none →
          w.item ∈ woken) := by
    intro ws
    induction ws with
    | nil =>
      intro d kept res hFold
      simp only [List.foldlM_nil, Pure.pure, Except.pure, Except.ok.injEq] at hFold
      subst hFold
      exact ⟨[], [], rfl, .slnil, .refl _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp, by simp⟩
    | cons w rest ih =>
      intro d kept res hFold
      simp only [List.foldlM_cons, Bind.bind, Except.bind] at hFold
      cases hStep : stepFn (d, kept) w with
      | error e => simp [hStep] at hFold
      | ok mid =>
        simp only [hStep] at hFold
        obtain ⟨woken, keptNew, hKept, hSub, hPerm, hQ, hCtx, hCh, hJ, hNid, hSd, hEv, hCfg, hKeep, hWake⟩ :=
          ih mid.1 mid.2 res hFold
        have hPrintSame (client : Option Nat) : StructSame d (if w.verbose then
            (eventPrintFields payload).foldl (fun (q : QueueData) (kv : Bytes × Bytes) =>
              print st q client (kv.1 ++ [61] ++ kv.2)) d
            else d) := by
          split
          · exact foldl_structSame _ _ d (fun acc kv => print_structSame st acc client (kv.1 ++ [61] ++ kv.2))
          · exact StructSame.refl d
        have hMidCases : (StructSame d mid.1 ∧ mid.2 = w :: kept ∧
            (ignoresWaitEvent st payload w = true ∨ w.filter.isSome = true)) ∨
            (mid.1.queues = (changePhase d w.item .continued).queues ∧
             mid.1.contexts = d.contexts ∧ mid.1.channels = d.channels ∧ mid.1.jobs = d.jobs ∧
             mid.1.nextId = d.nextId ∧ mid.1.sourceDepth = d.sourceDepth ∧
             mid.1.eventWaiters = d.eventWaiters ∧ mid.1.cfgFinished = d.cfgFinished ∧
             mid.2 = kept) := by
          dsimp only [stepFn] at hStep
          split at hStep
          · rename_i ignored
            simp only [Pure.pure, Except.pure, Except.ok.injEq] at hStep
            subst hStep
            exact Or.inl ⟨StructSame.refl d, rfl, Or.inl ignored⟩
          · let d1 := if w.verbose then
              (eventPrintFields payload).foldl (fun (q : QueueData) (kv : Bytes × Bytes) =>
                print st q ((itemAt d w.item).bind Item.client) (kv.1 ++ [61] ++ kv.2)) d
              else d
            have hs1 : StructSame d d1 := hPrintSame _
            cases hFilt : w.filter with
            | none =>
              simp only [hFilt, Bind.bind, Except.bind, ↓reduceIte, Pure.pure, Except.pure, Except.ok.injEq] at hStep
              rw [← hStep]
              exact Or.inr ⟨changePhase_queues_comm d1 d w.item .continued hs1.queues,
                hs1.contexts, hs1.channels, hs1.jobs, hs1.nextId, hs1.depth, hs1.eventWaiters, hs1.cfgFinished, rfl⟩
            | some template =>
              rw [hFilt] at hStep
              dsimp only at hStep
              split at hStep
              · simp [Bind.bind, Except.bind] at hStep
              · rename_i value _
                simp only [Bind.bind, Except.bind] at hStep
                by_cases hVal : (!value.isEmpty && value != [48]) = true
                · simp only [hVal, ↓reduceIte, Pure.pure, Except.pure, Except.ok.injEq] at hStep
                  rw [← hStep]
                  exact Or.inr ⟨changePhase_queues_comm d1 d w.item .continued hs1.queues,
                    hs1.contexts, hs1.channels, hs1.jobs, hs1.nextId, hs1.depth, hs1.eventWaiters, hs1.cfgFinished, rfl⟩
                · simp only [hVal, Bool.false_eq_true, ↓reduceIte, Pure.pure, Except.pure, Except.ok.injEq] at hStep
                  rw [← hStep]
                  exact Or.inl ⟨hs1, rfl, Or.inr (by simp [hFilt])⟩
        rcases hMidCases with ⟨hsMid, hMid2, keepHead⟩ | ⟨hMQ, hMCtx, hMCh, hMJ, hMNid, hMSd, hMEv, hMCfg, hMid2⟩
        · refine ⟨woken, w :: keptNew, ?_, hSub.cons_cons w, ?_, ?_,
            hCtx.trans hsMid.contexts, hCh.trans hsMid.channels, hJ.trans hsMid.jobs,
            hNid.trans hsMid.nextId, hSd.trans hsMid.depth, hEv.trans hsMid.eventWaiters,
            hCfg.trans hsMid.cfgFinished, ?_, ?_⟩
          · rw [hKept, hMid2]; simp [List.append_assoc]
          · simpa using List.Perm.cons w.item hPerm
          · exact hQ.trans (continueItems_queues_comm mid.1 d woken hsMid.queues)
          · intro chosen member
            rcases List.mem_cons.mp member with rfl | rest
            · exact keepHead
            · exact hKeep chosen rest
          · intro chosen member accepts unfiltered
            rcases List.mem_cons.mp member with rfl | rest
            · simp [accepts, unfiltered] at keepHead
            · exact hWake chosen rest accepts unfiltered
        · refine ⟨w.item :: woken, keptNew, hKept.trans (by rw [hMid2]), hSub.cons w, ?_, ?_,
            hCtx.trans hMCtx, hCh.trans hMCh, hJ.trans hMJ, hNid.trans hMNid, hSd.trans hMSd,
            hEv.trans hMEv, hCfg.trans hMCfg, hKeep, ?_⟩
          · have p1 : (keptNew.map EventWaiter.item ++ w.item :: woken).Perm
                (w.item :: (keptNew.map EventWaiter.item ++ woken)) := List.perm_middle
            exact p1.trans (List.Perm.cons w.item hPerm)
          · exact hQ.trans ((continueItems_queues_comm mid.1 (changePhase d w.item .continued) woken hMQ).trans
              (continueItems_cons_queues d w.item woken))
          · intro chosen member accepts unfiltered
            rcases List.mem_cons.mp member with rfl | rest
            · exact List.mem_cons_self ..
            · exact List.mem_cons_of_mem _ (hWake chosen rest accepts unfiltered)
  have ran' : (do
      let (q, kept) ← q.eventWaiters.foldlM stepFn (q, [])
      return { q with eventWaiters := kept.reverse }) = .ok out := ran
  cases hF : q.eventWaiters.foldlM stepFn (q, []) with
  | error e => simp [hF, Bind.bind, Except.bind] at ran'
  | ok res =>
    simp only [hF, Bind.bind, Except.bind, Pure.pure, Except.pure, Except.ok.injEq] at ran'
    obtain ⟨woken, keptNew, hKept, hSub, hPerm, hQ, hCtx, hCh, hJ, hNid, hSd, _, hCfg, hKeep, hWake⟩ :=
      foldSpec q.eventWaiters q [] res hF
    have hRev : res.2.reverse = keptNew := by rw [hKept]; simp
    let qMid : QueueData := { q with eventWaiters := keptNew }
    have hSubWaitRefs : qMid.waitRefs.Sublist q.waitRefs := by
      unfold QueueData.waitRefs
      exact (List.Sublist.refl _).append (hSub.map EventWaiter.item)
    have hWfMid : qMid.WellFormedWith pending surplus :=
      { wf with
        events := fun w hw => wf.events w (hSub.subset hw)
        uniqueWaits := hSubWaitRefs.nodup wf.uniqueWaits }
    have hWokenDisj : ∀ id ∈ woken, id ∉ qMid.waitRefs := by
      intro id hid hIn
      have hPermFull : (q.channels.flatMap (fun (_, ch) => ch.waiters ++ ch.lockers) ++
          (q.jobs.filter (!·.background)).map (fun j => j.prepared.parent.id) ++
          (keptNew.map EventWaiter.item ++ woken)).Perm q.waitRefs := by
        unfold QueueData.waitRefs
        exact List.Perm.append_left _ hPerm
      have hNdFull := hPermFull.nodup_iff.mpr wf.uniqueWaits
      rw [← List.append_assoc] at hNdFull
      have hDisj := (List.nodup_append.mp hNdFull).2.2
      exact hDisj id hIn id hid rfl
    have hWokenHeads : ∀ id ∈ woken, ∀ x, itemAt qMid id = some x →
        ∃ entry ∈ qMid.queues, entry.2.head? = some x ∧ (∃ cmd, x.body = .command cmd) := by
      intro id hid x hat
      have hInOld : id ∈ q.waitRefs := by
        unfold QueueData.waitRefs
        exact List.mem_append_right _ (hPerm.mem_iff.mp (List.mem_append_right _ hid))
      obtain ⟨entry, he, y, hHead, hyid, hCmd⟩ := wf.waitRef_head hInOld
      have hxEq : x = y := by
        have hyMem : y ∈ q.allItems := by
          cases hL : entry.2 with
          | nil => simp [hL] at hHead
          | cons hd tl =>
            simp only [hL, List.head?_cons, Option.some.injEq] at hHead
            exact (mem_allItems_iff q y).mpr ⟨entry, he, by simp [hL, hHead]⟩
        have hAtY : itemAt q id = some y := (itemAt_eq_some_iff q wf.distinct id y).mpr ⟨hyMem, hyid⟩
        exact Option.some.inj (hat.symm.trans hAtY)
      subst hxEq
      exact ⟨entry, he, hHead, hCmd⟩
    obtain ⟨hWfCont, hCfgCont⟩ := continueItems_wf hWfMid woken hWokenDisj hWokenHeads
    obtain ⟨cCtx, cCh, cJ, cNid, cSd, cEv, cCfg⟩ := continueItems_struct_other qMid woken
    have hSameOut : StructSame (continueItems qMid woken) out := by
      rw [← ran']
      refine ⟨⟨?_, hJ.trans cJ.symm, hCh.trans cCh.symm, hSd.trans cSd.symm, hRev.trans cEv.symm⟩,
        hCtx.trans cCtx.symm, hNid.trans cNid.symm, hCfg.trans cCfg.symm⟩
      exact hQ.trans (continueItems_queues_comm q qMid woken rfl)
    have keptOut : out.eventWaiters = keptNew := by rw [← ran']; exact hRev
    have noDuplicates : (q.eventWaiters.map EventWaiter.item).Nodup :=
      (List.nodup_append.mp wf.uniqueWaits).2.1
    have effect : ∃ woken : List Nat, woken.Nodup ∧ out.queues = (continueItems q woken).queues ∧
        (out.eventWaiters.map EventWaiter.item ++ woken).Perm (q.eventWaiters.map EventWaiter.item) ∧
        (∀ w ∈ out.eventWaiters, ignoresWaitEvent st payload w = true ∨ w.filter.isSome = true) ∧
      (∀ w ∈ q.eventWaiters, ignoresWaitEvent st payload w = false → w.filter = none →
        w.item ∈ woken) := by
      rw [keptOut]
      exact ⟨woken, (List.nodup_append.mp (hPerm.nodup_iff.mpr noDuplicates)).2.1,
        by rw [← ran']; exact hQ, hPerm, hKeep, hWake⟩
    refine ⟨hWfCont.of_structSame hSameOut, hSameOut.cfgFinished.trans hCfgCont, ?_, effect⟩
    intro entry he
    have hFoldIds : ∀ (d : QueueData) (xs : List Nat) (e : Option Nat × List Item),
        e ∈ d.queues → ∃ e' ∈ (xs.foldl (fun acc id => changePhase acc id .continued) d).queues,
          e'.1 = e.1 ∧ e'.2.map Item.id = e.2.map Item.id ∧
          e'.2.map Item.body = e.2.map Item.body := by
      intro d xs
      induction xs generalizing d with
      | nil => intro e hE; exact ⟨e, hE, rfl, rfl, rfl⟩
      | cons id rest ih =>
        intro e hE
        let e1 : Option Nat × List Item :=
          (e.1, e.2.map fun item => if item.id == id then { item with phase := .continued } else item)
        have hIds1 : e1.2.map Item.id = e.2.map Item.id := by
          simp only [e1, List.map_map]
          apply List.map_congr_left
          intro y _
          simp only [Function.comp_apply]
          split <;> rfl
        have hBod1 : e1.2.map Item.body = e.2.map Item.body := by
          simp only [e1, List.map_map]
          apply List.map_congr_left
          intro y _
          simp only [Function.comp_apply]
          split <;> rfl
        obtain ⟨e2, he2, hk2, hIds2, hBod2⟩ := ih (changePhase d id .continued) e1 (List.mem_map.mpr ⟨e, hE, rfl⟩)
        exact ⟨e2, he2, hk2, hIds2.trans hIds1, hBod2.trans hBod1⟩
    obtain ⟨e', he', hk', hIds', hBod'⟩ := hFoldIds qMid woken entry he
    refine ⟨e', hSameOut.queues.symm ▸ he', hk', hIds', hBod', ?_⟩
    intro x hHead hNotEv
    have hNotW : x.id ∉ woken := fun hw => hNotEv (hPerm.mem_iff.mp (List.mem_append_right _ hw))
    obtain ⟨e2, he2, hk2, hHead2⟩ := continueItems_head_preserved qMid woken entry he x hHead hNotW
    have hSameE : e' = e2 := by
      have h1 := get_of_mem_fst hWfCont.queueKeys he' hk'
      have h2 := get_of_mem_fst hWfCont.queueKeys he2 hk2
      have hEqL : e'.2 = e2.2 := Option.some.inj (h1.symm.trans h2)
      cases e'; cases e2; simp_all
    rwa [hSameE]

theorem notifyEventWaiters_wf {pending : Option Nat} {q : QueueData} (wf : q.WellFormedWith pending surplus)
    (p : Params) (st : State) (payload : Hooks.Payload) (out : QueueData)
    (ran : notifyEventWaiters p st q payload = .ok out) :
    out.WellFormedWith pending surplus ∧ out.cfgFinished = q.cfgFinished ∧
    (∀ entry ∈ q.queues, ∃ entry' ∈ out.queues, entry'.1 = entry.1 ∧
      entry'.2.map Item.id = entry.2.map Item.id ∧
      entry'.2.map Item.body = entry.2.map Item.body ∧
      (∀ x, entry.2.head? = some x → x.id ∉ q.eventWaiters.map EventWaiter.item → entry'.2.head? = some x)) := by
  obtain ⟨wellFormed, cfg, heads, _⟩ := notifyEventWaiters_waits wf p st payload out ran
  exact ⟨wellFormed, cfg, heads⟩

theorem notifyEventWaiters_removedPane {q out : QueueData} (wf : q.WellFormed surplus)
    (p : Params) (st : State) (pane id : Nat)
    (registered : splitPaneWaiter pane id ∈ q.eventWaiters)
    (removed : paneById st pane = none)
    (ran : notifyEventWaiters p st q { name := paneWaitName pane } = .ok out) :
    splitPaneWaiter pane id ∉ out.eventWaiters ∧
    ∃ resumed : List Nat, resumed.Nodup ∧ id ∈ resumed ∧ out.queues = (continueItems q resumed).queues := by
  obtain ⟨_, _, _, resumed, unique, queues, _, kept, woken⟩ :=
    notifyEventWaiters_waits ((wellFormedWith_none_iff q).mpr wf) p st _ out ran
  have accepts : ignoresWaitEvent st { name := paneWaitName pane } (splitPaneWaiter pane id) = false := by
    simp [ignoresWaitEvent, splitPaneWaiter, removed]
  refine ⟨?_, resumed, unique, woken _ registered accepts rfl, queues⟩
  intro retained
  rcases kept _ retained with skipped | filtered
  · rw [accepts] at skipped
    cases skipped
  · cases filtered

theorem splitPaneWaiter_ignores_live {st : State} {pane : Nat}
    (live : (paneById st pane).isSome = true) (payload : Hooks.Payload) (id : Nat) :
    ignoresWaitEvent st payload (splitPaneWaiter pane id) = true := by
  simp [ignoresWaitEvent, splitPaneWaiter, live]

theorem fireCommandHook_wf_head {pending : Option Nat} {q : QueueData} (wf : q.WellFormedWith pending surplus)
    (p : Params) (st : State) (prep : Prepared) (name : Bytes) (target : Option Find.FindState)
    (client : Option Nat) (out : QueueData)
    (ran : fireCommandHook p st q prep name target client = .ok out) :
    out.WellFormedWith pending surplus ∧ out.cfgFinished = q.cfgFinished ∧
    (∀ entry ∈ q.queues, ∃ entry' ∈ out.queues, entry'.1 = entry.1 ∧
      (∀ x, entry.2.head? = some x → ∃ y, entry'.2.head? = some y ∧ y.id = x.id ∧ y.body = x.body) ∧
      (∀ x, entry.2.head? = some x → x.phase = .fresh → pending ≠ some x.id → entry'.2.head? = some x)) := by
  unfold fireCommandHook at ran
  cases hIns : insertHook p st q prep name target client with
  | error e => simp [hIns, Bind.bind, Except.bind] at ran
  | ok data =>
    simp only [hIns, Bind.bind, Except.bind] at ran
    obtain ⟨hWf1, hCfg1, hEnt1⟩ := insertHook_wf wf p st prep name target client data hIns
    split at ran
    · simp only [Pure.pure, Except.pure, Except.ok.injEq] at ran
      subst ran
      refine ⟨hWf1, hCfg1, fun e he => ?_⟩
      obtain ⟨e1, he1, hk1, _, hHd1⟩ := hEnt1 e he
      exact ⟨e1, he1, hk1, fun x hx => ⟨x, hHd1 x hx, rfl, rfl⟩, fun x hx _ _ => hHd1 x hx⟩
    · obtain ⟨hWf2, hCfg2, hEnt2⟩ := notifyEventWaiters_wf hWf1 p st (commandEvent name prep.command) out ran
      refine ⟨hWf2, hCfg2.trans hCfg1, fun e he => ?_⟩
      obtain ⟨e1, he1, hk1, _, hHd1⟩ := hEnt1 e he
      obtain ⟨e2, he2, hk2, hIds2, hBod2, hHd2⟩ := hEnt2 e1 he1
      refine ⟨e2, he2, hk2.trans hk1, ?_, ?_⟩
      · intro x hx
        have h1 := hHd1 x hx
        cases hL1 : e1.2 with
        | nil => simp [hL1] at h1
        | cons hd1 tl1 =>
          simp only [hL1, List.head?_cons, Option.some.injEq] at h1
          cases hL2 : e2.2 with
          | nil => simp [hL1, hL2] at hIds2
          | cons hd2 tl2 =>
            simp only [hL1, hL2, List.map_cons, List.cons.injEq] at hIds2 hBod2
            exact ⟨hd2, by simp, hIds2.1.trans (congrArg Item.id h1), hBod2.1.trans (congrArg Item.body h1)⟩
      · intro x hx hFresh hNotP
        have h1 := hHd1 x hx
        have hNotEv : x.id ∉ data.eventWaiters.map EventWaiter.item := by
          intro hIn
          obtain ⟨w, hw, hEq⟩ := List.mem_map.mp hIn
          obtain ⟨y, hat, hp⟩ := hWf1.events w hw
          have hxMem : x ∈ data.allItems := by
            cases hL1 : e1.2 with
            | nil => simp [hL1] at h1
            | cons hd tl =>
              simp only [hL1, List.head?_cons, Option.some.injEq] at h1
              exact (mem_allItems_iff data x).mpr ⟨e1, he1, by simp [hL1, h1]⟩
          have hAtX := itemAt_eq_some_of_mem data hWf1.distinct hxMem
          rw [hEq] at hat
          have hEqY : y = x := Option.some.inj (hat.symm.trans hAtX)
          subst hEqY
          rcases hp with hW | hP
          · simp [hFresh] at hW
          · exact hNotP hP
        exact hHd2 x h1 hNotEv

theorem enqueueEvent_wf {pending : Option Nat} {q : QueueData} (wf : q.WellFormedWith pending surplus)
    (p : Params) (st : State) (payload : Hooks.Payload) (hooks : Bool) (out : QueueData)
    (ran : enqueueEvent p st q payload hooks = .ok out) :
    out.WellFormedWith pending surplus ∧ out.cfgFinished = q.cfgFinished ∧
    (∀ entry ∈ q.queues, ∃ entry' ∈ out.queues, entry'.1 = entry.1 ∧
      (∀ x, entry.2.head? = some x → x.phase = .fresh → pending ≠ some x.id → entry'.2.head? = some x)) := by
  unfold enqueueEvent at ran
  dsimp only at ran
  have finishEv : ∀ (mid : QueueData),
      mid.WellFormedWith pending surplus → mid.cfgFinished = q.cfgFinished →
      (∀ entry ∈ q.queues, ∃ entry' ∈ mid.queues,
        entry'.1 = entry.1 ∧ (∀ x ∈ entry.2, x ∈ entry'.2) ∧
        (∀ x, entry.2.head? = some x → entry'.2.head? = some x)) →
      notifyEventWaiters p st mid payload = .ok out →
      out.WellFormedWith pending surplus ∧ out.cfgFinished = q.cfgFinished ∧
      (∀ entry ∈ q.queues, ∃ entry' ∈ out.queues, entry'.1 = entry.1 ∧
        (∀ x, entry.2.head? = some x → x.phase = .fresh → pending ≠ some x.id → entry'.2.head? = some x)) := by
    intro mid hWf1 hCfg1 hEnt1 hNot
    obtain ⟨hWf2, hCfg2, hEnt2⟩ := notifyEventWaiters_wf hWf1 p st payload out hNot
    refine ⟨hWf2, hCfg2.trans hCfg1, fun e he => ?_⟩
    obtain ⟨e1, he1, hk1, _, hHd1⟩ := hEnt1 e he
    obtain ⟨e2, he2, hk2, _, _, hHd2⟩ := hEnt2 e1 he1
    refine ⟨e2, he2, hk2.trans hk1, fun x hx hFresh hNotP => ?_⟩
    have h1 := hHd1 x hx
    have hNotEv : x.id ∉ mid.eventWaiters.map EventWaiter.item := by
      intro hIn
      obtain ⟨w, hw, hEq⟩ := List.mem_map.mp hIn
      obtain ⟨y, hat, hp⟩ := hWf1.events w hw
      have hxMem : x ∈ mid.allItems := by
        cases hL1 : e1.2 with
        | nil => simp [hL1] at h1
        | cons hd tl =>
          simp only [hL1, List.head?_cons, Option.some.injEq] at h1
          exact (mem_allItems_iff mid x).mpr ⟨e1, he1, by simp [hL1, h1]⟩
      have hAtX := itemAt_eq_some_of_mem mid hWf1.distinct hxMem
      rw [hEq] at hat
      have hEqY : y = x := Option.some.inj (hat.symm.trans hAtX)
      subst hEqY
      rcases hp with hW | hP
      · simp [hFresh] at hW
      · exact hNotP hP
    exact hHd2 x h1 hNotEv
  split at ran
  · cases hEnq : enqueueHook p (payload.snapshot.getD st) q payload.name payload.target (Hooks.formats payload) with
    | error _ => simp [hEnq, Bind.bind, Except.bind] at ran
    | ok mid =>
      simp only [hEnq, Bind.bind, Except.bind] at ran
      obtain ⟨hWf1, hCfg1, hEnt1⟩ := enqueueHook_wf wf p _ payload.name payload.target (Hooks.formats payload) none none false mid hEnq
      exact finishEv mid hWf1 hCfg1 hEnt1 ran
  · simp only [Bind.bind, Except.bind] at ran
    exact finishEv q wf rfl (fun e he => ⟨e, he, rfl, fun _ h => h, fun _ h => h⟩) ran

theorem applyHooks_wf {pending : Option Nat} {q : QueueData} (wf : q.WellFormedWith pending surplus)
    (p : Params) (st : State) (prep : Prepared) (md : Metadata) (result : Disposition)
    (out : QueueData) (ran : applyHooks p st q prep md result = .ok out) :
    out.WellFormedWith pending surplus ∧ out.cfgFinished = q.cfgFinished ∧
    (∀ entry ∈ q.queues, ∃ entry' ∈ out.queues, entry'.1 = entry.1 ∧
      (∀ x, entry.2.head? = some x → x.phase = .fresh → pending ≠ some x.id → entry'.2.head? = some x)) := by
  unfold applyHooks at ran
  dsimp only at ran
  split at ran
  · obtain ⟨hWf, hCfg, hEnt⟩ := fireCommandHook_wf_head wf p st prep (bytes "command-error") _ _ out ran
    exact ⟨hWf, hCfg, fun e he => let ⟨e', he', hk, _, hFr⟩ := hEnt e he; ⟨e', he', hk, hFr⟩⟩
  · split at ran
    · obtain ⟨hWf, hCfg, hEnt⟩ := fireCommandHook_wf_head wf p st prep (bytes "after-" ++ prep.command.name) _ _ out ran
      exact ⟨hWf, hCfg, fun e he => let ⟨e', he', hk, _, hFr⟩ := hEnt e he; ⟨e', he', hk, hFr⟩⟩
    · simp only [Except.ok.injEq] at ran
      subst ran
      exact ⟨wf, rfl, fun e he => ⟨e, he, rfl, fun _ h _ _ => h⟩⟩

theorem finish_wf {q : QueueData} (p : Params) (st : State) (key : Option Nat)
    (prep : Prepared) (md : Metadata) (result : Disposition) (item : Item) (cmd : Command)
    (wf : q.WellFormedWith (if result == .wait then some prep.parent.id else none) surplus)
    (_hParent : prep.parent = item) (hBody : item.body = .command cmd)
    (hHead : (items q key).head? = some item)
    (hFresh : result ≠ .wait → item.phase = .fresh)
    (out : QueueData) (ran : finish p st q key prep md result = .ok out) :
    out.WellFormed surplus ∧ out.cfgFinished = q.cfgFinished := by
  unfold finish at ran
  cases hApp : applyHooks p st q prep md result with
  | error e => simp [hApp, Bind.bind, Except.bind] at ran
  | ok data =>
    simp only [hApp, Bind.bind, Except.bind, Pure.pure, Except.pure, Except.ok.injEq] at ran
    obtain ⟨hWfA, hCfgA, hEntA⟩ := applyHooks_wf wf p st prep md result data hApp
    let guarded := guard p st data prep.parent.client (if result == .error then "error" else "end")
      (contextAt q prep.parent.context).control
    have hG : StructSame data guarded := guard_structSame p st data _ _ _
    have hWfG := hWfA.of_structSame hG
    have hCfgG : guarded.cfgFinished = q.cfgFinished := hG.cfgFinished.trans hCfgA
    subst ran
    cases result with
    | wait =>
      have hWfW : guarded.WellFormedWith (some prep.parent.id) surplus := by simpa using hWfG
      obtain ⟨hDone, hCfgD⟩ := changePhase_waiting_wf hWfW
      exact ⟨hDone, hCfgD.trans hCfgG⟩
    | normal =>
      have hWfN : guarded.WellFormed surplus := (wellFormedWith_none_iff guarded).mp (by simpa using hWfG)
      have hItemFresh : item.phase = .fresh := hFresh (by simp)
      have hHdG : (items guarded key).head? = some item := by
        cases hGq : get q.queues key with
        | none => simp [items, hGq] at hHead
        | some list =>
          have hMem := (get_eq_some_iff_mem q.queues wf.queueKeys key list).mp hGq
          obtain ⟨e', he', hk, hFr⟩ := hEntA (key, list) hMem
          have hGe' := get_of_mem_fst hWfA.queueKeys he' hk
          have hGd : (items data key).head? = some item := by
            simp only [items, hGq, Option.getD_some] at hHead
            simp only [items, hGe', Option.getD_some]
            exact hFr item hHead hItemFresh (by simp)
          simpa [items, hG.queues] using hGd
      cases hList : items guarded key with
      | nil => simp [hList] at hHdG
      | cons hd tl =>
        simp only [hList, List.head?_cons, Option.some.injEq] at hHdG
        rw [hHdG] at hList
        refine ⟨dropHead_nonSource_wf hWfN key item tl tl hList (by simp [hItemFresh])
          (fun owner eq => by rw [hBody] at eq; cases eq) (List.Sublist.refl _) (fun _ => rfl), hCfgG⟩
    | error =>
      have hWfE : guarded.WellFormed surplus := (wellFormedWith_none_iff guarded).mp (by simpa using hWfG)
      have hItemFresh : item.phase = .fresh := hFresh (by simp)
      have hHdG : (items guarded key).head? = some item := by
        cases hGq : get q.queues key with
        | none => simp [items, hGq] at hHead
        | some list =>
          have hMem := (get_eq_some_iff_mem q.queues wf.queueKeys key list).mp hGq
          obtain ⟨e', he', hk, hFr⟩ := hEntA (key, list) hMem
          have hGe' := get_of_mem_fst hWfA.queueKeys he' hk
          have hGd : (items data key).head? = some item := by
            simp only [items, hGq, Option.getD_some] at hHead
            simp only [items, hGe', Option.getD_some]
            exact hFr item hHead hItemFresh (by simp)
          simpa [items, hG.queues] using hGd
      cases hList : items guarded key with
      | nil => simp [hList] at hHdG
      | cons hd tl =>
        simp only [hList, List.head?_cons, Option.some.injEq] at hHdG
        rw [hHdG] at hList
        refine ⟨dropHead_nonSource_wf hWfE key item tl (prune prep.command.group tl) hList
          (by simp [hItemFresh]) (fun owner eq => by rw [hBody] at eq; cases eq)
          (prune_sublist _ _) (prune_countsSource _ _), hCfgG⟩

theorem fresh_not_waitRef {q : QueueData} (wf : q.WellFormed surplus) {item : Item}
    (hMem : item ∈ q.allItems) (hFresh : item.phase = .fresh) :
    item.id ∉ q.waitRefs := by
  intro hIn
  obtain ⟨y, hat, hp⟩ := ((wellFormedWith_none_iff q).mpr wf).waitRef_spec hIn
  have hAtX := itemAt_eq_some_of_mem q wf.distinct hMem
  have hEq : y = item := Option.some.inj (hat.symm.trans hAtX)
  subst hEq
  rcases hp with hW | hP
  · simp [hFresh] at hW
  · simp at hP

theorem head_pending_mem {q : QueueData} (wf : q.WellFormed surplus) {key : Option Nat} {item : Item}
    (hHead : (items q key).head? = some item) :
    ∃ entry ∈ q.queues, entry.1 = key ∧ entry.2.head? = some item ∧ item ∈ entry.2 ∧ item ∈ q.allItems := by
  cases hG : get q.queues key with
  | none => simp [items, hG] at hHead
  | some list =>
    have hMemQ := (get_eq_some_iff_mem q.queues wf.queueKeys key list).mp hG
    cases hL : list with
    | nil => simp [items, hG, hL] at hHead
    | cons hd tl =>
      simp only [items, hG, Option.getD_some, hL, List.head?_cons, Option.some.injEq] at hHead
      rw [hHead] at hL
      exact ⟨(key, item :: tl), hL ▸ hMemQ, rfl, rfl, List.mem_cons_self ..,
        (mem_allItems_iff q item).mpr ⟨(key, item :: tl), hL ▸ hMemQ, List.mem_cons_self ..⟩⟩

theorem splitWaitPane_live {st : State} {prep : Prepared} {step : Step} {pane : Nat}
    (registered : splitWaitPane st prep step = some pane) :
    (paneById step.state pane).isSome = true := by
  unfold splitWaitPane at registered
  split at registered
  · rename_i admitted
    have same : st.nextPane = pane := Option.some.inj registered
    rw [← same]
    simp only [Bool.and_eq_true] at admitted
    grind
  · cases registered

theorem registerPaneWait_wf {q : QueueData} (wf : q.WellFormed surplus)
    {key : Option Nat} {item : Item} {cmd : Command} (pane : Option Nat)
    (head : (items q key).head? = some item) (fresh : item.phase = .fresh)
    (body : item.body = .command cmd) :
    (registerPaneWait q item.id pane).WellFormedWith (pane.map fun _ => item.id) surplus := by
  cases pane with
  | none => exact (wellFormedWith_none_iff q).mpr wf
  | some pane =>
    obtain ⟨entry, he, _, hh, _, hm⟩ := head_pending_mem wf head
    let next := registerPaneWait q item.id (some pane)
    change next.WellFormedWith (some item.id) surplus
    refine ⟨wf.distinct, wf.contexts,
      fun n c hg id hid => let ⟨x, ha, hw⟩ := wf.waiters n c hg id hid; ⟨x, ha, Or.inl hw⟩,
      fun j hj hb => let ⟨x, ha, hw⟩ := wf.foreground j hj hb; ⟨x, ha, Or.inl hw⟩,
      wf.sourceDepth, ?_, wf.queueKeys, wf.channelKeys, wf.idBound, wf.jobIds, wf.jobBound,
      wf.jobContexts, wf.tailFresh, wf.nonFreshCommand, ?_, wf.sourceJobs, ?_⟩
    · intro waiter h
      rcases List.mem_append.mp h with old | new
      · obtain ⟨x, atItem, waiting⟩ := wf.events waiter old
        exact ⟨x, atItem, Or.inl waiting⟩
      · have eq := List.mem_singleton.mp new
        subst waiter
        exact ⟨item, itemAt_eq_some_of_mem q wf.distinct hm, Or.inr rfl⟩
    · have refs : next.waitRefs = q.waitRefs ++ [item.id] := by
        simp [next, registerPaneWait, QueueData.waitRefs, splitPaneWaiter, List.append_assoc]
      rw [refs]
      refine List.nodup_append.mpr ⟨wf.uniqueWaits, by simp, ?_⟩
      intro a ha b hb eq
      subst b
      have h : a = item.id := List.mem_singleton.mp hb
      exact fresh_not_waitRef wf hm fresh (h ▸ ha)
    · intro id eq
      cases eq
      exact ⟨entry, he, item, hh, rfl, cmd, body⟩

end Tmuxspec.Server.Queue
