import Tmuxspec.Server.HooksTermFireBase

namespace Tmuxspec.Server.Queue

variable {surplus : Option Nat → Nat}

open Parse (bytes)

theorem controlLine_capture (q : QueueData) (client : Option Nat) (line : Bytes) :
    (controlLine q client line).capture = q.capture := by
  unfold controlLine emit
  cases client with
  | none => rfl
  | some id => dsimp only; split <;> rfl

theorem reply_capture (q : QueueData) (client : Option Nat) (r : Except (Option Bytes) Bytes) :
    (reply q client r).capture = q.capture := by
  unfold reply
  split
  · rfl
  · cases client with
    | none => rfl
    | some id => dsimp only; split <;> rfl

theorem foldl_changePhase_fields (ids : List Nat) (d : QueueData) :
    (ids.foldl (fun q id => changePhase q id .continued) d).jobs = d.jobs ∧
    (ids.foldl (fun q id => changePhase q id .continued) d).contexts = d.contexts ∧
    (ids.foldl (fun q id => changePhase q id .continued) d).nextId = d.nextId ∧
    (ids.foldl (fun q id => changePhase q id .continued) d).cfgFinished = d.cfgFinished ∧
    (ids.foldl (fun q id => changePhase q id .continued) d).capture = d.capture := by
  induction ids generalizing d with
  | nil => exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | cons i rs ih => exact ih (changePhase d i .continued)

theorem foldl_changePhase_queues_congr (ids : List Nat) (d1 d2 : QueueData) (h : d1.queues = d2.queues) :
    (ids.foldl (fun q id => changePhase q id .continued) d1).queues =
    (ids.foldl (fun q id => changePhase q id .continued) d2).queues := by
  induction ids generalizing d1 d2 with
  | nil => exact h
  | cons i rs ih => exact ih _ _ (by unfold changePhase; dsimp only; rw [h])

theorem continueItems_pendingHooks (q : QueueData) (ids : List Nat) :
    (continueItems q ids).pendingHooks = q.pendingHooks := by
  unfold continueItems
  induction ids generalizing q with
  | nil => rfl
  | cons i rs ih => exact ih (changePhase q i .continued)

theorem insertBranch_pendingHooks (p : Params) (st : State) (q : QueueData) (prep : Prepared)
    (branch : Option Parse.Value) (timing : Option Bool) :
    (insertBranch p st q prep branch timing).1.pendingHooks = q.pendingHooks := by
  unfold insertBranch
  cases branch with
  | none => rfl
  | some value =>
    dsimp only
    have hPB : (parseBranch p st q prep value (if timing == some false then some prep.parent else none)).1.pendingHooks = q.pendingHooks := by
      unfold parseBranch
      cases value with
      | text _ => rfl
      | block _ => rfl
    cases hR : (parseBranch p st q prep value (if timing == some false then some prep.parent else none)).2 with
    | error msg =>
      dsimp only
      split
      · split
        · exact hPB
        · exact hPB
      · exact (error_pendingHooks ..).trans hPB
    | ok cmds =>
      dsimp only
      split
      · exact hPB
      · exact (insertAfter_pendingHooks ..).trans hPB

theorem continueItems_jobs (q : QueueData) (ids : List Nat) :
    (continueItems q ids).jobs = q.jobs := by
  unfold continueItems
  induction ids generalizing q with
  | nil => rfl
  | cons i rs ih => exact ih (changePhase q i .continued)

theorem insertBranch_jobs (p : Params) (st : State) (q : QueueData) (prep : Prepared)
    (branch : Option Parse.Value) (timing : Option Bool) :
    (insertBranch p st q prep branch timing).1.jobs = q.jobs := by
  unfold insertBranch
  cases branch with
  | none => rfl
  | some value =>
    dsimp only
    have hPB : (parseBranch p st q prep value (if timing == some false then some prep.parent else none)).1.jobs = q.jobs := by
      unfold parseBranch
      cases value with
      | text _ => rfl
      | block _ => rfl
    cases hR : (parseBranch p st q prep value (if timing == some false then some prep.parent else none)).2 with
    | error msg =>
      dsimp only
      split
      · split
        · exact hPB
        · exact hPB
      · exact ((error_structSame ..).jobs).trans hPB
    | ok cmds =>
      dsimp only
      split
      · exact hPB
      · exact (insertAfter_jobs ..).trans hPB

theorem sourceCompleted_pendingHooks_any (p : Params) (st : State) (q : QueueData) (prep : Prepared)
    (tail : Nat) (failed : Bool) (client : Option Nat) :
    (sourceCompleted p st q prep tail failed client).pendingHooks = q.pendingHooks := by
  unfold sourceCompleted
  split
  · rfl
  · dsimp only
    have hQ0 : (if !failed then q else
        match prep.client with
        | some id => if (clientAt st prep.client).any (·.session.isNone) then setRetval q id 1 else q
        | none => if p.literalCaller then { q with cliSourceFailed := true } else q).pendingHooks = q.pendingHooks := by
      cases failed with
      | false => rfl
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        cases prep.client with
        | none => dsimp only; split <;> rfl
        | some id => dsimp only; split <;> rfl
    exact (insertAfter_pendingHooks ..).trans hQ0

theorem except_map_complete_eq {e : Except Bytes (QueueData × Disposition)} {data : QueueData} {disp : Disposition}
    (h : e.map (fun pair => Plan.complete pair.1 pair.2) = .ok (.complete data disp)) :
    e = .ok (data, disp) := by
  cases e with
  | error _ => cases h
  | ok pair =>
    simp only [Except.map, Except.ok.injEq, Plan.complete.injEq] at h
    exact congrArg Except.ok (Prod.ext h.1 h.2)

theorem plan_complete_pendingHooks {p : Params} {st : State} {q data : QueueData} {prep : Prepared}
    {disp : Disposition} (h : plan p st q prep = .ok (.complete data disp)) :
    data.pendingHooks = q.pendingHooks := by
  have hPrintFold : ∀ {α : Type} (xs : List α) (f : QueueData → α → Bytes) (c : Option Nat) (d : QueueData),
      (xs.foldl (fun q x => print st q c (f q x)) d).pendingHooks = d.pendingHooks := by
    intro α xs f c
    induction xs with
    | nil => intro d; rfl
    | cons x tl ih => intro d; simp only [List.foldl_cons, ih, print_pendingHooks]
  have hErrFold : ∀ (xs : List Bytes) (c : Option Nat) (cmd : Option Command) (d : QueueData),
      (xs.foldl (fun q msg => error st q c cmd msg) d).pendingHooks = d.pendingHooks := by
    intro xs c cmd
    induction xs with
    | nil => intro d; rfl
    | cons x tl ih => intro d; simp only [List.foldl_cons, ih, error_pendingHooks]
  unfold plan at h
  dsimp only at h
  split at h
  · have hInner := except_map_complete_eq h
    unfold ifShell at hInner
    cases hArgs : prep.command.args with
    | nil => simp [hArgs] at hInner
    | cons cond rest0 =>
      cases rest0 with
      | nil => simp [hArgs] at hInner
      | cons yes rest =>
        simp only [hArgs, Bind.bind, Except.bind] at hInner
        cases hExp : expand p st q prep (valueText cond) with
        | error _ => simp [hExp] at hInner
        | ok expanded =>
          simp only [hExp] at hInner
          split at hInner
          · simp only [Pure.pure, Except.pure, Except.ok.injEq] at hInner
            have hEq := congrArg Prod.fst hInner; dsimp only at hEq
            rw [← hEq]; exact insertBranch_pendingHooks ..
          · cases hSh : shellResult p expanded with
            | error _ => simp [hSh] at hInner
            | ok outcome =>
              simp only [hSh, Pure.pure, Except.pure, Except.ok.injEq] at hInner
              have hEq := congrArg Prod.fst hInner; dsimp only at hEq
              rw [← hEq]; rfl
  · have hInner := except_map_complete_eq h
    have hTail : (do
        if let some cwd := prep.command.flag 'c' then
          let _ ← expand p st q prep cwd
        let background := prep.command.has 'b'
        if prep.command.has 'C' then
          let some arg := prep.command.args.head? | return ← Except.error (bytes "run-shell -C without command")
          let value ← match arg with
            | .text text => (expand p st q prep text).map Parse.Value.text
            | .block _ => Except.ok arg
          return enqueueJob q prep background (.commands (some value))
        match prep.command.args with
        | [] => return enqueueJob q prep background (.commands none)
        | template :: args =>
          let formats := (args.zipIdx 1).map fun (pair : Parse.Value × Nat) => (bytes (toString pair.2), valueText pair.1)
          let shellCmd ← expand p st q prep (valueText template) formats
          let result ← shellResult p shellCmd
          return enqueueJob q prep background (.shell shellCmd result)) = .ok (data, disp) →
        data.pendingHooks = q.pendingHooks := by
      intro hOk
      have hDropCwd : (do
          let background := prep.command.has 'b'
          if prep.command.has 'C' then
            let some arg := prep.command.args.head? | return ← Except.error (bytes "run-shell -C without command")
            let value ← match arg with
              | .text text => (expand p st q prep text).map Parse.Value.text
              | .block _ => Except.ok arg
            return enqueueJob q prep background (.commands (some value))
          match prep.command.args with
          | [] => return enqueueJob q prep background (.commands none)
          | template :: args =>
            let formats := (args.zipIdx 1).map fun (pair : Parse.Value × Nat) => (bytes (toString pair.2), valueText pair.1)
            let shellCmd ← expand p st q prep (valueText template) formats
            let result ← shellResult p shellCmd
            return enqueueJob q prep background (.shell shellCmd result)) = .ok (data, disp) := by
        cases hCwd : prep.command.flag 'c' with
        | none => simpa only [hCwd, Bind.bind, Except.bind, Pure.pure, Except.pure] using hOk
        | some cwd =>
          simp only [hCwd, Bind.bind, Except.bind] at hOk
          cases hE : expand p st q prep cwd with
          | error _ => simp [hE] at hOk
          | ok _ => simpa only [hE, Bind.bind, Except.bind] using hOk
      dsimp only at hDropCwd
      split at hDropCwd
      · cases hHd : prep.command.args.head? with
        | none => simp [hHd] at hDropCwd
        | some arg =>
          simp only [hHd, Bind.bind, Except.bind] at hDropCwd
          cases arg with
          | text txt =>
            cases hE : expand p st q prep txt with
            | error _ => simp [hE, Except.map] at hDropCwd
            | ok _ =>
              simp only [hE, Except.map, Pure.pure, Except.pure, Except.ok.injEq] at hDropCwd
              have hEq := congrArg Prod.fst hDropCwd; dsimp only at hEq
              rw [← hEq]; rfl
          | block _ =>
            simp only [Pure.pure, Except.pure, Except.ok.injEq] at hDropCwd
            have hEq := congrArg Prod.fst hDropCwd; dsimp only at hEq
            rw [← hEq]; rfl
      · cases hA : prep.command.args with
        | nil =>
          simp only [hA, Pure.pure, Except.pure, Except.ok.injEq] at hDropCwd
          have hEq := congrArg Prod.fst hDropCwd; dsimp only at hEq
          rw [← hEq]; rfl
        | cons tmpl args =>
          simp only [hA, Bind.bind, Except.bind] at hDropCwd
          split at hDropCwd
          · cases hDropCwd
          · split at hDropCwd
            · cases hDropCwd
            · simp only [Pure.pure, Except.pure, Except.ok.injEq] at hDropCwd
              have hEq := congrArg Prod.fst hDropCwd; dsimp only at hEq
              rw [← hEq]; rfl
    unfold runShell at hInner
    cases hDel : prep.command.flag 'd' with
    | some delay =>
      simp only [hDel] at hInner
      cases hDC : delayCheck delay with
      | none => simp [hDC] at hInner
      | some ok =>
        cases ok with
        | false =>
          simp only [hDC, Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hInner
          rw [← hInner.1]; exact error_pendingHooks ..
        | true =>
          simp only [hDC, Bind.bind, Except.bind, Pure.pure, Except.pure] at hInner
          exact hTail hInner
    | none =>
      simp only [hDel] at hInner
      split at hInner
      · simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hInner
        rw [← hInner.1]
      · exact hTail hInner
  · have hInner := except_map_complete_eq h
    unfold sourceFile at hInner
    dsimp only at hInner
    split at hInner
    · simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hInner
      rw [← hInner.1]; exact error_pendingHooks ..
    · simp only [Bind.bind, Except.bind] at hInner
      cases hP : prep.command.args.mapM (fun arg => sourcePath p st { q with sourceDepth := put q.sourceDepth prep.client ((get q.sourceDepth prep.client).getD 0 + 1) } prep (valueText arg)) with
      | error _ => simp [hP] at hInner
      | ok paths =>
        simp only [hP] at hInner
        split at hInner
        · simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hInner
          rw [← hInner.1]
          exact (sourceCompleted_pendingHooks_any ..).trans (hErrFold ..)
        · simp only [Pure.pure, Except.pure, Except.ok.injEq] at hInner
          have hEq := congrArg Prod.fst hInner; dsimp only at hEq
          rw [← hEq]; exact hErrFold ..
  · split at h
    · have hInner := except_map_complete_eq h
      unfold waitForEvent at hInner
      dsimp only at hInner
      split at hInner
      · simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hInner
        rw [← hInner.1]; exact error_pendingHooks ..
      · split at hInner
        · simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hInner
          rw [← hInner.1]; exact hPrintFold ..
        · split at hInner
          · split at hInner
            · simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hInner
              rw [← hInner.1]; exact continueItems_pendingHooks ..
            · simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hInner
              rw [← hInner.1]; exact error_pendingHooks ..
          · split at hInner
            · simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hInner
              rw [← hInner.1]; exact error_pendingHooks ..
            · simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hInner
              rw [← hInner.1]
    · have hInner := except_map_complete_eq h
      unfold waitFor at hInner
      dsimp only at hInner
      split at hInner
      · simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hInner
        rw [← hInner.1]; exact hPrintFold ..
      · split at hInner
        · simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hInner
          rw [← hInner.1]
          unfold wakeNamed
          cases get q.channels _ with
          | none => rfl
          | some ch =>
            dsimp only
            split
            · rfl
            · exact continueItems_pendingHooks ..
        · simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hInner
          rw [← hInner.1]
          cases (channelStep _ _ _ _ _).message with
          | none => exact continueItems_pendingHooks ..
          | some _ => exact (error_pendingHooks ..).trans (continueItems_pendingHooks ..)
  · split at h
    · have hInner := except_map_complete_eq h
      unfold explicitHook at hInner
      dsimp only at hInner
      split at hInner
      · simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq, hookFailure] at hInner
        rw [← hInner.1]; exact error_pendingHooks ..
      · split at hInner
        · simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq, hookFailure] at hInner
          rw [← hInner.1]; exact error_pendingHooks ..
        · simp only [Bind.bind, Except.bind] at hInner
          split at hInner
          · cases hInner
          · split at hInner
            · split at hInner
              · simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq, hookFailure] at hInner
                rw [← hInner.1]; exact error_pendingHooks ..
              · split at hInner
                · cases hInner
                · rename_i _ hEE
                  simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hInner
                  rw [← hInner.1]; exact enqueueEvent_pendingHooks hEE
            · split at hInner
              · cases hInner
              · rename_i _ hEH
                simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hInner
                rw [← hInner.1]; exact enqueueHook_pendingHooks hEH
    · cases h
  · split at h
    · have hInner := except_map_complete_eq h
      unfold showMonitors at hInner
      dsimp only [Bind.bind, Except.bind] at hInner
      cases hNam : prep.command.args.head?.mapM (expand p st q prep ∘ valueText) with
      | error _ => simp [hNam] at hInner
      | ok named =>
        simp only [hNam] at hInner
        split at hInner
        · simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq, hookFailure] at hInner
          rw [← hInner.1]; exact error_pendingHooks ..
        · split at hInner
          · simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq, hookFailure] at hInner
            rw [← hInner.1]; exact error_pendingHooks ..
          · split at hInner
            · simp at hInner
            · simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hInner
              rw [← hInner.1]; exact hPrintFold _ (fun _ l => l) prep.client q
    · cases h
  · split at h <;> cases h
  · split at h <;> cases h
  · cases h

theorem plan_complete_sourceJobs {p : Params} {st : State} {q data : QueueData} {prep : Prepared}
    {disp : Disposition}
    (notSource : String.fromUTF8! ⟨prep.command.name.toArray⟩ ≠ "source-file")
    (h : plan p st q prep = .ok (.complete data disp)) :
    data.jobs.filter isSourceJob = q.jobs.filter isSourceJob := by
  have hPrintFold : ∀ {α : Type} (xs : List α) (f : QueueData → α → Bytes) (c : Option Nat) (d : QueueData),
      (xs.foldl (fun q x => print st q c (f q x)) d).jobs = d.jobs := by
    intro α xs f c
    induction xs with
    | nil => intro d; rfl
    | cons x tl ih => intro d; simp only [List.foldl_cons, ih, print_jobs]
  unfold plan at h
  dsimp only at h
  split at h
  · have hInner := except_map_complete_eq h
    unfold ifShell at hInner
    cases hArgs : prep.command.args with
    | nil => simp [hArgs] at hInner
    | cons cond rest0 =>
      cases rest0 with
      | nil => simp [hArgs] at hInner
      | cons yes rest =>
        simp only [hArgs, Bind.bind, Except.bind] at hInner
        cases hExp : expand p st q prep (valueText cond) with
        | error _ => simp [hExp] at hInner
        | ok expanded =>
          simp only [hExp] at hInner
          split at hInner
          · simp only [Pure.pure, Except.pure, Except.ok.injEq] at hInner
            have hEq := congrArg Prod.fst hInner; dsimp only at hEq
            rw [← hEq]; exact congrArg (fun jobs => jobs.filter isSourceJob) (insertBranch_jobs ..)
          · cases hSh : shellResult p expanded with
            | error _ => simp [hSh] at hInner
            | ok outcome =>
              simp only [hSh, Pure.pure, Except.pure, Except.ok.injEq] at hInner
              have hEq := congrArg Prod.fst hInner; dsimp only at hEq
              rw [← hEq]; simp [enqueueJob, List.filter_append, isSourceJob]
  · have hInner := except_map_complete_eq h
    have hTail : (do
        if let some cwd := prep.command.flag 'c' then
          let _ ← expand p st q prep cwd
        let background := prep.command.has 'b'
        if prep.command.has 'C' then
          let some arg := prep.command.args.head? | return ← Except.error (bytes "run-shell -C without command")
          let value ← match arg with
            | .text text => (expand p st q prep text).map Parse.Value.text
            | .block _ => Except.ok arg
          return enqueueJob q prep background (.commands (some value))
        match prep.command.args with
        | [] => return enqueueJob q prep background (.commands none)
        | template :: args =>
          let formats := (args.zipIdx 1).map fun (pair : Parse.Value × Nat) => (bytes (toString pair.2), valueText pair.1)
          let shellCmd ← expand p st q prep (valueText template) formats
          let result ← shellResult p shellCmd
          return enqueueJob q prep background (.shell shellCmd result)) = .ok (data, disp) →
        data.jobs.filter isSourceJob = q.jobs.filter isSourceJob := by
      intro hOk
      have hDropCwd : (do
          let background := prep.command.has 'b'
          if prep.command.has 'C' then
            let some arg := prep.command.args.head? | return ← Except.error (bytes "run-shell -C without command")
            let value ← match arg with
              | .text text => (expand p st q prep text).map Parse.Value.text
              | .block _ => Except.ok arg
            return enqueueJob q prep background (.commands (some value))
          match prep.command.args with
          | [] => return enqueueJob q prep background (.commands none)
          | template :: args =>
            let formats := (args.zipIdx 1).map fun (pair : Parse.Value × Nat) => (bytes (toString pair.2), valueText pair.1)
            let shellCmd ← expand p st q prep (valueText template) formats
            let result ← shellResult p shellCmd
            return enqueueJob q prep background (.shell shellCmd result)) = .ok (data, disp) := by
        cases hCwd : prep.command.flag 'c' with
        | none => simpa only [hCwd, Bind.bind, Except.bind, Pure.pure, Except.pure] using hOk
        | some cwd =>
          simp only [hCwd, Bind.bind, Except.bind] at hOk
          cases hE : expand p st q prep cwd with
          | error _ => simp [hE] at hOk
          | ok _ => simpa only [hE, Bind.bind, Except.bind] using hOk
      dsimp only at hDropCwd
      split at hDropCwd
      · cases hHd : prep.command.args.head? with
        | none => simp [hHd] at hDropCwd
        | some arg =>
          simp only [hHd, Bind.bind, Except.bind] at hDropCwd
          cases arg with
          | text txt =>
            cases hE : expand p st q prep txt with
            | error _ => simp [hE, Except.map] at hDropCwd
            | ok _ =>
              simp only [hE, Except.map, Pure.pure, Except.pure, Except.ok.injEq] at hDropCwd
              have hEq := congrArg Prod.fst hDropCwd; dsimp only at hEq
              rw [← hEq]; simp [enqueueJob, List.filter_append, isSourceJob]
          | block _ =>
            simp only [Pure.pure, Except.pure, Except.ok.injEq] at hDropCwd
            have hEq := congrArg Prod.fst hDropCwd; dsimp only at hEq
            rw [← hEq]; simp [enqueueJob, List.filter_append, isSourceJob]
      · cases hA : prep.command.args with
        | nil =>
          simp only [hA, Pure.pure, Except.pure, Except.ok.injEq] at hDropCwd
          have hEq := congrArg Prod.fst hDropCwd; dsimp only at hEq
          rw [← hEq]; simp [enqueueJob, List.filter_append, isSourceJob]
        | cons tmpl args =>
          simp only [hA, Bind.bind, Except.bind] at hDropCwd
          split at hDropCwd
          · cases hDropCwd
          · split at hDropCwd
            · cases hDropCwd
            · simp only [Pure.pure, Except.pure, Except.ok.injEq] at hDropCwd
              have hEq := congrArg Prod.fst hDropCwd; dsimp only at hEq
              rw [← hEq]; simp [enqueueJob, List.filter_append, isSourceJob]
    unfold runShell at hInner
    cases hDel : prep.command.flag 'd' with
    | some delay =>
      simp only [hDel] at hInner
      cases hDC : delayCheck delay with
      | none => simp [hDC] at hInner
      | some ok =>
        cases ok with
        | false =>
          simp only [hDC, Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hInner
          rw [← hInner.1]; exact congrArg (fun jobs => jobs.filter isSourceJob) (error_structSame ..).jobs
        | true =>
          simp only [hDC, Bind.bind, Except.bind, Pure.pure, Except.pure] at hInner
          exact hTail hInner
    | none =>
      simp only [hDel] at hInner
      split at hInner
      · simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hInner
        rw [← hInner.1]
      · exact hTail hInner
  · exact (notSource (by assumption)).elim
  · split at h
    · have hInner := except_map_complete_eq h
      unfold waitForEvent at hInner
      dsimp only at hInner
      split at hInner
      · simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hInner
        rw [← hInner.1]; exact congrArg (fun jobs => jobs.filter isSourceJob) (error_structSame ..).jobs
      · split at hInner
        · simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hInner
          rw [← hInner.1]; exact congrArg (fun jobs => jobs.filter isSourceJob) (hPrintFold ..)
        · split at hInner
          · split at hInner
            · simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hInner
              rw [← hInner.1]; exact congrArg (fun jobs => jobs.filter isSourceJob) (continueItems_jobs ..)
            · simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hInner
              rw [← hInner.1]; exact congrArg (fun jobs => jobs.filter isSourceJob) (error_structSame ..).jobs
          · split at hInner
            · simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hInner
              rw [← hInner.1]; exact congrArg (fun jobs => jobs.filter isSourceJob) (error_structSame ..).jobs
            · simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hInner
              rw [← hInner.1]
    · have hInner := except_map_complete_eq h
      unfold waitFor at hInner
      dsimp only at hInner
      split at hInner
      · simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hInner
        rw [← hInner.1]; exact congrArg (fun jobs => jobs.filter isSourceJob) (hPrintFold ..)
      · split at hInner
        · simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hInner
          rw [← hInner.1]
          unfold wakeNamed
          cases get q.channels _ with
          | none => rfl
          | some ch =>
            dsimp only
            split
            · rfl
            · exact congrArg (fun jobs => jobs.filter isSourceJob) (continueItems_jobs ..)
        · simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hInner
          rw [← hInner.1]
          cases (channelStep _ _ _ _ _).message with
          | none => exact congrArg (fun jobs => jobs.filter isSourceJob) (continueItems_jobs ..)
          | some _ => exact congrArg (fun jobs => jobs.filter isSourceJob) ((error_structSame ..).jobs.trans (continueItems_jobs ..))
  · split at h
    · have hInner := except_map_complete_eq h
      unfold explicitHook at hInner
      dsimp only at hInner
      split at hInner
      · simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq, hookFailure] at hInner
        rw [← hInner.1]; exact congrArg (fun jobs => jobs.filter isSourceJob) (error_structSame ..).jobs
      · split at hInner
        · simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq, hookFailure] at hInner
          rw [← hInner.1]; exact congrArg (fun jobs => jobs.filter isSourceJob) (error_structSame ..).jobs
        · simp only [Bind.bind, Except.bind] at hInner
          split at hInner
          · cases hInner
          · split at hInner
            · split at hInner
              · simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq, hookFailure] at hInner
                rw [← hInner.1]; exact congrArg (fun jobs => jobs.filter isSourceJob) (error_structSame ..).jobs
              · split at hInner
                · cases hInner
                · rename_i _ hEE
                  simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hInner
                  rw [← hInner.1]; exact congrArg (fun jobs => jobs.filter isSourceJob) (enqueueEvent_jobs hEE)
            · split at hInner
              · cases hInner
              · rename_i _ hEH
                simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hInner
                rw [← hInner.1]; exact congrArg (fun jobs => jobs.filter isSourceJob) (enqueueHook_jobs hEH)
    · cases h
  · split at h
    · have hInner := except_map_complete_eq h
      unfold showMonitors at hInner
      dsimp only [Bind.bind, Except.bind] at hInner
      cases hNam : prep.command.args.head?.mapM (expand p st q prep ∘ valueText) with
      | error _ => simp [hNam] at hInner
      | ok named =>
        simp only [hNam] at hInner
        split at hInner
        · simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq, hookFailure] at hInner
          rw [← hInner.1]; exact congrArg (fun jobs => jobs.filter isSourceJob) (error_structSame ..).jobs
        · split at hInner
          · simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq, hookFailure] at hInner
            rw [← hInner.1]; exact congrArg (fun jobs => jobs.filter isSourceJob) (error_structSame ..).jobs
          · split at hInner
            · simp at hInner
            · simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hInner
              rw [← hInner.1]; exact congrArg (fun jobs => jobs.filter isSourceJob) (hPrintFold _ (fun _ l => l) prep.client q)
    · cases h
  · split at h <;> cases h
  · split at h <;> cases h
  · cases h

theorem runCallback_pendingHooks {p : Params} {st : State} {q qCb : QueueData} {item : Item}
    {cb0 : Callback} (h : runCallback p st q item cb0 = .ok qCb) :
    qCb.pendingHooks = q.pendingHooks := by
  unfold runCallback at h
  cases cb0 with
  | noop => simp only [Except.ok.injEq] at h; rw [← h]
  | print line => simp only [Except.ok.injEq] at h; rw [← h]; exact print_pendingHooks ..
  | parseError msg ctrl =>
    cases ctrl with
    | true =>
      simp only [Except.ok.injEq] at h; rw [← h]
      let a1 := guard p st q item.client "begin" true
      let a2 := if (clientAt st item.client).any (·.control) then
          controlLine a1 item.client (bytes "parse error: " ++ msg) else a1
      let a3 := if a2.capture then { a2 with replies := a2.replies ++ [(item.client, .error (some msg))] } else a2
      have h1 : a1.pendingHooks = q.pendingHooks := guard_pendingHooks ..
      have h2 : a2.pendingHooks = q.pendingHooks := by
        dsimp only [a2]; split
        · exact (controlLine_pendingHooks ..).trans h1
        · exact h1
      have h3 : a3.pendingHooks = q.pendingHooks := by
        dsimp only [a3]; split <;> exact h2
      exact (guard_pendingHooks ..).trans h3
    | false =>
      dsimp only at h
      split at h
      · simp only [Except.ok.injEq] at h; rw [← h]; exact reply_pendingHooks ..
      · split at h
        · cases h
        · split at h
          · simp only [Except.ok.injEq] at h; rw [← h]
          · simp only [Except.ok.injEq] at h; rw [← h]; exact error_pendingHooks ..
  | sourceComplete client =>
    simp only [Except.ok.injEq] at h; rw [← h]
    have hAux : ∀ (cs : List Bytes) (d : QueueData),
        (cs.foldl (fun q cause =>
          if (clientAt st item.client).any (·.control) then
            controlLine q item.client (bytes "%config-error " ++ cause)
          else print st q item.client cause) d).pendingHooks = d.pendingHooks := by
      intro cs
      induction cs with
      | nil => intro d; rfl
      | cons c tl ih =>
        intro d; simp only [List.foldl_cons, ih]
        split
        · exact controlLine_pendingHooks ..
        · exact print_pendingHooks ..
    exact hAux q.causes q
  | commandDone =>
    simp only [Except.ok.injEq] at h; rw [← h]
    split
    · exact reply_pendingHooks ..
    · rfl

theorem waitForEvent_step {StateOk : State → Prop} {p : Params} {tree : SourceTree} {hooks : List Bytes}
    {calls : Bytes → Bytes → Prop} {M : Nat} {rank : Bytes → Nat}
    (inp : TermInputs StateOk p tree hooks calls)
    (hRankLt : ∀ h ∈ hooks, rank h < hooks.length)
    {st : State} (hSt : StateOk st) {q : QueueData} {key : Option Nat} {prep : Prepared}
    {head : Item} {tail : List Item} {cmd : Command}
    (wf : q.WellFormed surplus) (cb : CtxBound q)
    (hParent : prep.parent = head) (hCmd : prep.command = cmd) (hName : cmdNameStr cmd = "wait-for")
    (hItems : items q key = head :: tail) (hFresh : head.phase = .fresh) (hBody : head.body = .command cmd)
    (hNoErr : NoClientlessParseError q)
    (hCmds : ∀ it ∈ q.allItems, ∀ c, it.body = .command c → CmdInGraph p hooks calls (contextAt q it.context) c)
    (hJobs : ∀ j ∈ q.jobs, JobOk p hooks calls q j) :
    ∃ data disp out, waitForEvent st q prep = .ok (data, disp) ∧
      finish p st data key prep (p.metadata cmd.name) disp = .ok out ∧
      MSetLt ElemLt (queueElems M (ctxRankOf hooks rank) out) (queueElems M (ctxRankOf hooks rank) q) ∧
      out.WellFormed surplus ∧ out.cfgFinished = q.cfgFinished ∧ out.capture = q.capture ∧
      CtxBound out ∧ (∀ k, out.openSources k = q.openSources k) ∧
      NoClientlessParseError out ∧
      (∀ it ∈ out.allItems, ∀ c, it.body = .command c → CmdInGraph p hooks calls (contextAt out it.context) c) ∧
      (∀ j ∈ out.jobs, JobOk p hooks calls out j) ∧
      ((itemAt out head.id).any (·.phase == .waiting) = true → ∀ k, k ≠ key → items out k = items q k) := by
  let bound := ElemKey.active (globalTierOf (contextAt q head.context)) (M - itemDepth q.jobs head tail) 1
    (ctxRankOf hooks rank (contextAt q head.context)) (cmdBlockDepth cmd) 1
  have hErrCase : ∀ (msg : Bytes),
      let data := error st q prep.client (some cmd) msg
      ∃ out, finish p st data key prep (p.metadata cmd.name) .error = .ok out ∧
        MSetLt ElemLt (queueElems M (ctxRankOf hooks rank) out) (queueElems M (ctxRankOf hooks rank) q) ∧
        out.WellFormed surplus ∧ out.cfgFinished = q.cfgFinished ∧ out.capture = q.capture ∧
        CtxBound out ∧ (∀ k, out.openSources k = q.openSources k) ∧
        NoClientlessParseError out ∧
        (∀ it ∈ out.allItems, ∀ c, it.body = .command c → CmdInGraph p hooks calls (contextAt out it.context) c) ∧
        (∀ j ∈ out.jobs, JobOk p hooks calls out j) ∧
        ((itemAt out head.id).any (·.phase == .waiting) = true → ∀ k, k ≠ key → items out k = items q k) := by
    intro msg
    let data := error st q prep.client (some cmd) msg
    have hS := error_structSame st q prep.client (some cmd) msg
    have hSB := stepBelow_of_structSame (p := p) (hooks := hooks) (calls := calls)
      (M := M) (rank := rank) (bound := bound) ((wellFormedWith_none_iff q).mpr wf) cb hS (error_capture st q _ _ _)
    obtain ⟨out, hFin⟩ := finish_ok_of_total inp.hooksWellTyped inp.expandTotal inp.eventFilterTotal hSt data key prep (p.metadata cmd.name) .error
    obtain ⟨hM, hWfO, hCfgO, hCapO, hCbO, hOpenO, hNoErrO, hCmdsO, hJobsO⟩ :=
      finish_of_stepBelow (result := .error) wf cb hRankLt hSt inp.hookBodies hParent hCmd hItems hFresh hBody hNoErr hCmds hJobs
        hSB (by rw [items, hS.queues]; unfold items at hItems; rw [hItems]; rfl) hFin
    refine ⟨out, hFin, hM, hWfO, hCfgO, hCapO, hCbO, hOpenO, hNoErrO, hCmdsO, hJobsO, ?_⟩
    intro hW
    have hWfD : data.WellFormed surplus := (wellFormedWith_none_iff data).mp hSB.wf
    have hItemsD : items data key = head :: tail := by rw [items, hS.queues]; exact hItems
    have hF0 := finish_nonWait_no_item hWfD hParent hItemsD hFresh hBody (by decide) hFin
    rw [hF0] at hW; cases hW
  let name := cmd.args.head?.map valueText |>.getD []
  by_cases hInv : (!Options.isUser name && !(Options.options_search Options.catalog name).any (·.isHook)) = true
  · obtain ⟨out, hFin, rest⟩ := hErrCase (bytes "invalid event: " ++ name)
    refine ⟨_, .error, out, ?_, hFin, rest⟩
    unfold waitForEvent; rw [hCmd]; simp only [hInv, ↓reduceIte, Pure.pure, Except.pure, name]
  · let namedWaiters := q.eventWaiters.filter (·.name == name)
    by_cases hL : cmd.has 'l' = true
    · let data := namedWaiters.foldl (fun q w => print st q prep.client (waiterName st q w.item)) q
      have hS : StructSame q data :=
        foldl_structSame namedWaiters (fun d w => print st d prep.client (waiterName st d w.item)) q
          (fun d w => print_structSame st d prep.client (waiterName st d w.item))
      have hCap : data.capture = q.capture := by
        have hAux : ∀ (ws : List EventWaiter) (d : QueueData),
            (ws.foldl (fun d w => print st d prep.client (waiterName st d w.item)) d).capture = d.capture := by
          intro ws
          induction ws with
          | nil => intro d; rfl
          | cons w rest ih => intro d; simp only [List.foldl_cons, ih, print_capture]
        exact hAux namedWaiters q
      have hSB := stepBelow_of_structSame (p := p) (hooks := hooks) (calls := calls)
        (M := M) (rank := rank) (bound := bound) ((wellFormedWith_none_iff q).mpr wf) cb hS hCap
      obtain ⟨out, hFin⟩ := finish_ok_of_total inp.hooksWellTyped inp.expandTotal inp.eventFilterTotal hSt data key prep (p.metadata cmd.name) .normal
      obtain ⟨hM, hWfO, hCfgO, hCapO, hCbO, hOpenO, hNoErrO, hCmdsO, hJobsO⟩ :=
        finish_of_stepBelow (result := .normal) wf cb hRankLt hSt inp.hookBodies hParent hCmd hItems hFresh hBody hNoErr hCmds hJobs
          hSB (by rw [items, hS.queues]; unfold items at hItems; rw [hItems]; rfl) hFin
      refine ⟨data, .normal, out, ?_, hFin, hM, hWfO, hCfgO, hCapO, hCbO, hOpenO, hNoErrO, hCmdsO, hJobsO, ?_⟩
      · unfold waitForEvent; rw [hCmd]; simp only [hInv, Bool.false_eq_true, ↓reduceIte, hL, Pure.pure, Except.pure, data, namedWaiters, name]
      · intro hW
        have hWfD : data.WellFormed surplus := (wellFormedWith_none_iff data).mp hSB.wf
        have hItemsD : items data key = head :: tail := by rw [items, hS.queues]; exact hItems
        have hF0 := finish_nonWait_no_item hWfD hParent hItemsD hFresh hBody (by decide) hFin
        rw [hF0] at hW; cases hW
    · cases hWFlag : cmd.flag 'w' with
      | some client =>
        cases hFind : namedWaiters.find? (fun w => waiterMatches st q w.item client) with
        | none =>
          obtain ⟨out, hFin, rest⟩ := hErrCase (bytes "waiter " ++ client ++ bytes " not found")
          refine ⟨_, .error, out, ?_, hFin, rest⟩
          unfold waitForEvent; rw [hCmd]
          simp only [hInv, hL, Bool.false_eq_true, ↓reduceIte, hWFlag, hFind, Pure.pure, Except.pure, namedWaiters, name]
        | some waiter =>
          let q0 : QueueData := { q with eventWaiters := q.eventWaiters.filter (·.item != waiter.item) }
          let data := continueItems q0 [waiter.item]
          have hWEq : waitForEvent st q prep = .ok (data, .normal) := by
            unfold waitForEvent; rw [hCmd]
            simp only [hInv, hL, Bool.false_eq_true, ↓reduceIte, hWFlag, hFind, Pure.pure, Except.pure, data, q0, namedWaiters, name]
          obtain ⟨hWfD, _, hHdD, _⟩ := waitForEvent_wf wf st prep hParent hBody (by rw [hItems]; rfl) hFresh (data, .normal) hWEq
          have hWfD' : data.WellFormedWith none surplus := by simpa using hWfD
          have hWMem : waiter ∈ q.eventWaiters := (List.mem_filter.mp (List.mem_of_find?_eq_some hFind)).1
          have hWait : ∀ wid ∈ [waiter.item], ∀ it, itemAt q wid = some it → PendingWait none it := by
            intro wid hIn it hAt
            simp only [List.mem_singleton] at hIn; subst hIn
            obtain ⟨x, hAx, hPx⟩ := wf.events waiter hWMem
            rw [hAx] at hAt; cases Option.some.inj hAt; exact Or.inl hPx
          have hSB : StepBelow (surplus := surplus) p hooks calls M rank none bound q data :=
            stepBelow_of_continueItems ((wellFormedWith_none_iff q).mpr wf) hWfD' cb [waiter.item]
              rfl rfl rfl rfl rfl rfl hWait (elemLt_cont_active ..)
          obtain ⟨out, hFin⟩ := finish_ok_of_total inp.hooksWellTyped inp.expandTotal inp.eventFilterTotal hSt data key prep (p.metadata cmd.name) .normal
          obtain ⟨hM, hWfO, hCfgO, hCapO, hCbO, hOpenO, hNoErrO, hCmdsO, hJobsO⟩ :=
            finish_of_stepBelow (result := .normal) wf cb hRankLt hSt inp.hookBodies hParent hCmd hItems hFresh hBody hNoErr hCmds hJobs
              hSB hHdD hFin
          refine ⟨data, .normal, out, hWEq, hFin, hM, hWfO, hCfgO, hCapO, hCbO, hOpenO, hNoErrO, hCmdsO, hJobsO, ?_⟩
          intro hW
          have hWfDN : data.WellFormed surplus := (wellFormedWith_none_iff data).mp hWfD'
          cases hID : items data key with
          | nil => simp [hID] at hHdD
          | cons h1 tl1 =>
            rw [hID, List.head?_cons, Option.some.injEq] at hHdD; subst h1
            have hF0 := finish_nonWait_no_item hWfDN hParent hID hFresh hBody (by decide) hFin
            rw [hF0] at hW; cases hW
      | none =>
        by_cases hNoCl : (prep.client.isNone && !(contextAt q prep.parent.context).commandLine) = true
        · obtain ⟨out, hFin, rest⟩ := hErrCase (bytes "not able to wait")
          refine ⟨_, .error, out, ?_, hFin, rest⟩
          unfold waitForEvent; rw [hCmd]
          simp only [hInv, hL, Bool.false_eq_true, ↓reduceIte, hWFlag, hNoCl, Pure.pure, Except.pure, name]
        · let waiter : EventWaiter := ⟨prep.parent.id, name, cmd.flag 'F', cmd.has 'v', none⟩
          let data : QueueData := { q with eventWaiters := q.eventWaiters ++ [waiter] }
          have hWEq : waitForEvent st q prep = .ok (data, .wait) := by
            unfold waitForEvent; rw [hCmd]
            simp only [hInv, hL, hNoCl, Bool.false_eq_true, ↓reduceIte, hWFlag, Pure.pure, Except.pure, data, waiter, name]
          obtain ⟨hWfD, _, hHdD, _⟩ := waitForEvent_wf wf st prep hParent hBody (by rw [hItems]; rfl) hFresh (data, .wait) hWEq
          have hWfD' : data.WellFormedWith (some prep.parent.id) surplus := by simpa using hWfD
          have hCbD : CtxBound data := ⟨cb.keys, cb.items⟩
          have hNoSrc : ∀ j ∈ data.jobs, ∀ b, j.work = .source b → b.tail ≠ head.id := fun j hj b hw =>
            (no_sourceJob_in_ready_queue wf (by rw [hItems]; rfl) (by rw [hFresh]; decide) j hj b hw head (by rw [hItems]; simp)).symm
          obtain ⟨out, hFin⟩ := finish_ok_of_total inp.hooksWellTyped inp.expandTotal inp.eventFilterTotal hSt data key prep (p.metadata cmd.name) .wait
          have hDataElems : queueElems M (ctxRankOf hooks rank) data = queueElems M (ctxRankOf hooks rank) q := by
            unfold queueElems; dsimp only [data]; congr 1
            apply flatMap_congr; intro e _
            exact queueListElems_congr (fun _ _ _ _ _ _ => rfl) (fun _ _ _ _ => ⟨rfl, rfl⟩)
          obtain ⟨hM, hWfO, hCfgO, hCapO, hCbO, hOpenO, hNoErrO, hCmdsO, hJobsO⟩ :=
            finish_of_below_head (M := M) (result := .wait) wf hItems hFresh hBody hWfD' hCbD hRankLt hSt inp.hookBodies
              hParent hCmd hItems rfl rfl rfl rfl (by rw [hDataElems]; exact belowMSet_refl _) hNoErr hCmds hJobs hNoSrc hFin
          refine ⟨data, .wait, out, hWEq, hFin, hM, hWfO, hCfgO, hCapO, hCbO, hOpenO, hNoErrO, hCmdsO, hJobsO, ?_⟩
          intro _ k hNe
          have hNoAfter : (p.metadata cmd.name).afterHook = false :=
            inp.waitNoAfterHook cmd.name (by change cmdNameStr cmd ∈ _; rw [hName]; simp)
          exact finish_wait_other_queues hWfD' hParent hItems hNoAfter hFin k hNe

theorem waitFor_step {StateOk : State → Prop} {p : Params} {tree : SourceTree} {hooks : List Bytes}
    {calls : Bytes → Bytes → Prop} {M : Nat} {rank : Bytes → Nat}
    (inp : TermInputs StateOk p tree hooks calls)
    (hRankLt : ∀ h ∈ hooks, rank h < hooks.length)
    {st : State} {commandLine : Bool} (hSt : StateOk st) {q : QueueData} {key : Option Nat} {prep : Prepared}
    {head : Item} {tail : List Item} {cmd : Command}
    (wf : q.WellFormed surplus) (cb : CtxBound q)
    (hParent : prep.parent = head) (hCmd : prep.command = cmd) (hName : cmdNameStr cmd = "wait-for")
    (hItems : items q key = head :: tail) (hFresh : head.phase = .fresh) (hBody : head.body = .command cmd)
    (hNoErr : NoClientlessParseError q)
    (hCmds : ∀ it ∈ q.allItems, ∀ c, it.body = .command c → CmdInGraph p hooks calls (contextAt q it.context) c)
    (hJobs : ∀ j ∈ q.jobs, JobOk p hooks calls q j) :
    ∃ data disp out, waitFor st q prep commandLine = .ok (data, disp) ∧
      finish p st data key prep (p.metadata cmd.name) disp = .ok out ∧
      MSetLt ElemLt (queueElems M (ctxRankOf hooks rank) out) (queueElems M (ctxRankOf hooks rank) q) ∧
      out.WellFormed surplus ∧ out.cfgFinished = q.cfgFinished ∧ out.capture = q.capture ∧
      CtxBound out ∧ (∀ k, out.openSources k = q.openSources k) ∧
      NoClientlessParseError out ∧
      (∀ it ∈ out.allItems, ∀ c, it.body = .command c → CmdInGraph p hooks calls (contextAt out it.context) c) ∧
      (∀ j ∈ out.jobs, JobOk p hooks calls out j) ∧
      ((itemAt out head.id).any (·.phase == .waiting) = true → ∀ k, k ≠ key → items out k = items q k) := by
  let bound := ElemKey.active (globalTierOf (contextAt q head.context)) (M - itemDepth q.jobs head tail) 1
    (ctxRankOf hooks rank (contextAt q head.context)) (cmdBlockDepth cmd) 1
  let name := cmd.args.head?.map valueText |>.getD []
  by_cases hL : cmd.has 'l' = true
  · let ch := (get q.channels name).getD {}
    let data := (ch.waiters ++ ch.lockers).foldl (fun q id => print st q prep.client (waiterName st q id)) q
    have hS : StructSame q data :=
      foldl_structSame (ch.waiters ++ ch.lockers) (fun d id => print st d prep.client (waiterName st d id)) q
        (fun d id => print_structSame st d prep.client (waiterName st d id))
    have hCap : data.capture = q.capture := by
      have hAux : ∀ (ids : List Nat) (d : QueueData),
          (ids.foldl (fun d id => print st d prep.client (waiterName st d id)) d).capture = d.capture := by
        intro ids
        induction ids with
        | nil => intro d; rfl
        | cons i rs ih => intro d; simp only [List.foldl_cons, ih, print_capture]
      exact hAux (ch.waiters ++ ch.lockers) q
    have hSB := stepBelow_of_structSame (p := p) (hooks := hooks) (calls := calls)
      (M := M) (rank := rank) (bound := bound) ((wellFormedWith_none_iff q).mpr wf) cb hS hCap
    obtain ⟨out, hFin⟩ := finish_ok_of_total inp.hooksWellTyped inp.expandTotal inp.eventFilterTotal hSt data key prep (p.metadata cmd.name) .normal
    obtain ⟨hM, hWfO, hCfgO, hCapO, hCbO, hOpenO, hNoErrO, hCmdsO, hJobsO⟩ :=
      finish_of_stepBelow (result := .normal) wf cb hRankLt hSt inp.hookBodies hParent hCmd hItems hFresh hBody hNoErr hCmds hJobs
        hSB (by rw [items, hS.queues]; unfold items at hItems; rw [hItems]; rfl) hFin
    refine ⟨data, .normal, out, ?_, hFin, hM, hWfO, hCfgO, hCapO, hCbO, hOpenO, hNoErrO, hCmdsO, hJobsO, ?_⟩
    · unfold waitFor; rw [hCmd]; simp only [hL, ↓reduceIte, Pure.pure, Except.pure, data, ch, name]
    · intro hW
      have hWfD : data.WellFormed surplus := (wellFormedWith_none_iff data).mp hSB.wf
      have hItemsD : items data key = head :: tail := by rw [items, hS.queues]; exact hItems
      have hF0 := finish_nonWait_no_item hWfD hParent hItemsD hFresh hBody (by decide) hFin
      rw [hF0] at hW; cases hW
  · cases hWFlag : cmd.flag 'w' with
    | some client =>
      let data := wakeNamed st q name client
      have hWEq : waitFor st q prep commandLine = .ok (data, .normal) := by
        unfold waitFor; rw [hCmd]; simp only [hL, Bool.false_eq_true, ↓reduceIte, hWFlag, Pure.pure, Except.pure, data, name]
      obtain ⟨hWfD, _, hHdD, _⟩ := waitFor_wf wf st prep hParent hBody (by rw [hItems]; rfl) hFresh (data, .normal) hWEq
      have hWfD' : data.WellFormedWith none surplus := by simpa using hWfD
      have hSB : StepBelow (surplus := surplus) p hooks calls M rank none bound q data := by
        unfold data wakeNamed
        cases hCh : get q.channels name with
        | none => exact stepBelow_refl ((wellFormedWith_none_iff q).mpr wf) cb
        | some ch =>
          dsimp only
          cases hF1 : ch.waiters.find? (fun wid0 => waiterMatches st q wid0 client) with
          | some wid0 =>
            have hMem : wid0 ∈ ch.waiters ++ ch.lockers := List.mem_append_left _ (List.mem_of_find?_eq_some hF1)
            have hWait : ∀ wid ∈ [wid0], ∀ it, itemAt q wid = some it → PendingWait none it := by
              intro wid hIn it hAt
              simp only [List.mem_singleton] at hIn; rw [hIn] at hAt
              obtain ⟨x, hAx, hPx⟩ := wf.waiters name ch hCh wid0 hMem
              rw [hAx] at hAt; cases Option.some.inj hAt; exact Or.inl hPx
            have hWfD1 : (continueItems (setChannel q name (if emptyChannel { ch with waiters := ch.waiters.filter (· != wid0) } then none else some { ch with waiters := ch.waiters.filter (· != wid0) })) [wid0]).WellFormedWith none surplus := by
              simpa [data, wakeNamed, hCh, hF1] using hWfD'
            exact stepBelow_of_continueItems ((wellFormedWith_none_iff q).mpr wf) hWfD1 cb [wid0]
              rfl rfl rfl rfl rfl rfl hWait (elemLt_cont_active ..)
          | none =>
            cases hF2 : ch.lockers.find? (fun wid0 => waiterMatches st q wid0 client) with
            | none => exact stepBelow_refl ((wellFormedWith_none_iff q).mpr wf) cb
            | some wid0 =>
              have hMem : wid0 ∈ ch.waiters ++ ch.lockers := List.mem_append_right _ (List.mem_of_find?_eq_some hF2)
              have hWait : ∀ wid ∈ [wid0], ∀ it, itemAt q wid = some it → PendingWait none it := by
                intro wid hIn it hAt
                simp only [List.mem_singleton] at hIn; rw [hIn] at hAt
                obtain ⟨x, hAx, hPx⟩ := wf.waiters name ch hCh wid0 hMem
                rw [hAx] at hAt; cases Option.some.inj hAt; exact Or.inl hPx
              have hWfD1 : (continueItems (setChannel q name (if emptyChannel { ch with lockers := ch.lockers.filter (· != wid0) } then none else some { ch with lockers := ch.lockers.filter (· != wid0) })) [wid0]).WellFormedWith none surplus := by
                simpa [data, wakeNamed, hCh, hF1, hF2] using hWfD'
              exact stepBelow_of_continueItems ((wellFormedWith_none_iff q).mpr wf) hWfD1 cb [wid0]
                rfl rfl rfl rfl rfl rfl hWait (elemLt_cont_active ..)
      obtain ⟨out, hFin⟩ := finish_ok_of_total inp.hooksWellTyped inp.expandTotal inp.eventFilterTotal hSt data key prep (p.metadata cmd.name) .normal
      obtain ⟨hM, hWfO, hCfgO, hCapO, hCbO, hOpenO, hNoErrO, hCmdsO, hJobsO⟩ :=
        finish_of_stepBelow (result := .normal) wf cb hRankLt hSt inp.hookBodies hParent hCmd hItems hFresh hBody hNoErr hCmds hJobs
          hSB hHdD hFin
      refine ⟨data, .normal, out, hWEq, hFin, hM, hWfO, hCfgO, hCapO, hCbO, hOpenO, hNoErrO, hCmdsO, hJobsO, ?_⟩
      intro hW
      have hWfDN : data.WellFormed surplus := (wellFormedWith_none_iff data).mp hWfD'
      cases hID : items data key with
      | nil => simp [hID] at hHdD
      | cons h1 tl1 =>
        rw [hID, List.head?_cons, Option.some.injEq] at hHdD; subst h1
        have hF0 := finish_nonWait_no_item hWfDN hParent hID hFresh hBody (by decide) hFin
        rw [hF0] at hW; cases hW
    | none =>
      let op := if cmd.has 'S' then WaitOp.signal else if cmd.has 'L' then WaitOp.lock
        else if cmd.has 'U' then WaitOp.unlock else WaitOp.wait
      let res := channelStep op name (get q.channels name) prep.parent.id (commandLine || prep.client.isSome)
      let q1 := continueItems (setChannel q name res.channel) res.resumed
      let data := res.message.elim q1 (error st q1 prep.client (some cmd))
      have hWEq : waitFor st q prep commandLine = .ok (data, res.disposition) := by
        unfold waitFor; rw [hCmd]
        simp only [hL, Bool.false_eq_true, ↓reduceIte, hWFlag, Pure.pure, Except.pure, data, q1, res, op, name]
      obtain ⟨hWfD, _, hHdD, _⟩ := waitFor_wf wf st prep hParent hBody (by rw [hItems]; rfl) hFresh (data, res.disposition) hWEq
      have hMsgS : StructSame q1 data ∧ data.capture = q1.capture := by
        dsimp only [data]
        cases res.message with
        | none => exact ⟨StructSame.refl q1, rfl⟩
        | some msg => exact ⟨error_structSame st q1 prep.client (some cmd) msg, error_capture st q1 _ _ msg⟩
      cases hDisp : res.disposition with
      | wait =>
        have hResNil : res.resumed = [] := by
          have hAux : ∀ (op0 : WaitOp) (ch0 : Option Channel) (hasCl : Bool),
              (channelStep op0 name ch0 prep.parent.id hasCl).disposition = .wait →
              (channelStep op0 name ch0 prep.parent.id hasCl).resumed = [] := by
            intro op0 ch0 hasCl hD0
            unfold channelStep at hD0 ⊢
            cases op0 with
            | wait =>
              cases hasCl
              · simp at hD0
              · cases hW : (ch0.getD {}).woken <;> simp [hW] at hD0 ⊢
            | signal =>
              dsimp only at hD0
              split at hD0 <;> simp at hD0
            | lock =>
              cases hasCl
              · simp at hD0
              · cases hL0 : (ch0.getD {}).locked <;> simp [hL0] at hD0 ⊢
            | unlock =>
              dsimp only at hD0
              cases hL0 : (ch0.getD {}).locked
              · simp [hL0] at hD0
              · cases hLk : (ch0.getD {}).lockers <;> simp [hL0, hLk] at hD0
          exact hAux op (get q.channels name) (commandLine || prep.client.isSome) hDisp
        have hWfD' : data.WellFormedWith (some prep.parent.id) surplus := by simpa [hDisp] using hWfD
        have hQ1Same : q1.queues = q.queues ∧ q1.contexts = q.contexts ∧ q1.jobs = q.jobs ∧
            q1.nextId = q.nextId ∧ q1.cfgFinished = q.cfgFinished ∧ q1.capture = q.capture := by
          simp [q1, hResNil, continueItems, setChannel]
        have hDataQ : data.queues = q.queues := hMsgS.1.queues.trans hQ1Same.1
        have hDataCtx : data.contexts = q.contexts := hMsgS.1.contexts.trans hQ1Same.2.1
        have hDataJobs : data.jobs = q.jobs := hMsgS.1.jobs.trans hQ1Same.2.2.1
        have hDataNid : data.nextId = q.nextId := hMsgS.1.nextId.trans hQ1Same.2.2.2.1
        have hDataCfg : data.cfgFinished = q.cfgFinished := hMsgS.1.cfgFinished.trans hQ1Same.2.2.2.2.1
        have hDataCap : data.capture = q.capture := hMsgS.2.trans hQ1Same.2.2.2.2.2
        have hElemsEq : queueElems M (ctxRankOf hooks rank) data = queueElems M (ctxRankOf hooks rank) q := by
          unfold queueElems; rw [hDataQ, hDataJobs]
          congr 1
          · apply flatMap_congr; intro e _
            exact queueListElems_congr (fun _ _ _ _ _ _ => by unfold itemDepth; rw [hDataJobs])
              (fun _ _ _ _ => ⟨by unfold contextAt; rw [hDataCtx], by unfold contextAt; rw [hDataCtx]⟩)
          · apply List.map_congr_left; intro j _
            exact jobElem_congr ⟨by unfold contextAt; rw [hDataCtx], by unfold contextAt; rw [hDataCtx]⟩
              (fun _ _ _ => by unfold suffixAfterItem; rw [hDataQ])
              (fun _ _ => by unfold sourceJobDepth suffixAfterItem; rw [hDataQ])
        have hAllEq : data.allItems = q.allItems := by unfold QueueData.allItems; rw [hDataQ]
        have hCbD : CtxBound data :=
          ⟨fun e he => by rw [hDataCtx] at he; rw [hDataNid]; exact cb.keys e he,
           fun it hit => by rw [hDataNid]; exact cb.items it (hAllEq ▸ hit)⟩
        have hOpenD : ∀ k, data.openSources k = q.openSources k := fun k => by
          unfold QueueData.openSources; rw [hDataJobs, hAllEq]
        have hNoSrcD : ∀ j ∈ data.jobs, ∀ b, j.work = .source b → b.tail ≠ head.id := fun j hj b hw =>
          (no_sourceJob_in_ready_queue wf (by rw [hItems]; rfl) (by rw [hFresh]; decide) j (hDataJobs ▸ hj) b hw head (by rw [hItems]; simp)).symm
        obtain ⟨out, hFin⟩ := finish_ok_of_total inp.hooksWellTyped inp.expandTotal inp.eventFilterTotal hSt data key prep (p.metadata cmd.name) .wait
        have hItemsD : items data key = head :: tail := by unfold items; rw [hDataQ]; exact hItems
        obtain ⟨hM, hWfO, hCfgO, hCapO, hCbO, hOpenO, hNoErrO, hCmdsO, hJobsO⟩ :=
          finish_of_below_head (result := .wait) wf hItems hFresh hBody hWfD' hCbD hRankLt hSt inp.hookBodies
            hParent hCmd hItemsD (by unfold itemDepth; rw [hDataJobs])
            (by unfold contextAt; rw [hDataCtx]) (by unfold contextAt; rw [hDataCtx]) (by unfold contextAt; rw [hDataCtx])
            (by rw [hElemsEq]; exact belowMSet_refl _)
            (fun it hit msg hB => by rw [hDataCap]; exact hNoErr it (hAllEq ▸ hit) msg hB)
            (fun it hit c hB => by
              have hC : contextAt data it.context = contextAt q it.context := by unfold contextAt; rw [hDataCtx]
              rw [hC]; exact hCmds it (hAllEq ▸ hit) c hB)
            (fun j hj => by
              obtain ⟨hJC, hJS⟩ := hJobs j (hDataJobs ▸ hj)
              have hC : ∀ id, contextAt data id = contextAt q id := fun id => by unfold contextAt; rw [hDataCtx]
              exact ⟨fun v hv => by rw [hC]; exact hJC v hv,
                fun b hb => ⟨(hJS b hb).1, fun it hit hId => by rw [hC, hC]; exact (hJS b hb).2 it (hAllEq ▸ hit) hId⟩⟩)
            hNoSrcD hFin
        refine ⟨data, .wait, out, hDisp ▸ hWEq, hFin, hM, hWfO, hCfgO.trans hDataCfg, hCapO.trans hDataCap,
          hCbO, fun k => (hOpenO k).trans (hOpenD k), hNoErrO, hCmdsO, hJobsO, ?_⟩
        intro _ k hNe
        have hNoAfter : (p.metadata cmd.name).afterHook = false :=
          inp.waitNoAfterHook cmd.name (by change cmdNameStr cmd ∈ _; rw [hName]; simp)
        exact (finish_wait_other_queues hWfD' hParent hItemsD hNoAfter hFin k hNe).trans (by unfold items; rw [hDataQ])
      | normal | error =>
        have hResSub : ∀ wid ∈ res.resumed, ∃ ch, get q.channels name = some ch ∧ wid ∈ ch.waiters ++ ch.lockers := by
          have hAux : ∀ (op0 : WaitOp) (wid : Nat),
              wid ∈ (channelStep op0 name (get q.channels name) prep.parent.id (commandLine || prep.client.isSome)).resumed →
              ∃ ch, get q.channels name = some ch ∧ wid ∈ ch.waiters ++ ch.lockers := by
            intro op0 wid hW
            unfold channelStep at hW
            cases hCh : get q.channels name with
            | none =>
              rw [hCh] at hW
              cases op0 with
              | wait => dsimp only at hW; split at hW; simp at hW; split at hW <;> simp at hW
              | signal => dsimp only at hW; split at hW <;> simp at hW
              | lock => dsimp only at hW; split at hW; simp at hW; split at hW <;> simp at hW
              | unlock => dsimp only at hW; split at hW; simp at hW; simp at hW
            | some ch =>
              rw [hCh] at hW
              refine ⟨ch, rfl, ?_⟩
              cases op0 with
              | wait => dsimp only at hW; split at hW; simp at hW; split at hW <;> simp at hW
              | signal =>
                dsimp only at hW
                split at hW
                · simp at hW
                · exact List.mem_append_left _ hW
              | lock => dsimp only at hW; split at hW; simp at hW; split at hW <;> simp at hW
              | unlock =>
                dsimp only at hW
                split at hW
                · simp at hW
                · cases hLk : ch.lockers with
                  | nil => simp [hLk] at hW
                  | cons l ls =>
                    simp [hLk] at hW
                    subst hW
                    exact List.mem_append_right _ (by simp)
          exact hAux op
        have hWait : ∀ wid ∈ res.resumed, ∀ it, itemAt q wid = some it → PendingWait none it := by
          intro wid hIn it hAt
          obtain ⟨ch, hCh, hMem⟩ := hResSub wid hIn
          obtain ⟨x, hAx, hPx⟩ := wf.waiters name ch hCh wid hMem
          rw [hAx] at hAt; cases Option.some.inj hAt; exact Or.inl hPx
        have hWfD' : data.WellFormedWith none surplus := by simpa [hDisp] using hWfD
        have hMsgSymm : StructSame data q1 :=
          ⟨⟨hMsgS.1.queues.symm, hMsgS.1.jobs.symm, hMsgS.1.channels.symm, hMsgS.1.depth.symm, hMsgS.1.eventWaiters.symm⟩,
            hMsgS.1.contexts.symm, hMsgS.1.nextId.symm, hMsgS.1.cfgFinished.symm⟩
        have hWf1' : q1.WellFormedWith none surplus := hWfD'.of_structSame hMsgSymm
        have hQ1F := foldl_changePhase_fields res.resumed (setChannel q name res.channel)
        have hQ1Q : q1.queues = (continueItems q res.resumed).queues :=
          foldl_changePhase_queues_congr res.resumed (setChannel q name res.channel) q rfl
        have hSB1 : StepBelow (surplus := surplus) p hooks calls M rank none bound q q1 :=
          stepBelow_of_continueItems ((wellFormedWith_none_iff q).mpr wf) hWf1' cb res.resumed
            hQ1Q hQ1F.2.1 hQ1F.1 hQ1F.2.2.1 hQ1F.2.2.2.1 hQ1F.2.2.2.2 hWait (elemLt_cont_active ..)
        have hSB2 : StepBelow (surplus := surplus) p hooks calls M rank none bound q1 data :=
          stepBelow_of_structSame hWf1' hSB1.cb hMsgS.1 hMsgS.2
        have hSB := stepBelow_trans ((wellFormedWith_none_iff q).mpr wf) cb hSB1 hSB2
        obtain ⟨out, hFin⟩ := finish_ok_of_total inp.hooksWellTyped inp.expandTotal inp.eventFilterTotal hSt data key prep (p.metadata cmd.name) res.disposition
        have hDispFin : finish p st data key prep (p.metadata cmd.name) _ = .ok out := hDisp ▸ hFin
        have hSB' : StepBelow (surplus := surplus) p hooks calls M rank (if (res.disposition == .wait) then some prep.parent.id else none) bound q data := by
          simpa [hDisp] using hSB
        obtain ⟨hM, hWfO, hCfgO, hCapO, hCbO, hOpenO, hNoErrO, hCmdsO, hJobsO⟩ :=
          finish_of_stepBelow wf cb hRankLt hSt inp.hookBodies hParent hCmd hItems hFresh hBody hNoErr hCmds hJobs
            hSB' hHdD hFin
        refine ⟨data, res.disposition, out, hWEq, hFin, hM, hWfO, hCfgO, hCapO, hCbO, hOpenO, hNoErrO, hCmdsO, hJobsO, ?_⟩
        intro hW
        have hWfDN : data.WellFormed surplus := (wellFormedWith_none_iff data).mp hWfD'
        cases hID : items data key with
        | nil => simp [hID] at hHdD
        | cons h1 tl1 =>
          rw [hID, List.head?_cons, Option.some.injEq] at hHdD; subst h1
          have hF0 := finish_nonWait_no_item hWfDN hParent hID hFresh hBody (by rw [hDisp]; decide) hFin
          rw [hF0] at hW; cases hW

theorem explicitHook_step {StateOk : State → Prop} {p : Params} {tree : SourceTree} {hooks : List Bytes}
    {calls : Bytes → Bytes → Prop} {M : Nat} {rank : Bytes → Nat}
    (inp : TermInputs StateOk p tree hooks calls)
    (hRankLt : ∀ h ∈ hooks, rank h < hooks.length)
    (hRankDec : ∀ a ∈ hooks, ∀ b ∈ hooks, calls a b → rank b < rank a)
    {st : State} (hSt : StateOk st) {q : QueueData} {key : Option Nat} {prep : Prepared}
    {head : Item} {tail : List Item} {cmd : Command}
    (wf : q.WellFormed surplus) (cb : CtxBound q)
    (hParent : prep.parent = head) (hCmd : prep.command = cmd) (hName : cmdNameStr cmd = "set-hook")
    (hFlag : (cmd.has 'E' || (!cmd.has 'B' && cmd.has 'R')) = true)
    (hItems : items q key = head :: tail) (hFresh : head.phase = .fresh) (hBody : head.body = .command cmd)
    (hNoErr : NoClientlessParseError q)
    (hCmds : ∀ it ∈ q.allItems, ∀ c, it.body = .command c → CmdInGraph p hooks calls (contextAt q it.context) c)
    (hJobs : ∀ j ∈ q.jobs, JobOk p hooks calls q j) :
    ∃ data disp out, explicitHook p st q prep = .ok (data, disp) ∧
      finish p st data key prep (p.metadata cmd.name) disp = .ok out ∧
      MSetLt ElemLt (queueElems M (ctxRankOf hooks rank) out) (queueElems M (ctxRankOf hooks rank) q) ∧
      out.WellFormed surplus ∧ out.cfgFinished = q.cfgFinished ∧ out.capture = q.capture ∧
      CtxBound out ∧ (∀ k, out.openSources k = q.openSources k) ∧
      NoClientlessParseError out ∧
      (∀ it ∈ out.allItems, ∀ c, it.body = .command c → CmdInGraph p hooks calls (contextAt out it.context) c) ∧
      (∀ j ∈ out.jobs, JobOk p hooks calls out j) ∧
      ((itemAt out head.id).any (·.phase == .waiting) = true → ∀ k, k ≠ key → items out k = items q k) := by
  let bound := ElemKey.active (globalTierOf (contextAt q head.context)) (M - itemDepth q.jobs head tail) 1
    (ctxRankOf hooks rank (contextAt q head.context)) (cmdBlockDepth cmd) 1
  have hHdIn : head ∈ q.allItems := by
    unfold items at hItems
    cases hG : get q.queues key with
    | none => simp [hG] at hItems
    | some xs =>
      simp only [hG, Option.getD_some] at hItems
      exact List.mem_flatMap.mpr ⟨(key, xs), (get_eq_some_iff_mem q.queues wf.queueKeys key xs).mp hG, by rw [hItems]; simp⟩
  have hFailCase : ∀ (msg : Bytes),
      let data := (hookFailure st q prep msg).1
      ∃ out, finish p st data key prep (p.metadata cmd.name) .error = .ok out ∧
        MSetLt ElemLt (queueElems M (ctxRankOf hooks rank) out) (queueElems M (ctxRankOf hooks rank) q) ∧
        out.WellFormed surplus ∧ out.cfgFinished = q.cfgFinished ∧ out.capture = q.capture ∧
        CtxBound out ∧ (∀ k, out.openSources k = q.openSources k) ∧
        NoClientlessParseError out ∧
        (∀ it ∈ out.allItems, ∀ c, it.body = .command c → CmdInGraph p hooks calls (contextAt out it.context) c) ∧
        (∀ j ∈ out.jobs, JobOk p hooks calls out j) ∧
        ((itemAt out head.id).any (·.phase == .waiting) = true → ∀ k, k ≠ key → items out k = items q k) := by
    intro msg
    let data := (hookFailure st q prep msg).1
    have hS := error_structSame st q prep.client (some prep.command) msg
    have hSB := stepBelow_of_structSame (p := p) (hooks := hooks) (calls := calls)
      (M := M) (rank := rank) (bound := bound) ((wellFormedWith_none_iff q).mpr wf) cb hS (error_capture st q _ _ _)
    obtain ⟨out, hFin⟩ := finish_ok_of_total inp.hooksWellTyped inp.expandTotal inp.eventFilterTotal hSt data key prep (p.metadata cmd.name) .error
    obtain ⟨hM, hWfO, hCfgO, hCapO, hCbO, hOpenO, hNoErrO, hCmdsO, hJobsO⟩ :=
      finish_of_stepBelow (result := .error) wf cb hRankLt hSt inp.hookBodies hParent hCmd hItems hFresh hBody hNoErr hCmds hJobs
        hSB (by rw [items, hS.queues]; unfold items at hItems; rw [hItems]; rfl) hFin
    refine ⟨out, hFin, hM, hWfO, hCfgO, hCapO, hCbO, hOpenO, hNoErrO, hCmdsO, hJobsO, ?_⟩
    intro hW
    have hWfD : data.WellFormed surplus := (wellFormedWith_none_iff data).mp hSB.wf
    have hItemsD : items data key = head :: tail := by unfold data hookFailure items; rw [hS.queues]; exact hItems
    have hF0 := finish_nonWait_no_item hWfD hParent hItemsD hFresh hBody (by decide) hFin
    rw [hF0] at hW; cases hW
  by_cases hEmpty : cmd.args.isEmpty = true
  · obtain ⟨out, hFin, rest⟩ := hFailCase (bytes "missing argument")
    refine ⟨_, .error, out, ?_, hFin, rest⟩
    unfold explicitHook; rw [hCmd]; simp only [hEmpty, ↓reduceIte, Pure.pure, Except.pure]; rfl
  · by_cases hTooMany : (cmd.has 'E' && (cmd.args.length != 1)) = true
    · obtain ⟨out, hFin, rest⟩ := hFailCase (bytes "too many arguments")
      refine ⟨_, .error, out, ?_, hFin, rest⟩
      unfold explicitHook; rw [hCmd]; simp only [hEmpty, Bool.false_eq_true, ↓reduceIte, hTooMany, Pure.pure, Except.pure]; rfl
    · obtain ⟨evName, hExp⟩ := expand_ok_of_total inp.expandTotal st q prep (valueText (cmd.args.headD (.text []))) []
      by_cases hE : cmd.has 'E' = true
      · by_cases hNotUser : (!Options.isUser evName) = true
        · obtain ⟨out, hFin, rest⟩ := hFailCase (bytes "event name must start with @")
          refine ⟨_, .error, out, ?_, hFin, rest⟩
          unfold explicitHook; rw [hCmd]
          simp only [hEmpty, hTooMany, Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind, hExp, Pure.pure, Except.pure]
          simp only [hE, hNotUser, ↓reduceIte]; rfl
        · let payload : Hooks.Payload := ⟨evName, prep.target,
            Hooks.clientFields st prep.client ++ Hooks.targetFields st prep.target, some st⟩
          have hIsUser : Options.isUser evName = true := by
            cases hU : Options.isUser evName <;> simp_all
          obtain ⟨data, hEnq⟩ := enqueueEvent_ok_of_total inp.hooksWellTyped inp.expandTotal inp.eventFilterTotal st q payload (!eventHooksSuppressed p q prep.parent) (Or.inl hIsUser) hSt
          have hExEq : explicitHook p st q prep = .ok (data, .normal) := by
            unfold explicitHook; rw [hCmd]
            simp only [hEmpty, hTooMany, Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind, hExp, Pure.pure, Except.pure]
            simp only [hE, hNotUser, Bool.false_eq_true, ↓reduceIte, hEnq, payload]
          have hTier0Lt : !eventHooksSuppressed p q prep.parent = true → ∀ r d, ElemLt (.active 0 M 1 r d 1) bound := by
            intro hNotSup r d
            unfold eventHooksSuppressed at hNotSup
            have hGT : globalTierOf (contextAt q head.context) = 1 := by
              unfold globalTierOf
              rw [hParent] at hNotSup
              cases h1 : (contextAt q head.context).noHooks <;>
                cases h2 : (contextAt q head.context).globalHook <;> simp_all
            dsimp only [bound]; rw [hGT]
            exact elemLt_active_gt (by omega : 0 < 1) M _ 1 1 r _ d _ 1 1
          have hSB := stepBelow_enqueueEvent (M := M) (hooks := hooks) (rank := rank) (bound := bound)
            ((wellFormedWith_none_iff q).mpr wf) cb hSt inp.hookBodies (elemLt_cont_active ..) (elemLt_callback_active ..) hTier0Lt hEnq
          obtain ⟨_, _, hHdD, _⟩ := explicitHook_wf wf p st prep (by rw [hItems]; rfl) hFresh (data, .normal) hExEq
          obtain ⟨out, hFin⟩ := finish_ok_of_total inp.hooksWellTyped inp.expandTotal inp.eventFilterTotal hSt data key prep (p.metadata cmd.name) .normal
          obtain ⟨hM, hWfO, hCfgO, hCapO, hCbO, hOpenO, hNoErrO, hCmdsO, hJobsO⟩ :=
            finish_of_stepBelow (result := .normal) wf cb hRankLt hSt inp.hookBodies hParent hCmd hItems hFresh hBody hNoErr hCmds hJobs
              hSB hHdD hFin
          refine ⟨data, .normal, out, hExEq, hFin, hM, hWfO, hCfgO, hCapO, hCbO, hOpenO, hNoErrO, hCmdsO, hJobsO, ?_⟩
          intro hW
          have hWfDN : data.WellFormed surplus := (wellFormedWith_none_iff data).mp hSB.wf
          cases hID : items data key with
          | nil => simp [hID] at hHdD
          | cons h1 tl1 =>
            rw [hID, List.head?_cons, Option.some.injEq] at hHdD; subst h1
            have hF0 := finish_nonWait_no_item hWfDN hParent hID hFresh hBody (by decide) hFin
            rw [hF0] at hW; cases hW
      · have hEF : cmd.has 'E' = false := by cases h : cmd.has 'E' <;> simp_all
        simp only [hEF, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true'] at hFlag
        obtain ⟨hBF, hRT⟩ := hFlag
        let anchor : Item := { prep.parent with client := prep.client }
        have hCall : (hookOption st (validCurrent (toFind p.given st) (Hooks.recover p.given st prep.target)) evName).isSome = true →
            evName ∈ hooks ∧ ∀ a, get (contextAt q anchor.context).formats (bytes "hook") = some a → a ∈ hooks → calls a evName := by
          intro hOpt
          have hFlat := (hCmds head hHdIn cmd hBody).1.2 st q prep evName hName hEF hBF hRT hCmd hExp hOpt
          simpa [anchor, hParent] using hFlat
        obtain ⟨data, hEnq⟩ := enqueueHook_ok_of_total inp.hooksWellTyped hSt q evName prep.target (Hooks.field "hook" evName) (some anchor)
          (fun hOpt => Or.inl (hCall hOpt).1)
        have hExEq : explicitHook p st q prep = .ok (data, .normal) := by
          unfold explicitHook; rw [hCmd]
          simp only [hEmpty, hTooMany, Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind, hExp, Pure.pure, Except.pure]
          simp only [hE, Bool.false_eq_true, ↓reduceIte, hEnq, anchor]
        have hGet : get q.queues key = some (head :: tail) := by
          unfold items at hItems
          cases hG : get q.queues key with
          | none => simp [hG] at hItems
          | some xs => simp only [hG, Option.getD_some] at hItems; rw [hItems]
        have hSuf : suffixAfterItem q.queues anchor.id = tail := by
          have hIdA : anchor.id = head.id := by simp [anchor, hParent]
          rw [hIdA]
          exact suffixAfterItem_of_mem ((wellFormedWith_none_iff q).mpr wf)
            ((get_eq_some_iff_mem q.queues wf.queueKeys key _).mp hGet) (pre := []) rfl
        have hNoSrc : sourceJobsCovering q.jobs (tail.map Item.id) = 0 := by
          apply sourceJobsCovering_eq_zero
          intro j hj b hw hm
          obtain ⟨x, hx, hxt⟩ := List.mem_map.mp hm
          exact no_sourceJob_in_ready_queue wf (by rw [hItems]; rfl) (by rw [hFresh]; decide) j hj b hw x (by rw [hItems]; exact List.mem_cons_of_mem head hx) hxt
        have hNoSrcAll : sourceJobsCovering q.jobs ((head :: tail).map Item.id) = 0 := by
          apply sourceJobsCovering_eq_zero
          intro j hj b hw hm
          obtain ⟨x, hx, hxt⟩ := List.mem_map.mp hm
          exact no_sourceJob_in_ready_queue wf (by rw [hItems]; rfl) (by rw [hFresh]; decide) j hj b hw x (by rw [hItems]; exact hx) hxt
        have hDepthEq : sourceCbsBehind (suffixAfterItem q.queues anchor.id) +
            sourceJobsCovering q.jobs ((suffixAfterItem q.queues anchor.id).map Item.id) = itemDepth q.jobs head tail := by
          rw [hSuf, hNoSrc]; unfold itemDepth; rw [hNoSrcAll]
        have hBoundLt : ∀ child : Context, child.noHooks = true → child.globalHook = (contextAt q anchor.context).globalHook →
            ctxRankOf hooks rank child < ctxRankOf hooks rank (contextAt q anchor.context) →
            ∀ c, ElemLt (.active (globalTierOf child)
              (M - (sourceCbsBehind (suffixAfterItem q.queues anchor.id) +
                sourceJobsCovering q.jobs ((suffixAfterItem q.queues anchor.id).map Item.id)))
              1 (ctxRankOf hooks rank child) (cmdBlockDepth c) 1) bound := by
          intro child hCNH hCGH hRankDrop c
          rw [hDepthEq]
          have hCtxA : anchor.context = head.context := by simp [anchor, hParent]
          rw [hCtxA] at hCGH hRankDrop
          dsimp only [bound]
          cases hPGH : (contextAt q head.context).globalHook with
          | false =>
            have hGT1 : globalTierOf child = 1 := by unfold globalTierOf; rw [hCGH, hPGH]; simp
            have hGT2 : globalTierOf (contextAt q head.context) = 1 := by unfold globalTierOf; rw [hPGH]; simp
            rw [hGT1, hGT2]
            exact elemLt_active_rank hRankDrop 1 _ 1 _ _ 1 1
          | true =>
            have hGT1 : globalTierOf child = 0 := by unfold globalTierOf; rw [hCNH, hCGH, hPGH]; rfl
            cases hPNH : (contextAt q head.context).noHooks with
            | false =>
              have hGT2 : globalTierOf (contextAt q head.context) = 1 := by unfold globalTierOf; rw [hPNH]; rfl
              rw [hGT1, hGT2]
              exact elemLt_active_gt (by omega : 0 < 1) _ _ 1 1 _ _ _ _ 1 1
            | true =>
              have hGT2 : globalTierOf (contextAt q head.context) = 0 := by unfold globalTierOf; rw [hPNH, hPGH]; rfl
              rw [hGT1, hGT2]
              exact elemLt_active_rank hRankDrop 0 _ 1 _ _ 1 1
        have hSB := stepBelow_enqueueHook_explicitR (M := M) (hooks := hooks) (rank := rank) (bound := bound)
          ((wellFormedWith_none_iff q).mpr wf) cb hRankLt hRankDec hSt inp.hookBodies (get_field_hook_aux evName)
          (elemLt_callback_active ..) hCall hBoundLt hEnq
        obtain ⟨_, _, hHdD, _⟩ := explicitHook_wf wf p st prep (by rw [hItems]; rfl) hFresh (data, .normal) hExEq
        obtain ⟨out, hFin⟩ := finish_ok_of_total inp.hooksWellTyped inp.expandTotal inp.eventFilterTotal hSt data key prep (p.metadata cmd.name) .normal
        obtain ⟨hM, hWfO, hCfgO, hCapO, hCbO, hOpenO, hNoErrO, hCmdsO, hJobsO⟩ :=
          finish_of_stepBelow (result := .normal) wf cb hRankLt hSt inp.hookBodies hParent hCmd hItems hFresh hBody hNoErr hCmds hJobs
            hSB hHdD hFin
        refine ⟨data, .normal, out, hExEq, hFin, hM, hWfO, hCfgO, hCapO, hCbO, hOpenO, hNoErrO, hCmdsO, hJobsO, ?_⟩
        intro hW
        have hWfDN : data.WellFormed surplus := (wellFormedWith_none_iff data).mp hSB.wf
        cases hID : items data key with
        | nil => simp [hID] at hHdD
        | cons h1 tl1 =>
          rw [hID, List.head?_cons, Option.some.injEq] at hHdD; subst h1
          have hF0 := finish_nonWait_no_item hWfDN hParent hID hFresh hBody (by decide) hFin
          rw [hF0] at hW; cases hW

theorem showMonitors_step {StateOk : State → Prop} {p : Params} {tree : SourceTree} {hooks : List Bytes}
    {calls : Bytes → Bytes → Prop} {M : Nat} {rank : Bytes → Nat}
    (inp : TermInputs StateOk p tree hooks calls)
    (hRankLt : ∀ h ∈ hooks, rank h < hooks.length)
    {st : State} (hSt : StateOk st) {q : QueueData} {key : Option Nat} {prep : Prepared}
    {head : Item} {tail : List Item} {cmd : Command}
    (wf : q.WellFormed surplus) (cb : CtxBound q)
    (hParent : prep.parent = head) (hCmd : prep.command = cmd)
    (hItems : items q key = head :: tail) (hFresh : head.phase = .fresh) (hBody : head.body = .command cmd)
    (hNoErr : NoClientlessParseError q)
    (hCmds : ∀ it ∈ q.allItems, ∀ c, it.body = .command c → CmdInGraph p hooks calls (contextAt q it.context) c)
    (hJobs : ∀ j ∈ q.jobs, JobOk p hooks calls q j) :
    ∃ data disp out, showMonitors p st q prep = .ok (data, disp) ∧
      finish p st data key prep (p.metadata cmd.name) disp = .ok out ∧
      MSetLt ElemLt (queueElems M (ctxRankOf hooks rank) out) (queueElems M (ctxRankOf hooks rank) q) ∧
      out.WellFormed surplus ∧ out.cfgFinished = q.cfgFinished ∧ out.capture = q.capture ∧
      CtxBound out ∧ (∀ k, out.openSources k = q.openSources k) ∧
      NoClientlessParseError out ∧
      (∀ it ∈ out.allItems, ∀ c, it.body = .command c → CmdInGraph p hooks calls (contextAt out it.context) c) ∧
      (∀ j ∈ out.jobs, JobOk p hooks calls out j) ∧
      ((itemAt out head.id).any (·.phase == .waiting) = true → ∀ k, k ≠ key → items out k = items q k) := by
  let bound := ElemKey.active (globalTierOf (contextAt q head.context)) (M - itemDepth q.jobs head tail) 1
    (ctxRankOf hooks rank (contextAt q head.context)) (cmdBlockDepth cmd) 1
  have hFinishSame : ∀ (data : QueueData) (disp : Disposition),
      disp ≠ .wait → StructSame q data → data.capture = q.capture →
      ∃ out, finish p st data key prep (p.metadata cmd.name) disp = .ok out ∧
        MSetLt ElemLt (queueElems M (ctxRankOf hooks rank) out) (queueElems M (ctxRankOf hooks rank) q) ∧
        out.WellFormed surplus ∧ out.cfgFinished = q.cfgFinished ∧ out.capture = q.capture ∧
        CtxBound out ∧ (∀ k, out.openSources k = q.openSources k) ∧
        NoClientlessParseError out ∧
        (∀ it ∈ out.allItems, ∀ c, it.body = .command c → CmdInGraph p hooks calls (contextAt out it.context) c) ∧
        (∀ j ∈ out.jobs, JobOk p hooks calls out j) ∧
        ((itemAt out head.id).any (·.phase == .waiting) = true → ∀ k, k ≠ key → items out k = items q k) := by
    intro data disp hNW hS hCap
    have hNotWB : (disp == .wait) = false := by cases disp <;> simp_all
    have hSB0 := stepBelow_of_structSame (p := p) (hooks := hooks) (calls := calls)
      (M := M) (rank := rank) (bound := bound) ((wellFormedWith_none_iff q).mpr wf) cb hS hCap
    have hSB : StepBelow (surplus := surplus) p hooks calls M rank (if disp == .wait then some prep.parent.id else none) bound q data := by
      simpa [hNotWB] using hSB0
    obtain ⟨out, hFin⟩ := finish_ok_of_total inp.hooksWellTyped inp.expandTotal inp.eventFilterTotal hSt data key prep (p.metadata cmd.name) disp
    obtain ⟨hM, hWfO, hCfgO, hCapO, hCbO, hOpenO, hNoErrO, hCmdsO, hJobsO⟩ :=
      finish_of_stepBelow wf cb hRankLt hSt inp.hookBodies hParent hCmd hItems hFresh hBody hNoErr hCmds hJobs
        hSB (by rw [items, hS.queues]; unfold items at hItems; rw [hItems]; rfl) hFin
    refine ⟨out, hFin, hM, hWfO, hCfgO, hCapO, hCbO, hOpenO, hNoErrO, hCmdsO, hJobsO, ?_⟩
    intro hW
    have hWfD : data.WellFormed surplus := (wellFormedWith_none_iff data).mp hSB0.wf
    have hItemsD : items data key = head :: tail := by rw [items, hS.queues]; exact hItems
    have hF0 := finish_nonWait_no_item hWfD hParent hItemsD hFresh hBody hNW hFin
    rw [hF0] at hW; cases hW
  have hNamOk : ∃ named, prep.command.args.head?.mapM (expand p st q prep ∘ valueText) = .ok named := by
    cases hH : prep.command.args.head? with
    | none => exact ⟨none, rfl⟩
    | some arg =>
      obtain ⟨v, hv⟩ := expand_ok_of_total inp.expandTotal st q prep (valueText arg) []
      exact ⟨some v, by simp [Option.mapM, hv, Functor.map, Except.map]⟩
  obtain ⟨named, hNam⟩ := hNamOk
  let resolved : Except Bytes (Options.Node × Option Bytes) := do
    match named with
    | none => return (← monitorScope prep none, none)
    | some argument =>
      let (name, _) ← (Options.options_match Options.catalog argument).mapError fun
        | .ambiguous => bytes "ambiguous option: " ++ argument
        | _ => bytes "invalid option: " ++ argument
      return (← monitorScope prep (some name), some name)
  cases hRes : resolved with
  | error message =>
    obtain ⟨out, hFin, rest⟩ := hFinishSame (hookFailure st q prep message).1 .error (by decide)
      (error_structSame st q prep.client (some prep.command) message) (error_capture st q _ _ message)
    refine ⟨_, .error, out, ?_, hFin, rest⟩
    unfold showMonitors; simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, hNam]
    change (match resolved with | Except.error m => Except.ok (hookFailure st q prep m) | Except.ok (o, n) => _) = _
    rw [hRes]; unfold hookFailure; rfl
  | ok pair =>
    obtain ⟨owner, name⟩ := pair
    by_cases hInvalid : name.any (fun n => Options.isUser n &&
        (Options.options_get_only Options.catalog st.options owner n).isNone) = true
    · obtain ⟨out, hFin, rest⟩ := hFinishSame (hookFailure st q prep (bytes "invalid option: " ++ named.getD [])).1 .error (by decide)
        (error_structSame st q prep.client (some prep.command) _) (error_capture st q _ _ _)
      refine ⟨_, .error, out, ?_, hFin, rest⟩
      unfold showMonitors; simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, hNam]
      change (match resolved with | Except.error m => Except.ok (hookFailure st q prep m) | Except.ok (o, n) => if n.any (fun n => Options.isUser n && (Options.options_get_only Options.catalog st.options o n).isNone) then Except.ok (hookFailure st q prep (bytes "invalid option: " ++ named.getD [])) else _) = _
      rw [hRes]; simp only [hInvalid, ↓reduceIte]; unfold hookFailure; rfl
    · let selected := q.hookMonitors.filter (fun m => m.owner == owner && name.all (· == m.spec.name) && monitorLive st m)
      let sort := selected.mergeSort (fun a b => compare a.spec.name b.spec.name != .gt)
      obtain ⟨lines, hLines⟩ := mapM_ok_of_total
        (fun monitor => match prep.command.flag 'F' with
          | none => Except.ok (monitorOptionValue monitor)
          | some template => expand p st q prep template (monitorFields monitor))
        sort (fun monitor _ => by
          cases hF : prep.command.flag 'F' with
          | none => exact ⟨_, rfl⟩
          | some template => exact expand_ok_of_total inp.expandTotal st q prep template (monitorFields monitor))
      let data := lines.foldl (fun q line => print st q prep.client line) q
      have hS := foldl_structSame lines (fun d line => print st d prep.client line) q
        (fun d line => print_structSame st d prep.client line)
      have hCap : data.capture = q.capture := by
        have hAux : ∀ (ls : List Bytes) (d : QueueData),
            (ls.foldl (fun d line => print st d prep.client line) d).capture = d.capture := by
          intro ls
          induction ls with
          | nil => intro d; rfl
          | cons l lr ih => intro d; simp only [List.foldl_cons, ih, print_capture]
        exact hAux lines q
      obtain ⟨out, hFin, rest⟩ := hFinishSame data .normal (by decide) hS hCap
      refine ⟨data, .normal, out, ?_, hFin, rest⟩
      unfold showMonitors; simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, hNam]
      change (match resolved with | Except.error m => Except.ok (hookFailure st q prep m) | Except.ok (o, n) => if n.any (fun n => Options.isUser n && (Options.options_get_only Options.catalog st.options o n).isNone) then Except.ok (hookFailure st q prep (bytes "invalid option: " ++ named.getD [])) else _) = _
      rw [hRes]; simp only [hInvalid, Bool.false_eq_true, ↓reduceIte]
      change (sort.mapM (fun monitor => match prep.command.flag 'F' with | none => Except.ok (monitorOptionValue monitor) | some template => expand p st q prep template (monitorFields monitor))).bind (fun ls => Except.ok (ls.foldl (fun q line => print st q prep.client line) q, Disposition.normal)) = _
      rw [hLines]; rfl

theorem runDelegated_step {StateOk : State → Prop} {p : Params} {tree : SourceTree} {hooks : List Bytes}
    {calls : Bytes → Bytes → Prop} {M : Nat} {rank : Bytes → Nat} {maxClients : Nat}
    (inp : TermInputs StateOk p tree hooks calls)
    (hRankLt : ∀ h ∈ hooks, rank h < hooks.length)
    {st : State} (hSt : StateOk st) {q : QueueData} (hPend : PendingHooksOk StateOk q)
    {key : Option Nat} {prep : Prepared} {inv : Invocation}
    {head : Item} {tail : List Item} {cmd : Command}
    (wf : q.WellFormed surplus) (cb : CtxBound q)
    (hClientsLe : st.clients.length ≤ maxClients)
    (hParent : prep.parent = head) (hCmd : prep.command = cmd)
    (hItems : items q key = head :: tail) (hFresh : head.phase = .fresh) (hBody : head.body = .command cmd)
    (hNoErr : NoClientlessParseError q)
    (hCmds : ∀ it ∈ q.allItems, ∀ c, it.body = .command c → CmdInGraph p hooks calls (contextAt q it.context) c)
    (hJobs : ∀ j ∈ q.jobs, JobOk p hooks calls q j) :
    ∃ next, runDelegated p st q key prep inv (p.metadata cmd.name) = .ok next ∧
      MSetLt ElemLt (queueElems M (ctxRankOf hooks rank) next.queue) (queueElems M (ctxRankOf hooks rank) q) ∧
      next.queue.WellFormed surplus ∧ next.queue.cfgFinished = q.cfgFinished ∧ next.queue.capture = q.capture ∧
      CtxBound next.queue ∧ StateOk next.state ∧ PendingHooksOk StateOk next.queue ∧
      next.state.clients.length ≤ maxClients ∧
      (∀ k, next.queue.openSources k = q.openSources k) ∧
      NoClientlessParseError next.queue ∧
      (∀ it ∈ next.queue.allItems, ∀ c, it.body = .command c → CmdInGraph p hooks calls (contextAt next.queue it.context) c) ∧
      (∀ j ∈ next.queue.jobs, JobOk p hooks calls next.queue j) ∧
      (itemAt next.queue head.id).any (·.phase == .waiting) = false ∧ next.queue.jobs = q.jobs := by
  let bound := ElemKey.active (globalTierOf (contextAt q head.context)) (M - itemDepth q.jobs head tail) 1
    (ctxRankOf hooks rank (contextAt q head.context)) (cmdBlockDepth cmd) 1
  let md := p.metadata cmd.name
  let input := takeCommandDone p q key
  have hPendIn : PendingHooksOk StateOk input.1 := by
    have hEq : input.1.pendingHooks = q.pendingHooks := by
      dsimp only [input]
      unfold takeCommandDone
      split
      · dsimp only
        cases hL : (items q key).getLast? with
        | none => rfl
        | some it =>
          dsimp only
          cases hB : it.body with
          | command _ => rfl
          | callback cb0 => cases cb0 <;> rfl
      · rfl
    unfold PendingHooksOk; rw [hEq]; exact hPend
  obtain ⟨step, data0, hDel, hStOk, hClLe, hCap0, hStepSt, hPend0, noSplitWait⟩ := inp.delegateTotal st hSt input.1 prep inv hPendIn
  have hDelSafe : StructSame input.1 data0 := by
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
      obtain ⟨hW, hC, hN, hCfg⟩ := inp.safe exec hEq st _ prep inv step data0 hDel
      exact ⟨hW, hC, hN, hCfg⟩
  let data := input.2.elim data0 (fun item => setItems data0 key (items data0 key ++ [item]))
  have hRestored : StructSame q data ∧ data.capture = q.capture := by
    unfold input takeCommandDone at hDelSafe hCap0
    unfold data input takeCommandDone
    by_cases hMode : (p.literalCaller && key.isNone && p.execQueued.isSome) = true
    · simp only [hMode, ↓reduceIte] at hDelSafe hCap0 ⊢
      cases hLast : (items q key).getLast? with
      | none => simp only [hLast] at hDelSafe hCap0 ⊢; exact ⟨hDelSafe, hCap0⟩
      | some lastIt =>
        simp only [hLast] at hDelSafe hCap0 ⊢
        cases hLB : lastIt.body with
        | command _ => simp only [hLB] at hDelSafe hCap0 ⊢; exact ⟨hDelSafe, hCap0⟩
        | callback cb0 =>
          cases cb0 with
          | commandDone =>
            simp only [hLB, Option.elim] at hDelSafe hCap0 ⊢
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
            have hQ1 : items data0 key = (items q key).dropLast := by
              simp [items, hDelSafe.queues, setItems, get_put_same]
            have hQ2 : (setItems data0 key (items data0 key ++ [lastIt])).queues = q.queues := by
              simp [setItems, hDelSafe.queues, hQ1, hRejoin, put_put_same, put_get_same _ _ _ hGet]
            exact ⟨⟨⟨hQ2, hDelSafe.jobs, hDelSafe.channels, hDelSafe.depth, hDelSafe.eventWaiters⟩,
              hDelSafe.contexts, hDelSafe.nextId, hDelSafe.cfgFinished⟩, hCap0⟩
          | _ => simp only [hLB] at hDelSafe hCap0 ⊢; exact ⟨hDelSafe, hCap0⟩
    · simp only [hMode, Bool.false_eq_true, ↓reduceIte] at hDelSafe hCap0 ⊢
      exact ⟨hDelSafe, hCap0⟩
  have hSB0 := stepBelow_of_structSame (p := p) (hooks := hooks) (calls := calls)
    (M := M) (rank := rank) (bound := bound) ((wellFormedWith_none_iff q).mpr wf) cb hRestored.1 hRestored.2
  have hHdIn0 : head ∈ q.allItems := by
    unfold items at hItems
    cases hG : get q.queues key with
    | none => simp [hG] at hItems
    | some xs =>
      simp only [hG, Option.getD_some] at hItems
      exact List.mem_flatMap.mpr ⟨(key, xs), (get_eq_some_iff_mem q.queues wf.queueKeys key xs).mp hG, by rw [hItems]; simp⟩
  let recQ := recordStep data st prep step
  have hDataP : data.pendingHooks = data0.pendingHooks := by
    dsimp only [data]; cases input.2 <;> rfl
  have hPendRec : PendingHooksOk StateOk recQ := by
    unfold PendingHooksOk
    rw [recordStep_pendingHooks, hDataP]
    exact hPend0
  have hLifeStep : p.literalCaller = true → recQ.pendingHooks = none → ∀ inv0, ∀ cmd ∈ prep.command.parsed.toList,
      ∀ occ ∈ (Events.lifecycleEvents p.given st inv0 cmd step).getD [], StateOk occ.1 := by
    intro hLit hPH
    rw [recordStep_pendingHooks, hDataP] at hPH
    exact inp.lifecycleStateOk hLit st hSt input.1 prep inv step data0 hPendIn hDel hPH
  have hSBRec := stepBelow_recordStep (p := p) (hooks := hooks) (calls := calls)
    (M := M) (rank := rank) (bound := bound) hSB0.wf hSB0.cb st prep step (by rw [hParent, hRestored.1.nextId]; exact cb.items head hHdIn0)
  have hSB1 := stepBelow_trans ((wellFormedWith_none_iff q).mpr wf) cb hSB0 hSBRec
  obtain ⟨d1, hDelEv⟩ := delegatedEvents_ok_of_total inp.hooksWellTyped inp.expandTotal inp.eventFilterTotal hSt recQ prep step hStepSt hPendRec hLifeStep
  have hPendD1 : PendingHooksOk StateOk d1 := by
    rcases delegatedEvents_pendingHooks hDelEv with hEq | hNone
    · unfold PendingHooksOk; rw [hEq]; exact hPendRec
    · intro ev hEv; rw [hNone] at hEv; cases hEv
  have hTier0Lt : !eventHooksSuppressed p recQ prep.parent = true → ∀ r d, ElemLt (.active 0 M 1 r d 1) bound := by
    intro hNotSup r d
    have hCP := hSB1.cp.2 head.context (cb.items head hHdIn0)
    have hGT : globalTierOf (contextAt q head.context) = 1 := by
      unfold globalTierOf
      unfold eventHooksSuppressed at hNotSup
      dsimp only [recQ] at hNotSup
      simp only [hParent, hCP.1, hCP.2.1] at hNotSup
      cases h1 : (contextAt q head.context).noHooks <;>
        cases h2 : (contextAt q head.context).globalHook <;> simp_all
    dsimp only [bound]; rw [hGT]
    exact elemLt_active_gt (by omega : 0 < 1) M _ 1 1 r _ d _ 1 1
  have hSBDelEv := stepBelow_delegatedEvents (M := M) (hooks := hooks) (rank := rank) (bound := bound)
    hSB1.wf hSB1.cb hSt hStepSt hPendRec hLifeStep inp.hookBodies (elemLt_cont_active ..) (elemLt_callback_active ..) hTier0Lt hDelEv
  have hSB2 := stepBelow_trans ((wellFormedWith_none_iff q).mpr wf) cb hSB1 hSBDelEv
  let automatic := bytes "after-" ++ prep.command.name
  let extra0 := step.events.filter fun name =>
    name != bytes "command-error" && (!md.afterHook || name != automatic)
  let extra := if p.literalCaller then extra0.filter ((bytes "after-").isPrefixOf ·) else extra0
  have hExtraStep : ∀ (names : List Bytes) (d : QueueData),
      StepBelow (surplus := surplus) p hooks calls M rank none bound q d →
      ∃ res, names.foldlM (fun q name => fireCommandHook p step.state q prep name (eventTarget p st prep step name q) prep.client) d = .ok res ∧
        StepBelow (surplus := surplus) p hooks calls M rank none bound q res ∧ res.pendingHooks = d.pendingHooks := by
    intro names
    induction names with
    | nil => intro d hSBd; exact ⟨d, rfl, hSBd, rfl⟩
    | cons nm ns ih =>
      intro d hSBd
      obtain ⟨mid, hFire⟩ := fireCommandHook_ok_of_total inp.hooksWellTyped inp.expandTotal inp.eventFilterTotal
        hStepSt d prep nm (eventTarget p st prep step nm d) prep.client
      have hNoHookB : (contextAt d prep.parent.context).noHooks = false →
          ∀ c, ElemLt (.active 1
            (M - (sourceCbsBehind (suffixAfterItem d.queues prep.parent.id) +
              sourceJobsCovering d.jobs ((suffixAfterItem d.queues prep.parent.id).map Item.id)))
            1 hooks.length (cmdBlockDepth c) 1) bound ∧
            ∀ r < hooks.length, ElemLt (.active 1
              (M - (sourceCbsBehind (suffixAfterItem d.queues prep.parent.id) +
                sourceJobsCovering d.jobs ((suffixAfterItem d.queues prep.parent.id).map Item.id)))
              1 r (cmdBlockDepth c) 1) bound := by
        intro hNH c
        obtain ⟨hdD, hHdD, hIdD, _, _, _, hPhD, _, _, hDepD⟩ := hSBd.headIdPres key head (by rw [hItems]; rfl)
        have hFD : hdD.phase = .fresh := by rcases hPhD hFresh with h | ⟨hP, _⟩; exact h; cases hP
        cases hItemsD : items d key with
        | nil => simp [hItemsD] at hHdD
        | cons h1 tl1 =>
          rw [hItemsD, List.head?_cons, Option.some.injEq] at hHdD; subst h1
          have hGetD : get d.queues key = some (hdD :: tl1) := by
            unfold items at hItemsD
            cases hG : get d.queues key with
            | none => simp [hG] at hItemsD
            | some xs => simp only [hG, Option.getD_some] at hItemsD; rw [hItemsD]
          have hSufD : suffixAfterItem d.queues prep.parent.id = tl1 := by
            rw [hParent, ← hIdD]
            exact suffixAfterItem_of_mem hSBd.wf ((get_eq_some_iff_mem d.queues hSBd.wf.queueKeys key _).mp hGetD) (pre := []) rfl
          have hWfDN : d.WellFormed surplus := (wellFormedWith_none_iff d).mp hSBd.wf
          have hNoSrcD : sourceJobsCovering d.jobs (tl1.map Item.id) = 0 := by
            apply sourceJobsCovering_eq_zero
            intro j hj b hw hm
            obtain ⟨x, hx, hxt⟩ := List.mem_map.mp hm
            exact no_sourceJob_in_ready_queue hWfDN (by rw [hItemsD]; rfl) (by rw [hFD]; decide) j hj b hw x (by rw [hItemsD]; exact List.mem_cons_of_mem hdD hx) hxt
          have hNoSrcAllD : sourceJobsCovering d.jobs ((hdD :: tl1).map Item.id) = 0 := by
            apply sourceJobsCovering_eq_zero
            intro j hj b hw hm
            obtain ⟨x, hx, hxt⟩ := List.mem_map.mp hm
            exact no_sourceJob_in_ready_queue hWfDN (by rw [hItemsD]; rfl) (by rw [hFD]; decide) j hj b hw x (by rw [hItemsD]; exact hx) hxt
          have hDepthEqD : sourceCbsBehind (suffixAfterItem d.queues prep.parent.id) +
              sourceJobsCovering d.jobs ((suffixAfterItem d.queues prep.parent.id).map Item.id) =
              itemDepth q.jobs head tail := by
            rw [hSufD, hNoSrcD]
            have h1 : itemDepth d.jobs hdD tl1 = itemDepth q.jobs head tail := by simpa [hItemsD, hItems] using hDepD
            rw [← h1]; unfold itemDepth; rw [hNoSrcAllD]
          have hCP := hSBd.cp.2 head.context (cb.items head hHdIn0)
          have hNH0 : (contextAt q head.context).noHooks = false := by rw [← hCP.1, ← hParent]; exact hNH
          have hGT : globalTierOf (contextAt q head.context) = 1 := by unfold globalTierOf; rw [hNH0]; rfl
          have hRk : ctxRankOf hooks rank (contextAt q head.context) = hooks.length + 1 := by unfold ctxRankOf; rw [hNH0]; rfl
          rw [hDepthEqD]; dsimp only [bound]; rw [hGT, hRk]
          exact ⟨elemLt_active_rank (Nat.lt_succ_self _) 1 _ 1 _ _ 1 1,
            fun r hr => elemLt_active_rank (Nat.lt_succ_of_lt hr) 1 _ 1 _ _ 1 1⟩
      have hSBF := stepBelow_fireCommandHook (M := M) (hooks := hooks) (rank := rank) (bound := bound)
        hSBd.wf hSBd.cb hRankLt hStepSt inp.hookBodies (elemLt_cont_active ..) (elemLt_callback_active ..) hNoHookB hFire
      obtain ⟨res, hRest, hSBRes, hPendRes⟩ := ih mid (stepBelow_trans ((wellFormedWith_none_iff q).mpr wf) cb hSBd hSBF)
      refine ⟨res, ?_, hSBRes, hPendRes.trans (fireCommandHook_pendingHooks hFire)⟩
      rw [List.foldlM_cons]; simp only [Bind.bind, Except.bind, hFire, hRest]
  obtain ⟨d2, hEx, hSB3, hPendD2⟩ := hExtraStep extra d1 hSB2
  have hHdD2 : (items d2 key).head? = some head := by
    obtain ⟨hd', hHd', hId', hB', hC', hCl', hPh', _, _, _⟩ := hSB3.headIdPres key head (by rw [hItems]; rfl)
    have hF' : hd'.phase = .fresh := by rcases hPh' hFresh with h | ⟨hP, _⟩; exact h; cases hP
    have hEq : hd' = head := by cases hd'; cases head; simp_all
    rw [← hEq]; exact hHd'
  let disp : Disposition := match step.status with | .ok => .normal | _ => .error
  have hDispNW : disp ≠ .wait := by
    dsimp only [disp]; cases step.status <;> intro h <;> cases h
  have hDispEq : (match step.status with | .outside reason => Except.error reason | .ok => Except.ok Disposition.normal | .error => Except.ok Disposition.error) = Except.ok disp := by
    rcases hStOk with hOk | hErr
    · simp [hOk, disp]
    · simp [hErr, disp]
  obtain ⟨d3, hFin⟩ := finish_ok_of_total inp.hooksWellTyped inp.expandTotal inp.eventFilterTotal hStepSt d2 key prep md disp
  have hNotWB : (disp == .wait) = false := by
    dsimp only [disp]; cases step.status <;> rfl
  have hSB3' : StepBelow (surplus := surplus) p hooks calls M rank (if disp == .wait then some prep.parent.id else none) bound q d2 := by
    simpa [hNotWB] using hSB3
  obtain ⟨hM, hWf3, hCfg3, hCap3, hCb3, hOpen3, hNoErr3, hCmds3, hJobs3⟩ :=
    finish_of_stepBelow wf cb hRankLt hStepSt inp.hookBodies hParent hCmd hItems hFresh hBody hNoErr hCmds hJobs
      hSB3' hHdD2 hFin
  have hNoWait3 : (itemAt d3 head.id).any (·.phase == .waiting) = false := by
    have hWfD2 : d2.WellFormed surplus := (wellFormedWith_none_iff d2).mp hSB3.wf
    cases hID2 : items d2 key with
    | nil => simp [hID2] at hHdD2
    | cons h1 tl1 =>
      rw [hID2, List.head?_cons, Option.some.injEq] at hHdD2; subst h1
      exact finish_nonWait_no_item hWfD2 hParent hID2 hFresh hBody hDispNW hFin
  let d4 := if d3.capture && (clientAt step.state prep.parent.client).isNone then
    guard p st d3 prep.parent.client (if disp == .error then "error" else "end")
      (contextAt d3 prep.parent.context).control else d3
  let d5 := if d4.pendingNotices.isEmpty then d4
    else { d4 with notices := d4.notices ++ d4.pendingNotices, pendingNotices := [] }
  let finalQ := if !p.literalCaller then d3 else d5
  have hPostS : StructSame d3 finalQ ∧ finalQ.capture = d3.capture := by
    dsimp only [finalQ]
    split
    · exact ⟨StructSame.refl d3, rfl⟩
    · have hS4 : StructSame d3 d4 ∧ d4.capture = d3.capture := by
        dsimp only [d4]
        split
        · exact ⟨guard_structSame p st d3 _ _ _, guard_capture p st d3 _ _ _⟩
        · exact ⟨StructSame.refl d3, rfl⟩
      have hS5 : StructSame d4 d5 ∧ d5.capture = d4.capture := by
        dsimp only [d5]
        split
        · exact ⟨StructSame.refl d4, rfl⟩
        · exact ⟨⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩, rfl⟩
      exact ⟨hS4.1.trans hS5.1, hS5.2.trans hS4.2⟩
  have hElemsFin : queueElems M (ctxRankOf hooks rank) finalQ = queueElems M (ctxRankOf hooks rank) d3 :=
    queueElems_of_structSame ((wellFormedWith_none_iff d3).mpr hWf3) hCb3 hPostS.1
  have hAllFin : finalQ.allItems = d3.allItems := by unfold QueueData.allItems; rw [hPostS.1.queues]
  have hRunEq : runDelegated p st q key prep inv md = .ok ⟨step.state, finalQ⟩ := by
    unfold runDelegated finishDelegated
    dsimp only
    change (match delegated p st input.1 prep inv with | none => _ | some (s, d) => _) = _
    rw [hDel]
    dsimp only
    simp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
    have hDelEv' : delegatedEvents p st (recordStep data st prep step) prep step = .ok d1 := hDelEv
    have hEx' : (if p.literalCaller then
        (step.events.filter fun name => name != bytes "command-error" && (!md.afterHook || name != bytes "after-" ++ prep.command.name)).filter ((bytes "after-").isPrefixOf ·)
      else step.events.filter fun name => name != bytes "command-error" && (!md.afterHook || name != bytes "after-" ++ prep.command.name)).foldlM
        (fun q name => fireCommandHook p step.state q prep name (eventTarget p st prep step name q) prep.client) d1 = .ok d2 := hEx
    dsimp only [data, input] at hDelEv'
    rcases hStOk with hSt | hSt
    · have hDispEq' : disp = .normal := by simp [disp, hSt]
      have hFin' : finish p step.state d2 key prep md .normal = .ok d3 := hDispEq' ▸ hFin
      simp only [hSt, noSplitWait, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
        registerPaneWait_none]
      rw [hDelEv']; dsimp only
      rw [hEx']; dsimp only
      rw [hFin']
      simp only [finalQ, d5, d4, hDispEq']
      split <;> rfl
    · have hDispEq' : disp = .error := by simp [disp, hSt]
      have hFin' : finish p step.state d2 key prep md .error = .ok d3 := hDispEq' ▸ hFin
      simp only [hSt, noSplitWait, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
        registerPaneWait_none]
      rw [hDelEv']; dsimp only
      rw [hEx']; dsimp only
      rw [hFin']
      simp only [finalQ, d5, d4, hDispEq']
      split <;> rfl
  have hPendFin : PendingHooksOk StateOk finalQ := by
    have hP4 : d4.pendingHooks = d3.pendingHooks := by
      dsimp only [d4]; split
      · exact guard_pendingHooks ..
      · rfl
    have hP5 : d5.pendingHooks = d4.pendingHooks := by
      dsimp only [d5]; split <;> rfl
    have hPF : finalQ.pendingHooks = d3.pendingHooks := by
      dsimp only [finalQ]; split
      · rfl
      · exact hP5.trans hP4
    unfold PendingHooksOk
    rw [hPF, finish_pendingHooks hFin, hPendD2]
    exact hPendD1
  refine ⟨⟨step.state, finalQ⟩, hRunEq, hElemsFin.symm ▸ hM,
    (wellFormedWith_none_iff finalQ).mp (((wellFormedWith_none_iff d3).mpr hWf3).of_structSame hPostS.1),
    hPostS.1.cfgFinished.trans hCfg3, hPostS.2.trans hCap3,
    hCb3.of_structSame hPostS.1, hStepSt, hPendFin, Nat.le_trans hClLe hClientsLe,
    fun k => by unfold QueueData.openSources; rw [hPostS.1.jobs, hAllFin]; exact hOpen3 k,
    fun it hit msg hB => by rw [hPostS.2]; exact hNoErr3 it (hAllFin ▸ hit) msg hB,
    fun it hit c hB => by
      have hC : contextAt finalQ it.context = contextAt d3 it.context := by unfold contextAt; rw [hPostS.1.contexts]
      rw [hC]; exact hCmds3 it (hAllFin ▸ hit) c hB,
    fun j hj => by
      obtain ⟨hJC, hJS⟩ := hJobs3 j (hPostS.1.jobs ▸ hj)
      have hC : ∀ id, contextAt finalQ id = contextAt d3 id := fun id => by unfold contextAt; rw [hPostS.1.contexts]
      exact ⟨fun v hv => by rw [hC]; exact hJC v hv,
        fun b hb => ⟨(hJS b hb).1, fun it hit hId => by rw [hC, hC]; exact (hJS b hb).2 it (hAllFin ▸ hit) hId⟩⟩,
    by unfold itemAt; rw [hPostS.1.queues]; exact hNoWait3,
    hPostS.1.jobs.trans ((finish_jobs hFin).trans hSB3.jobs)⟩

set_option maxHeartbeats 1000000 in
theorem fireCommand_step_phase {StateOk : State → Prop} {p : Params} {tree : SourceTree} {hooks : List Bytes}
    {calls : Bytes → Bytes → Prop} {rank : Bytes → Nat} {maxClients : Nat}
    (inp : TermInputs StateOk p tree hooks calls)
    (hRankLt : ∀ h ∈ hooks, rank h < hooks.length)
    (hRankDec : ∀ a ∈ hooks, ∀ b ∈ hooks, calls a b → rank b < rank a)
    {st : State} (hSt : StateOk st) {q : QueueData} (hPend : PendingHooksOk StateOk q)
    {key : Option Nat} {item : Item} {tail : List Item} {cmd : Command}
    (wf : q.WellFormed surplus) (cb : CtxBound q)
    (hClientsLe : st.clients.length ≤ maxClients)
    (hOpenClients : ∀ cid, q.openSources (some cid) > 0 → cid < maxClients)
    (hOpenLe : ∀ k, q.openSources k ≤ 50)
    (hLive : ∀ cid, item.client = some cid → (clientAt st (some cid)).isSome = true)
    (hItems : items q key = item :: tail) (hFresh : item.phase = .fresh) (hBody : item.body = .command cmd)
    (hNoErr : NoClientlessParseError q)
    (hCmds : ∀ it ∈ q.allItems, ∀ c, it.body = .command c → CmdInGraph p hooks calls (contextAt q it.context) c)
    (hJobs : ∀ j ∈ q.jobs, JobOk p hooks calls q j) :
    ∃ next newSurplus, fireCommand p st q key item cmd = .ok next ∧
      QueuePhaseLt q.cfgFinished maxClients (ctxRankOf hooks rank) next.queue q newSurplus surplus ∧
      next.queue.WellFormed newSurplus ∧ next.queue.cfgFinished = q.cfgFinished ∧ CtxBound next.queue ∧
      StateOk next.state ∧ PendingHooksOk StateOk next.queue ∧
      next.state.clients.length ≤ maxClients ∧
      (∀ cid, next.queue.openSources (some cid) > 0 → cid < maxClients) ∧
      (∀ k, next.queue.openSources k ≤ 50) ∧
      NoClientlessParseError next.queue ∧
      (∀ it ∈ next.queue.allItems, ∀ c, it.body = .command c → CmdInGraph p hooks calls (contextAt next.queue it.context) c) ∧
      (∀ j ∈ next.queue.jobs, JobOk p hooks calls next.queue j) ∧
      ((itemAt next.queue item.id).any (·.phase == .waiting) = true →
        next.state = st ∧ ∀ k, k ≠ key → items next.queue k = items q k) := by
  let M := 50 * (maxClients + 1)
  let gq := guard p st q item.client "begin" (contextAt q item.context).control
  have hGS : StructSame q gq := guard_structSame p st q _ _ _
  have hGCap : gq.capture = q.capture := guard_capture p st q _ _ _
  obtain ⟨⟨q1, prep, inv, failed⟩, hPrep⟩ := prepare_ok_of_total (inp.resolveTotal st hSt) gq item cmd (p.metadata cmd.name)
  obtain ⟨hPS, hParent, hCmd⟩ := prepare_structSame p st gq item cmd (p.metadata cmd.name) (q1, prep, inv, failed) hPrep
  dsimp only at hPS hParent hCmd
  have hAllS := hGS.trans hPS
  have hAllCap : q1.capture = q.capture := (prepare_capture p st gq item cmd (p.metadata cmd.name) q1 prep inv failed hPrep).trans hGCap
  have hPend1 : PendingHooksOk StateOk q1 := by
    unfold PendingHooksOk
    rw [prepare_pendingHooks hPrep, guard_pendingHooks]
    exact hPend
  have hPrepClientLt := prepare_client_lt hLive hClientsLe hPrep
  have hWf1 : q1.WellFormed surplus := (wellFormedWith_none_iff q1).mp (((wellFormedWith_none_iff q).mpr wf).of_structSame hAllS)
  have hCfg1 : q1.cfgFinished = q.cfgFinished := hAllS.cfgFinished
  have hCb1 : CtxBound q1 := cb.of_structSame hAllS
  have hItems1 : items q1 key = item :: tail := by unfold items; rw [hAllS.queues]; exact hItems
  have hElems1 : queueElems M (ctxRankOf hooks rank) q1 = queueElems M (ctxRankOf hooks rank) q :=
    queueElems_of_structSame ((wellFormedWith_none_iff q).mpr wf) cb hAllS
  have hAllEq1 : q1.allItems = q.allItems := by unfold QueueData.allItems; rw [hAllS.queues]
  have hOpen1 : ∀ k, q1.openSources k = q.openSources k := fun k => by unfold QueueData.openSources; rw [hAllS.jobs, hAllEq1]
  have hOpenCl1 : ∀ cid, q1.openSources (some cid) > 0 → cid < maxClients := fun cid h => hOpenClients cid (hOpen1 _ ▸ h)
  have hOpenLe1 : ∀ k, q1.openSources k ≤ 50 := fun k => hOpen1 k ▸ hOpenLe k
  have hNoErr1 : NoClientlessParseError q1 := fun it hit msg hB => by rw [hAllCap]; exact hNoErr it (hAllEq1 ▸ hit) msg hB
  have hCmds1 : ∀ it ∈ q1.allItems, ∀ c, it.body = .command c → CmdInGraph p hooks calls (contextAt q1 it.context) c := by
    intro it hit c hB
    have hC : contextAt q1 it.context = contextAt q it.context := by unfold contextAt; rw [hAllS.contexts]
    rw [hC]; exact hCmds it (hAllEq1 ▸ hit) c hB
  have hJobs1 : ∀ j ∈ q1.jobs, JobOk p hooks calls q1 j := by
    intro j hj
    obtain ⟨hJC, hJS⟩ := hJobs j (hAllS.jobs ▸ hj)
    have hC : ∀ id, contextAt q1 id = contextAt q id := fun id => by unfold contextAt; rw [hAllS.contexts]
    exact ⟨fun v hv => by rw [hC]; exact hJC v hv,
      fun b hb => ⟨(hJS b hb).1, fun it hit hId => by rw [hC, hC]; exact (hJS b hb).2 it (hAllEq1 ▸ hit) hId⟩⟩
  have hOtherQ1 : ∀ k, items q1 k = items q k := fun k => by unfold items; rw [hAllS.queues]
  have hLiftPlan : ∀ (data : QueueData) (disp : Disposition) (out : QueueData) (newSurplus : Option Nat → Nat),
      failed = false → plan p st q1 prep = .ok (.complete data disp) →
      finish p st data key prep (p.metadata cmd.name) disp = .ok out →
      QueuePhaseLt q1.cfgFinished maxClients (ctxRankOf hooks rank) out q1 newSurplus surplus →
      out.WellFormed newSurplus → out.cfgFinished = q1.cfgFinished → CtxBound out →
      (∀ cid, out.openSources (some cid) > 0 → cid < maxClients) →
      (∀ k, out.openSources k ≤ 50) →
      NoClientlessParseError out →
      (∀ it ∈ out.allItems, ∀ c, it.body = .command c → CmdInGraph p hooks calls (contextAt out it.context) c) →
      (∀ j ∈ out.jobs, JobOk p hooks calls out j) →
      ((itemAt out item.id).any (·.phase == .waiting) = true → ∀ k, k ≠ key → items out k = items q1 k) →
      ∃ next newSurplus, fireCommand p st q key item cmd = .ok next ∧
        QueuePhaseLt q.cfgFinished maxClients (ctxRankOf hooks rank) next.queue q newSurplus surplus ∧
        next.queue.WellFormed newSurplus ∧ next.queue.cfgFinished = q.cfgFinished ∧ CtxBound next.queue ∧
        StateOk next.state ∧ PendingHooksOk StateOk next.queue ∧
        next.state.clients.length ≤ maxClients ∧
        (∀ cid, next.queue.openSources (some cid) > 0 → cid < maxClients) ∧
        (∀ k, next.queue.openSources k ≤ 50) ∧
        NoClientlessParseError next.queue ∧
        (∀ it ∈ next.queue.allItems, ∀ c, it.body = .command c → CmdInGraph p hooks calls (contextAt next.queue it.context) c) ∧
        (∀ j ∈ next.queue.jobs, JobOk p hooks calls next.queue j) ∧
        ((itemAt next.queue item.id).any (·.phase == .waiting) = true →
          next.state = st ∧ ∀ k, k ≠ key → items next.queue k = items q k) := by
    intro data disp out newSurplus hF hPl hFin hM hWfO hCfgO hCbO hOClO hOLeO hNE hCO hJO hWaitO
    have hPendOut : PendingHooksOk StateOk out := by
      unfold PendingHooksOk
      rw [finish_pendingHooks hFin, plan_complete_pendingHooks hPl]
      exact hPend1
    refine ⟨⟨st, out⟩, newSurplus, ?_, hCfg1 ▸ hM.changeBefore hAllS.jobs hElems1, hWfO, hCfgO.trans hCfg1, hCbO, hSt, hPendOut, hClientsLe, hOClO, hOLeO, hNE, hCO, hJO,
      fun hW => ⟨rfl, fun k hNe => (hWaitO hW k hNe).trans (hOtherQ1 k)⟩⟩
    unfold fireCommand; dsimp only
    change (prepare p st gq item cmd (p.metadata cmd.name)).bind _ = _
    rw [hPrep, Except.bind]
    simp only [hF, Bool.false_eq_true, ↓reduceIte, hPl, Except.bind, enact, hFin, Except.map]
  have hLiftOrd : ∀ (data : QueueData) (disp : Disposition) (out : QueueData),
      cmdNameStr cmd ≠ "source-file" →
      failed = false → plan p st q1 prep = .ok (.complete data disp) →
      finish p st data key prep (p.metadata cmd.name) disp = .ok out →
      MSetLt ElemLt (queueElems M (ctxRankOf hooks rank) out) (queueElems M (ctxRankOf hooks rank) q1) →
      out.WellFormed surplus → out.cfgFinished = q1.cfgFinished → CtxBound out →
      (∀ cid, out.openSources (some cid) > 0 → cid < maxClients) →
      (∀ k, out.openSources k ≤ 50) →
      NoClientlessParseError out →
      (∀ it ∈ out.allItems, ∀ c, it.body = .command c → CmdInGraph p hooks calls (contextAt out it.context) c) →
      (∀ j ∈ out.jobs, JobOk p hooks calls out j) →
      ((itemAt out item.id).any (·.phase == .waiting) = true → ∀ k, k ≠ key → items out k = items q1 k) →
      ∃ next newSurplus, fireCommand p st q key item cmd = .ok next ∧
        QueuePhaseLt q.cfgFinished maxClients (ctxRankOf hooks rank) next.queue q newSurplus surplus ∧
        next.queue.WellFormed newSurplus ∧ next.queue.cfgFinished = q.cfgFinished ∧ CtxBound next.queue ∧
        StateOk next.state ∧ PendingHooksOk StateOk next.queue ∧
        next.state.clients.length ≤ maxClients ∧
        (∀ cid, next.queue.openSources (some cid) > 0 → cid < maxClients) ∧
        (∀ k, next.queue.openSources k ≤ 50) ∧
        NoClientlessParseError next.queue ∧
        (∀ it ∈ next.queue.allItems, ∀ c, it.body = .command c → CmdInGraph p hooks calls (contextAt next.queue it.context) c) ∧
        (∀ j ∈ next.queue.jobs, JobOk p hooks calls next.queue j) ∧
        ((itemAt next.queue item.id).any (·.phase == .waiting) = true →
          next.state = st ∧ ∀ k, k ≠ key → items next.queue k = items q k) := by
    intro data disp out notSource hF hPl hFin hM
    apply hLiftPlan data disp out surplus hF hPl hFin
    apply QueuePhaseLt.ordinary surplus hM
    intro _
    rw [finish_jobs hFin]
    apply plan_complete_sourceJobs _ hPl
    intro name
    apply notSource
    rw [hCmd] at name
    exact name
  have hLiftDel : failed = false → plan p st q1 prep = .ok .delegate →
      ∃ next newSurplus, fireCommand p st q key item cmd = .ok next ∧
        QueuePhaseLt q.cfgFinished maxClients (ctxRankOf hooks rank) next.queue q newSurplus surplus ∧
        next.queue.WellFormed newSurplus ∧ next.queue.cfgFinished = q.cfgFinished ∧ CtxBound next.queue ∧
        StateOk next.state ∧ PendingHooksOk StateOk next.queue ∧
        next.state.clients.length ≤ maxClients ∧
        (∀ cid, next.queue.openSources (some cid) > 0 → cid < maxClients) ∧
        (∀ k, next.queue.openSources k ≤ 50) ∧
        NoClientlessParseError next.queue ∧
        (∀ it ∈ next.queue.allItems, ∀ c, it.body = .command c → CmdInGraph p hooks calls (contextAt next.queue it.context) c) ∧
        (∀ j ∈ next.queue.jobs, JobOk p hooks calls next.queue j) ∧
        ((itemAt next.queue item.id).any (·.phase == .waiting) = true →
          next.state = st ∧ ∀ k, k ≠ key → items next.queue k = items q k) := by
    intro hF hPl
    obtain ⟨next, hRun, hM, hWfN, hCfgN, _, hCbN, hStN, hPendN, hClN, hOpenN, hNEN, hCN, hJN, hNoW, hJobEq⟩ :=
      runDelegated_step (M := M) (inv := inv) inp hRankLt hSt hPend1 hWf1 hCb1 hClientsLe hParent hCmd hItems1 hFresh hBody hNoErr1 hCmds1 hJobs1
    have hStep := QueuePhaseLt.ordinary (finished := q.cfgFinished) (maxClients := maxClients) surplus
      (hElems1 ▸ hM) (fun _ => congrArg (fun jobs => jobs.filter isSourceJob) (hJobEq.trans hAllS.jobs))
    refine ⟨next, surplus, ?_, hStep, hWfN, hCfgN.trans hCfg1, hCbN, hStN, hPendN, hClN,
      fun cid hP => hOpenCl1 cid (hOpenN _ ▸ hP), fun k => hOpenN k ▸ hOpenLe1 k,
      hNEN, hCN, hJN, fun hW => by rw [hNoW] at hW; cases hW⟩
    unfold fireCommand; dsimp only
    change (prepare p st gq item cmd (p.metadata cmd.name)).bind _ = _
    rw [hPrep, Except.bind]
    simp only [hF, Bool.false_eq_true, ↓reduceIte, hPl, Except.bind, enact, hRun]
  cases hFail : failed with
  | true =>
    obtain ⟨out, hFin⟩ := finish_ok_of_total inp.hooksWellTyped inp.expandTotal inp.eventFilterTotal hSt q1 key prep (p.metadata cmd.name) .error
    obtain ⟨hM, hWfO, hCfgO, _, hCbO, hOpenO, hNoErrO, hCmdsO, hJobsO⟩ :=
      finish_of_stepBelow (result := .error) hWf1 hCb1 hRankLt hSt inp.hookBodies hParent hCmd hItems1 hFresh hBody hNoErr1 hCmds1 hJobs1
        (stepBelow_refl (p := p) (hooks := hooks) (calls := calls) (M := M) (rank := rank) (bound := _) ((wellFormedWith_none_iff q1).mpr hWf1) hCb1)
        (by rw [hItems1]; rfl) hFin
    have hPendOut : PendingHooksOk StateOk out := by
      unfold PendingHooksOk; rw [finish_pendingHooks hFin]; exact hPend1
    have hStep := QueuePhaseLt.ordinary (finished := q.cfgFinished) (maxClients := maxClients) surplus
      (hElems1 ▸ hM) (fun _ => congrArg (fun jobs => jobs.filter isSourceJob) ((finish_jobs hFin).trans hAllS.jobs))
    refine ⟨⟨st, out⟩, surplus, ?_, hStep, hWfO, hCfgO.trans hCfg1, hCbO, hSt, hPendOut, hClientsLe,
      fun cid hP => hOpenCl1 cid (hOpenO _ ▸ hP), fun k => hOpenO k ▸ hOpenLe1 k,
      hNoErrO, hCmdsO, hJobsO, fun hW => ?_⟩
    · unfold fireCommand; dsimp only
      change (prepare p st gq item cmd (p.metadata cmd.name)).bind _ = _
      rw [hPrep, Except.bind]
      simp only [hFail, ↓reduceIte, Except.bind, enact, hFin, Except.map]
    · have hF0 := finish_nonWait_no_item hWf1 hParent hItems1 hFresh hBody (by decide) hFin
      rw [hF0] at hW; cases hW
  | false =>
    by_cases hIf : cmdNameStr cmd = "if-shell"
    · obtain ⟨data, disp, out, hR, hFin, hM, hWfO, hCfgO, _, hCbO, hOpenO, hNEO, hCO, hJO, hWO⟩ :=
        ifShell_step (M := M) (st := st) inp hRankLt hSt hWf1 hCb1 hParent hCmd hIf hItems1 hFresh hBody hNoErr1 hCmds1 hJobs1
      have hPl : plan p st q1 prep = .ok (.complete data disp) := by
        unfold plan; dsimp only; rw [hCmd]; unfold cmdNameStr at hIf; rw [hIf]; simp [hR, Except.map]
      exact hLiftOrd data disp out (fun h => (by decide : "if-shell" ≠ "source-file") (hIf.symm.trans h)) hFail hPl hFin hM hWfO hCfgO hCbO
        (fun cid hP => hOpenCl1 cid (hOpenO _ ▸ hP)) (fun k => hOpenO k ▸ hOpenLe1 k) hNEO hCO hJO hWO
    · by_cases hRun : cmdNameStr cmd = "run-shell"
      · obtain ⟨data, disp, out, hR, hFin, hM, hWfO, hCfgO, _, hCbO, hOpenO, hNEO, hCO, hJO, hWO⟩ :=
          runShell_step (M := M) (st := st) inp hRankLt hSt hWf1 hCb1 hParent hCmd hRun hItems1 hFresh hBody hNoErr1 hCmds1 hJobs1
        have hPl : plan p st q1 prep = .ok (.complete data disp) := by
          unfold plan; dsimp only; rw [hCmd]; unfold cmdNameStr at hRun; rw [hRun]; simp [hR, Except.map]
        exact hLiftOrd data disp out (fun h => (by decide : "run-shell" ≠ "source-file") (hRun.symm.trans h)) hFail hPl hFin hM hWfO hCfgO hCbO
          (fun cid hP => hOpenCl1 cid (hOpenO _ ▸ hP)) (fun k => hOpenO k ▸ hOpenLe1 k) hNEO hCO hJO hWO
      · by_cases hSrc : cmdNameStr cmd = "source-file"
        · obtain ⟨data, disp, out, hR, hFin, hM, hWfO, hCfgO, _, hCbO, hOClO, hOLeO, hNEO, hCO, hJO, hWO⟩ :=
            sourceFile_step_phase (st := st) inp hRankLt hSt hWf1 hCb1 hOpenCl1 hOpenLe1 hPrepClientLt hParent hCmd hSrc hItems1 hFresh hBody hNoErr1 hCmds1 hJobs1
          have hPl : plan p st q1 prep = .ok (.complete data disp) := by
            unfold plan; dsimp only; rw [hCmd]; unfold cmdNameStr at hSrc; rw [hSrc]; simp [hR, Except.map]
          exact hLiftPlan data disp out _ hFail hPl hFin hM hWfO hCfgO hCbO hOClO hOLeO hNEO hCO hJO hWO
        · by_cases hWait : cmdNameStr cmd = "wait-for"
          · by_cases hEV : cmd.has 'E' = true
            · obtain ⟨data, disp, out, hR, hFin, hM, hWfO, hCfgO, _, hCbO, hOpenO, hNEO, hCO, hJO, hWO⟩ :=
                waitForEvent_step (M := M) (st := st) inp hRankLt hSt hWf1 hCb1 hParent hCmd hWait hItems1 hFresh hBody hNoErr1 hCmds1 hJobs1
              have hPl : plan p st q1 prep = .ok (.complete data disp) := by
                unfold plan; dsimp only; rw [hCmd]; unfold cmdNameStr at hWait; rw [hWait]; simp [hEV, hR, Except.map]
              exact hLiftOrd data disp out hSrc hFail hPl hFin hM hWfO hCfgO hCbO
                (fun cid hP => hOpenCl1 cid (hOpenO _ ▸ hP)) (fun k => hOpenO k ▸ hOpenLe1 k) hNEO hCO hJO hWO
            · obtain ⟨data, disp, out, hR, hFin, hM, hWfO, hCfgO, _, hCbO, hOpenO, hNEO, hCO, hJO, hWO⟩ :=
                waitFor_step (M := M) (st := st) (commandLine := (contextAt q1 prep.parent.context).commandLine) inp hRankLt hSt hWf1 hCb1 hParent hCmd hWait hItems1 hFresh hBody hNoErr1 hCmds1 hJobs1
              have hPl : plan p st q1 prep = .ok (.complete data disp) := by
                unfold plan; dsimp only; rw [hCmd]; unfold cmdNameStr at hWait; rw [hWait]; simp [hEV, hR, Except.map]
              exact hLiftOrd data disp out hSrc hFail hPl hFin hM hWfO hCfgO hCbO
                (fun cid hP => hOpenCl1 cid (hOpenO _ ▸ hP)) (fun k => hOpenO k ▸ hOpenLe1 k) hNEO hCO hJO hWO
          · by_cases hHook : cmdNameStr cmd = "set-hook"
            · by_cases hFlag : (cmd.has 'E' || (!cmd.has 'B' && cmd.has 'R')) = true
              · obtain ⟨data, disp, out, hR, hFin, hM, hWfO, hCfgO, _, hCbO, hOpenO, hNEO, hCO, hJO, hWO⟩ :=
                  explicitHook_step (M := M) (st := st) inp hRankLt hRankDec hSt hWf1 hCb1 hParent hCmd hHook hFlag hItems1 hFresh hBody hNoErr1 hCmds1 hJobs1
                have hPl : plan p st q1 prep = .ok (.complete data disp) := by
                  unfold plan; dsimp only; rw [hCmd]; unfold cmdNameStr at hHook; rw [hHook]; simp [hFlag, hR, Except.map]
                exact hLiftOrd data disp out hSrc hFail hPl hFin hM hWfO hCfgO hCbO
                  (fun cid hP => hOpenCl1 cid (hOpenO _ ▸ hP)) (fun k => hOpenO k ▸ hOpenLe1 k) hNEO hCO hJO hWO
              · have hPl : plan p st q1 prep = .ok .delegate := by
                  unfold plan; dsimp only; rw [hCmd]; unfold cmdNameStr at hHook; rw [hHook]; simp [hFlag]
                exact hLiftDel hFail hPl
            · by_cases hShow : cmdNameStr cmd = "show-hooks"
              · by_cases hB : cmd.has 'B' = true
                · obtain ⟨data, disp, out, hR, hFin, hM, hWfO, hCfgO, _, hCbO, hOpenO, hNEO, hCO, hJO, hWO⟩ :=
                    showMonitors_step (M := M) (st := st) inp hRankLt hSt hWf1 hCb1 hParent hCmd hItems1 hFresh hBody hNoErr1 hCmds1 hJobs1
                  have hPl : plan p st q1 prep = .ok (.complete data disp) := by
                    unfold plan; dsimp only; rw [hCmd]; unfold cmdNameStr at hShow; rw [hShow]; simp [hB, hR, Except.map]
                  exact hLiftOrd data disp out hSrc hFail hPl hFin hM hWfO hCfgO hCbO
                    (fun cid hP => hOpenCl1 cid (hOpenO _ ▸ hP)) (fun k => hOpenO k ▸ hOpenLe1 k) hNEO hCO hJO hWO
                · have hPl : plan p st q1 prep = .ok .delegate := by
                    unfold plan; dsimp only; rw [hCmd]; unfold cmdNameStr at hShow; rw [hShow]; simp [hB]
                  exact hLiftDel hFail hPl
              · by_cases hInt : cmdNameStr cmd = "confirm-before" ∨ cmdNameStr cmd = "command-prompt"
                · have hHdIn1 : item ∈ q1.allItems := by
                    unfold items at hItems1
                    cases hG : get q1.queues key with
                    | none => simp [hG] at hItems1
                    | some xs =>
                      simp only [hG, Option.getD_some] at hItems1
                      exact List.mem_flatMap.mpr ⟨(key, xs), (get_eq_some_iff_mem q1.queues hWf1.queueKeys key xs).mp hG, by rw [hItems1]; simp⟩
                  have hLit : p.literalCaller = true := (hCmds1 item hHdIn1 cmd hBody).1.1.2.2 hInt
                  have hPl : plan p st q1 prep = .ok .delegate := by
                    unfold plan; dsimp only; rw [hCmd]; unfold cmdNameStr at hInt
                    rcases hInt with h1 | h2
                    · simp [h1, hLit]
                    · simp [h2, hLit]
                  exact hLiftDel hFail hPl
                · have hNot1 : cmdNameStr cmd ≠ "confirm-before" := fun h => hInt (Or.inl h)
                  have hNot2 : cmdNameStr cmd ≠ "command-prompt" := fun h => hInt (Or.inr h)
                  have hPl : plan p st q1 prep = .ok .delegate := by
                    unfold plan; dsimp only; rw [hCmd]
                    unfold cmdNameStr at hIf hRun hSrc hWait hHook hShow hNot1 hNot2
                    split <;> simp_all
                  exact hLiftDel hFail hPl

theorem fireCommand_step {StateOk : State → Prop} {p : Params} {tree : SourceTree} {hooks : List Bytes}
    {calls : Bytes → Bytes → Prop} {rank : Bytes → Nat} {maxClients : Nat}
    (inp : TermInputs StateOk p tree hooks calls)
    (hRankLt : ∀ h ∈ hooks, rank h < hooks.length)
    (hRankDec : ∀ a ∈ hooks, ∀ b ∈ hooks, calls a b → rank b < rank a)
    {st : State} (hSt : StateOk st) {q : QueueData} (hPend : PendingHooksOk StateOk q)
    {key : Option Nat} {item : Item} {tail : List Item} {cmd : Command}
    (wf : q.WellFormed surplus) (hCfg : q.cfgFinished = true) (cb : CtxBound q)
    (hClientsLe : st.clients.length ≤ maxClients)
    (hOpenClients : ∀ cid, q.openSources (some cid) > 0 → cid < maxClients)
    (hOpenLe : ∀ k, q.openSources k ≤ 50)
    (hLive : ∀ cid, item.client = some cid → (clientAt st (some cid)).isSome = true)
    (hItems : items q key = item :: tail) (hFresh : item.phase = .fresh) (hBody : item.body = .command cmd)
    (hNoErr : NoClientlessParseError q)
    (hCmds : ∀ it ∈ q.allItems, ∀ c, it.body = .command c → CmdInGraph p hooks calls (contextAt q it.context) c)
    (hJobs : ∀ j ∈ q.jobs, JobOk p hooks calls q j) :
    let M := 50 * (maxClients + 1)
    ∃ next, fireCommand p st q key item cmd = .ok next ∧
      MSetLt ElemLt (queueElems M (ctxRankOf hooks rank) next.queue) (queueElems M (ctxRankOf hooks rank) q) ∧
      next.queue.WellFormed surplus ∧ next.queue.cfgFinished = true ∧ CtxBound next.queue ∧
      StateOk next.state ∧ PendingHooksOk StateOk next.queue ∧
      next.state.clients.length ≤ maxClients ∧
      (∀ cid, next.queue.openSources (some cid) > 0 → cid < maxClients) ∧
      (∀ k, next.queue.openSources k ≤ 50) ∧
      NoClientlessParseError next.queue ∧
      (∀ it ∈ next.queue.allItems, ∀ c, it.body = .command c → CmdInGraph p hooks calls (contextAt next.queue it.context) c) ∧
      (∀ j ∈ next.queue.jobs, JobOk p hooks calls next.queue j) ∧
      ((itemAt next.queue item.id).any (·.phase == .waiting) = true →
        next.state = st ∧ ∀ k, k ≠ key → items next.queue k = items q k) := by
  obtain ⟨next, newSurplus, ran, rankLt, wfNext, cfg, rest⟩ :=
    fireCommand_step_phase inp hRankLt hRankDec hSt hPend wf cb
      hClientsLe hOpenClients hOpenLe hLive hItems hFresh hBody hNoErr hCmds hJobs
  simp only [QueuePhaseLt, hCfg, ↓reduceIte] at rankLt
  exact ⟨next, ran, rankLt.1, rankLt.2 ▸ wfNext, cfg.trans hCfg, rest⟩

theorem fireItem_step_phase {StateOk : State → Prop} {p : Params} {tree : SourceTree} {hooks : List Bytes}
    {calls : Bytes → Bytes → Prop} {rank : Bytes → Nat} {maxClients : Nat}
    (inp : TermInputs StateOk p tree hooks calls)
    (hRankLt : ∀ h ∈ hooks, rank h < hooks.length)
    (hRankDec : ∀ a ∈ hooks, ∀ b ∈ hooks, calls a b → rank b < rank a)
    {s : QState} {scan : Scan} {key : Option Nat} {item : Item} {finished : Bool}
    (inv : TermInv (surplus := surplus) StateOk p hooks calls maxClients s scan (finished := finished))
    (hHead : (items s.queue key).head? = some item)
    (hReady : item.phase ≠ .waiting) :
    ∃ next newSurplus, fireItem p s.state s.queue key item = .ok next ∧
      QueuePhaseLt finished maxClients (ctxRankOf hooks rank) next.queue s.queue newSurplus surplus ∧
      next.queue.WellFormed newSurplus ∧ next.queue.cfgFinished = finished ∧ CtxBound next.queue ∧
      StateOk next.state ∧ PendingHooksOk StateOk next.queue ∧
      next.state.clients.length ≤ maxClients ∧
      (∀ cid, next.queue.openSources (some cid) > 0 → cid < maxClients) ∧
      (∀ k, next.queue.openSources k ≤ 50) ∧
      NoClientlessParseError next.queue ∧
      (∀ it ∈ next.queue.allItems, ∀ c, it.body = .command c → CmdInGraph p hooks calls (contextAt next.queue it.context) c) ∧
      (∀ j ∈ next.queue.jobs, JobOk p hooks calls next.queue j) ∧
      ((item.phase == .fresh && !((itemAt next.queue item.id).any (·.phase == .waiting))) = false →
        next.state = s.state ∧ ∀ k, k ≠ key → items next.queue k = items s.queue k) := by
  let M := 50 * (maxClients + 1)
  let q := s.queue
  let st := s.state
  cases hItems : items q key with
  | nil => change (items q key).head? = some item at hHead; rw [hItems] at hHead; cases hHead
  | cons hd tail =>
    change (items q key).head? = some item at hHead
    rw [hItems, List.head?_cons, Option.some.injEq] at hHead
    subst hd
    have hGet : get q.queues key = some (item :: tail) := by
      unfold items at hItems
      cases hG : get q.queues key with
      | none => simp [hG] at hItems
      | some xs => simp only [hG, Option.getD_some] at hItems; rw [hItems]
    have hKeyMem : (key, item :: tail) ∈ q.queues :=
      (get_eq_some_iff_mem q.queues inv.wf.queueKeys key _).mp hGet
    have hItMem : item ∈ q.allItems := List.mem_flatMap.mpr ⟨(key, item :: tail), hKeyMem, List.mem_cons_self ..⟩
    cases hPh : item.phase with
    | waiting => exact (hReady hPh).elim
    | continued =>
      let out := setItems q key tail
      have hFireEq : fireItem p st q key item = .ok ⟨st, out⟩ := by
        unfold fireItem; rw [hPh]; simp [hItems, out]
      obtain ⟨hWfO, hCfgO⟩ := fireItem_wf_withCommand inv.wf st (by rw [hItems]; rfl) hReady ⟨st, out⟩ hFireEq
        (fun _ _ fresh _ _ => by rw [hPh] at fresh; cases fresh)
      have hPerm := queueElems_head_drop (M := M) (hooks := hooks) (rank := rank) inv.wf hItems hReady
      have hMSet : MSetLt ElemLt (queueElems M (ctxRankOf hooks rank) out) (queueElems M (ctxRankOf hooks rank) q) :=
        msetLt_of_drop hPerm (List.Perm.refl _)
      obtain ⟨cmd, hBody⟩ := inv.wf.nonFreshCommand item hItMem (by simp [hPh])
      have hNotCb : ∀ k, sourceCallbackFor k item = false := fun k => by unfold sourceCallbackFor; rw [hBody]
      have hOpen : ∀ k, out.openSources k = q.openSources k := fun k => by
        unfold QueueData.openSources QueueData.allItems
        dsimp only [out, setItems]; congr 1
        obtain ⟨restF, hP1, hP2⟩ := flatMap_put_perm q.queues (fun xs => xs) key (item :: tail) tail hGet
        change ((put q.queues key tail).flatMap (fun e => e.2)).countP (sourceCallbackFor k) =
          (q.queues.flatMap (fun e => e.2)).countP (sourceCallbackFor k)
        rw [hP2.countP_eq, hP1.countP_eq, List.cons_append, List.countP_cons, hNotCb k]; rfl
      have hSubItems : ∀ it ∈ out.allItems, it ∈ q.allItems := by
        intro it hit
        obtain ⟨e, hE, hIt⟩ := List.mem_flatMap.mp hit
        rcases put_mem_nodup q.queues inv.wf.queueKeys key tail e hE with rfl | ⟨hOld, _⟩
        · exact List.mem_flatMap.mpr ⟨(key, item :: tail), hKeyMem, List.mem_cons_of_mem item hIt⟩
        · exact List.mem_flatMap.mpr ⟨e, hOld, hIt⟩
      refine ⟨⟨st, out⟩, surplus, hFireEq, QueuePhaseLt.ordinary surplus hMSet (fun _ => rfl), hWfO, hCfgO.trans inv.cfg,
        ⟨inv.cb.keys, fun it hit => inv.cb.items it (hSubItems it hit)⟩, inv.stateOk, inv.pendingHooksOk, inv.clientsLe,
        fun cid hP => inv.openClients cid (hOpen _ ▸ hP), fun k => hOpen k ▸ inv.openLe k,
        fun it hit msg hB => inv.noClientlessErr it (hSubItems it hit) msg hB,
        fun it hit c hB => inv.cmdsOk it (hSubItems it hit) c hB,
        fun j hj => ⟨(inv.jobsOk j hj).1, fun b hb => ⟨((inv.jobsOk j hj).2 b hb).1,
          fun it hit hId => ((inv.jobsOk j hj).2 b hb).2 it (hSubItems it hit) hId⟩⟩,
        fun _ => ⟨rfl, fun k hNe => by unfold items out setItems; rw [get_put_ne _ _ _ _ hNe.symm]⟩⟩
    | fresh =>
      let qNum : QueueData := { q with number := q.number + 1 }
      have hNumS : StructSame q qNum := ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
      have hNumCap : qNum.capture = q.capture := rfl
      cases hBody : item.body with
      | callback cb0 =>
        have hRunCb : ∃ qCb, runCallback p st qNum item cb0 = .ok qCb ∧
            qCb.queues = q.queues ∧ qCb.jobs = q.jobs ∧ qCb.contexts = q.contexts ∧
            qCb.nextId = q.nextId ∧ qCb.cfgFinished = q.cfgFinished ∧ qCb.capture = q.capture := by
          cases cb0 with
          | noop => exact ⟨qNum, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          | print line =>
            have hS := print_structSame st qNum item.client line
            exact ⟨_, rfl, hS.queues, hS.jobs, hS.contexts, hS.nextId, hS.cfgFinished, print_capture st qNum item.client line⟩
          | parseError msg ctrl =>
            cases ctrl with
            | true =>
              let a1 := guard p st qNum item.client "begin" true
              let a2 := if (clientAt st item.client).any (·.control) then controlLine a1 item.client (bytes "parse error: " ++ msg) else a1
              let a3 := if a2.capture then { a2 with replies := a2.replies ++ [(item.client, .error (some msg))] } else a2
              let a4 := guard p st a3 item.client "error" true
              have hS1 := guard_structSame p st qNum item.client "begin" true
              have hS2 : StructSame a1 a2 ∧ a2.capture = a1.capture := by
                dsimp only [a2]; split
                · exact ⟨controlLine_structSame a1 item.client _, controlLine_capture a1 item.client _⟩
                · exact ⟨StructSame.refl a1, rfl⟩
              have hS3 : StructSame a2 a3 ∧ a3.capture = a2.capture := by
                dsimp only [a3]; split
                · exact ⟨⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩, rfl⟩
                · exact ⟨StructSame.refl a2, rfl⟩
              have hS4 := guard_structSame p st a3 item.client "error" true
              have hS := ((hS1.trans hS2.1).trans hS3.1).trans hS4
              have hCap : a4.capture = q.capture :=
                (guard_capture p st a3 _ _ _).trans (hS3.2.trans (hS2.2.trans (guard_capture p st qNum _ _ _)))
              exact ⟨a4, rfl, hS.queues, hS.jobs, hS.contexts, hS.nextId, hS.cfgFinished, hCap⟩
            | false =>
              unfold runCallback
              by_cases hCap : qNum.capture = true
              · simp only [hCap, ↓reduceIte]
                have hS := reply_structSame qNum item.client (.error (some msg))
                exact ⟨_, rfl, hS.queues, hS.jobs, hS.contexts, hS.nextId, hS.cfgFinished, reply_capture qNum item.client _⟩
              · have hClSome : item.client.isSome = true := by
                  rcases inv.noClientlessErr item hItMem msg hBody with hC | hS
                  · exact (hCap hC).elim
                  · exact hS
                have hClNotNone : item.client.isNone = false := by cases hC : item.client <;> simp_all
                simp only [hCap, Bool.false_eq_true, ↓reduceIte, hClNotNone]
                split
                · exact ⟨qNum, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
                · have hS := error_structSame st qNum item.client none msg
                  exact ⟨_, rfl, hS.queues, hS.jobs, hS.contexts, hS.nextId, hS.cfgFinished, error_capture st qNum _ _ _⟩
          | sourceComplete client =>
            let qFold := qNum.causes.foldl (fun d cause =>
              if (clientAt st item.client).any (·.control) then
                controlLine d item.client (bytes "%config-error " ++ cause)
              else print st d item.client cause) qNum
            have hS : StructSame qNum qFold :=
              foldl_structSame qNum.causes _ qNum (fun d cause => by
                split
                · exact controlLine_structSame d item.client _
                · exact print_structSame st d item.client cause)
            have hCap : qFold.capture = q.capture := by
              have hAux : ∀ (cs : List Bytes) (d : QueueData),
                  (cs.foldl (fun d cause =>
                    if (clientAt st item.client).any (·.control) then
                      controlLine d item.client (bytes "%config-error " ++ cause)
                    else print st d item.client cause) d).capture = d.capture := by
                intro cs
                induction cs with
                | nil => intro d; rfl
                | cons c cr ih =>
                  intro d; simp only [List.foldl_cons, ih]
                  split
                  · exact controlLine_capture d item.client _
                  · exact print_capture st d item.client c
              exact hAux qNum.causes qNum
            exact ⟨_, rfl, hS.queues, hS.jobs, hS.contexts, hS.nextId, hS.cfgFinished, hCap⟩
          | commandDone =>
            let diagnosed := qNum.replies.any (fun | (none, .error (some _)) => true | _ => false)
            let q1 := if qNum.cliSourceFailed && !diagnosed then reply qNum none (.error (some [])) else qNum
            have hS : StructSame qNum q1 ∧ q1.capture = q.capture := by
              dsimp only [q1]; split
              · exact ⟨reply_structSame qNum none (.error (some [])), reply_capture qNum none _⟩
              · exact ⟨StructSame.refl qNum, rfl⟩
            exact ⟨_, rfl, hS.1.queues, hS.1.jobs, hS.1.contexts, hS.1.nextId, hS.1.cfgFinished, hS.2⟩
        obtain ⟨qCb, hCbRan, hCbQ, hCbJ, hCbCtx, hCbNid, hCbCfg, hCbCap⟩ := hRunCb
        let out := setItems qCb key tail
        have hDropEq : (items qCb key).drop 1 = tail := by
          have hI : items qCb key = item :: tail := by unfold items; rw [hCbQ]; exact hItems
          rw [hI]; rfl
        have hFireEq : fireItem p st q key item = .ok ⟨st, out⟩ := by
          unfold fireItem; dsimp only; rw [hPh, hBody]; dsimp only
          change (runCallback p st qNum item cb0).map (fun d => QState.mk st (setItems d key ((items d key).drop 1))) = _
          rw [hCbRan]; simp only [Except.map, hDropEq, out]
        obtain ⟨hWfO, hCfgO⟩ := fireItem_wf_withCommand inv.wf st (by rw [hItems]; rfl) hReady ⟨st, out⟩ hFireEq
          (fun _ command _ _ _ => by rw [hBody] at command; cases command)
        have hOutEqDrop : queueElems M (ctxRankOf hooks rank) out =
            queueElems M (ctxRankOf hooks rank) (setItems q key tail) := by
          have hOQ : out.queues = (setItems q key tail).queues := by simp [out, setItems, hCbQ]
          have hOJ : out.jobs = (setItems q key tail).jobs := hCbJ
          unfold queueElems; rw [hOQ, hOJ]
          congr 1
          · apply flatMap_congr; intro e _
            exact queueListElems_congr (fun _ _ _ _ _ _ => by unfold itemDepth; rw [hOJ])
              (fun _ _ _ _ => ⟨by unfold contextAt; exact congrArg (fun m => globalTierOf ((get m _).getD {})) hCbCtx,
                by unfold contextAt; exact congrArg (fun m => ctxRankOf hooks rank ((get m _).getD {})) hCbCtx⟩)
          · apply List.map_congr_left; intro j _
            exact jobElem_congr ⟨by unfold contextAt; exact congrArg (fun m => globalTierOf ((get m _).getD {})) hCbCtx,
                by unfold contextAt; exact congrArg (fun m => ctxRankOf hooks rank ((get m _).getD {})) hCbCtx⟩
              (fun _ _ _ => by unfold suffixAfterItem; rw [hOQ])
              (fun _ _ => by unfold sourceJobDepth suffixAfterItem; rw [hOQ])
        have hMSet : MSetLt ElemLt (queueElems M (ctxRankOf hooks rank) out) (queueElems M (ctxRankOf hooks rank) q) := by
          rw [hOutEqDrop]
          exact msetLt_of_drop (queueElems_head_drop (M := M) (hooks := hooks) (rank := rank) inv.wf hItems hReady) (List.Perm.refl _)
        have hOpenLeQ : ∀ k, out.openSources k ≤ q.openSources k := fun k => by
          unfold QueueData.openSources QueueData.allItems
          dsimp only [out, setItems]; rw [hCbQ, hCbJ]
          obtain ⟨restF, hP1, hP2⟩ := flatMap_put_perm q.queues (fun xs => xs) key (item :: tail) tail hGet
          change q.jobs.countP (sourceJobFor k) + ((put q.queues key tail).flatMap (fun e => e.2)).countP (sourceCallbackFor k) ≤
            q.jobs.countP (sourceJobFor k) + (q.queues.flatMap (fun e => e.2)).countP (sourceCallbackFor k)
          rw [hP2.countP_eq, hP1.countP_eq, List.cons_append, List.countP_cons]; omega
        have hSubItems : ∀ it ∈ out.allItems, it ∈ q.allItems := by
          intro it hit
          obtain ⟨e, hE, hIt⟩ := List.mem_flatMap.mp hit
          change e ∈ put qCb.queues key tail at hE; rw [hCbQ] at hE
          rcases put_mem_nodup q.queues inv.wf.queueKeys key tail e hE with rfl | ⟨hOld, _⟩
          · exact List.mem_flatMap.mpr ⟨(key, item :: tail), hKeyMem, List.mem_cons_of_mem item hIt⟩
          · exact List.mem_flatMap.mpr ⟨e, hOld, hIt⟩
        have hNoItem : itemAt out item.id = none := by
          unfold itemAt
          cases hF : out.queues.findSome? (fun entry => entry.2.find? (·.id == item.id)) with
          | none => rfl
          | some x =>
            exfalso
            obtain ⟨e, hE, hFx⟩ := List.exists_of_findSome?_eq_some hF
            change e ∈ put qCb.queues key tail at hE; rw [hCbQ] at hE
            have hXMem := List.mem_of_find?_eq_some hFx
            have hXId : x.id = item.id := by simpa using List.find?_some hFx
            rcases put_mem_nodup q.queues inv.wf.queueKeys key tail e hE with rfl | ⟨hOld, hNeK⟩
            · have hNd : ((item :: tail).map Item.id).Nodup :=
                inv.wf.distinct.sublist ((sublist_flatMap_of_mem Prod.snd hKeyMem).map Item.id)
              exact (List.nodup_cons.mp hNd).1 (List.mem_map.mpr ⟨x, hXMem, hXId⟩)
            · exact flatMap_nodup_disjoint inv.wf.queueKeys inv.wf.distinct hOld hKeyMem
                (fun eq => hNeK (congrArg Prod.fst eq)) hXMem (List.mem_cons_self ..) hXId
        refine ⟨⟨st, out⟩, surplus, hFireEq, QueuePhaseLt.ordinary surplus hMSet (fun _ => congrArg (fun jobs => jobs.filter isSourceJob) hCbJ), hWfO, hCfgO.trans inv.cfg,
          ⟨fun e he => by change e ∈ qCb.contexts at he; rw [hCbCtx] at he; change _ < qCb.nextId; rw [hCbNid]; exact inv.cb.keys e he,
           fun it hit => by change _ < qCb.nextId; rw [hCbNid]; exact inv.cb.items it (hSubItems it hit)⟩,
          inv.stateOk, (by unfold PendingHooksOk; change ∀ ev ∈ qCb.pendingHooks.getD [], _; rw [runCallback_pendingHooks hCbRan]; exact inv.pendingHooksOk),
          inv.clientsLe,
          fun cid hP => inv.openClients cid (Nat.lt_of_lt_of_le hP (hOpenLeQ _)),
          fun k => Nat.le_trans (hOpenLeQ k) (inv.openLe k),
          fun it hit msg hB => by change qCb.capture = true ∨ _; rw [hCbCap]; exact inv.noClientlessErr it (hSubItems it hit) msg hB,
          fun it hit c hB => by
            have hC : contextAt out it.context = contextAt q it.context := by unfold contextAt; exact congrArg (fun m => (get m it.context).getD {}) hCbCtx
            rw [hC]; exact inv.cmdsOk it (hSubItems it hit) c hB,
          fun j hj => by
            have hjQ : j ∈ q.jobs := hCbJ ▸ hj
            obtain ⟨hJC, hJS⟩ := inv.jobsOk j hjQ
            have hC : ∀ id, contextAt out id = contextAt q id := fun id => by unfold contextAt; exact congrArg (fun m => (get m id).getD {}) hCbCtx
            exact ⟨fun v hv => by rw [hC]; exact hJC v hv,
              fun b hb => ⟨(hJS b hb).1, fun it hit hId => by rw [hC, hC]; exact (hJS b hb).2 it (hSubItems it hit) hId⟩⟩,
          fun hF => by simp [hNoItem] at hF⟩
      | command cmd =>
        by_cases hDead : (item.client.isSome && (clientAt st item.client).isNone) = true
        · let out := setItems qNum key (prune item.group tail)
          have hFireEq : fireItem p st q key item = .ok ⟨st, out⟩ := by
            unfold fireItem; rw [hPh, hBody]
            simp only [hDead, ↓reduceIte]
            have hDrop : (items qNum key).drop 1 = tail := by unfold items; exact congrArg (List.drop 1) hItems
            simp [hDrop, out, qNum]
          obtain ⟨hWfO, hCfgO⟩ := fireItem_wf_withCommand inv.wf st (by rw [hItems]; rfl) hReady ⟨st, out⟩ hFireEq
            (fun _ fresh command live _ => by exact (live hDead).elim)
          have hPerm0 := queueElems_head_drop (M := M) (hooks := hooks) (rank := rank) inv.wf hItems hReady
          obtain ⟨subP, hSubPerm, hSubPrune⟩ :=
            queueElems_head_prune_sublist (M := M) (hooks := hooks) (rank := rank) inv.wf hItems hReady item.group
          have hSubItems : ∀ it ∈ out.allItems, it ∈ q.allItems := by
            intro it hit
            obtain ⟨e, hE, hIt⟩ := List.mem_flatMap.mp hit
            rcases put_mem_nodup q.queues inv.wf.queueKeys key (prune item.group tail) e hE with rfl | ⟨hOld, _⟩
            · have hInTl : it ∈ tail := by
                unfold prune at hIt; split at hIt
                · exact hIt
                · exact (List.mem_filter.mp hIt).1
              exact List.mem_flatMap.mpr ⟨(key, item :: tail), hKeyMem, List.mem_cons_of_mem item hInTl⟩
            · exact List.mem_flatMap.mpr ⟨e, hOld, hIt⟩
          have hOutEq : queueElems M (ctxRankOf hooks rank) out =
              queueElems M (ctxRankOf hooks rank) (setItems q key (prune item.group tail)) :=
            (queueElems_of_structSame (q2 := setItems q key (prune item.group tail))
              ((wellFormedWith_none_iff out).mpr hWfO)
              ⟨inv.cb.keys, fun it hit => inv.cb.items it (hSubItems it hit)⟩
              ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩).symm
          have hMSet : MSetLt ElemLt (queueElems M (ctxRankOf hooks rank) out) (queueElems M (ctxRankOf hooks rank) q) := by
            rw [hOutEq]
            exact msetLt_of_perm_sublist_replace (rep := []) hPerm0 hSubPrune (by simpa using hSubPerm) (fun _ h => by cases h)
          have hPruneCount : ∀ k, (prune item.group tail).countP (sourceCallbackFor k) = tail.countP (sourceCallbackFor k) := by
            intro k; unfold prune; split
            · rfl
            · rename_i hNe
              have hAuxP : ∀ (xs : List Item), (xs.filter (·.group != item.group)).countP (sourceCallbackFor k) =
                  xs.countP (sourceCallbackFor k) := by
                intro xs
                induction xs with
                | nil => rfl
                | cons x xs' ih =>
                  simp only [List.filter_cons]
                  by_cases hGr : (x.group != item.group) = true
                  · simp only [hGr, ↓reduceIte, List.countP_cons, ih]
                  · have hNotSrc : sourceCallbackFor k x = false := by
                      unfold sourceCallbackFor
                      cases hBx : x.body with
                      | command _ => rfl
                      | callback cb =>
                        cases cb with
                        | sourceComplete _ =>
                          have hGrp0 : x.group = 0 := by simp [Item.group, hBx]
                          have hNe0 : item.group ≠ 0 := fun h0 => hNe (by simp [h0])
                          have hT : (x.group != item.group) = true := by simp [hGrp0, Ne.symm hNe0]
                          exact (hGr hT).elim
                        | _ => rfl
                    simp only [hGr, Bool.false_eq_true, ↓reduceIte, List.countP_cons, hNotSrc, ih]; omega
              exact hAuxP tail
          have hOpen : ∀ k, out.openSources k = q.openSources k := fun k => by
            unfold QueueData.openSources QueueData.allItems
            dsimp only [out, setItems, qNum]; congr 1
            have hNotCb : sourceCallbackFor k item = false := by unfold sourceCallbackFor; rw [hBody]
            obtain ⟨restF, hP1, hP2⟩ := flatMap_put_perm q.queues (fun xs => xs) key (item :: tail) (prune item.group tail) hGet
            change ((put q.queues key (prune item.group tail)).flatMap (fun e => e.2)).countP (sourceCallbackFor k) =
              (q.queues.flatMap (fun e => e.2)).countP (sourceCallbackFor k)
            rw [hP2.countP_eq, hP1.countP_eq, List.cons_append, List.countP_cons, hNotCb]
            simp only [List.countP_append, hPruneCount k, Bool.false_eq_true, ↓reduceIte]; omega
          have hNoItem : itemAt out item.id = none := by
            unfold itemAt
            cases hF : out.queues.findSome? (fun entry => entry.2.find? (·.id == item.id)) with
            | none => rfl
            | some x =>
              exfalso
              obtain ⟨e, hE, hFx⟩ := List.exists_of_findSome?_eq_some hF
              have hXMem := List.mem_of_find?_eq_some hFx
              have hXId : x.id = item.id := by simpa using List.find?_some hFx
              rcases put_mem_nodup q.queues inv.wf.queueKeys key (prune item.group tail) e hE with rfl | ⟨hOld, hNeK⟩
              · have hInTl : x ∈ tail := by
                  unfold prune at hXMem; split at hXMem
                  · exact hXMem
                  · exact (List.mem_filter.mp hXMem).1
                have hNd : ((item :: tail).map Item.id).Nodup :=
                  inv.wf.distinct.sublist ((sublist_flatMap_of_mem Prod.snd hKeyMem).map Item.id)
                exact (List.nodup_cons.mp hNd).1 (List.mem_map.mpr ⟨x, hInTl, hXId⟩)
              · exact flatMap_nodup_disjoint inv.wf.queueKeys inv.wf.distinct hOld hKeyMem
                  (fun eq => hNeK (congrArg Prod.fst eq)) hXMem (List.mem_cons_self ..) hXId
          refine ⟨⟨st, out⟩, surplus, hFireEq, QueuePhaseLt.ordinary surplus hMSet (fun _ => rfl), hWfO, hCfgO.trans inv.cfg,
            ⟨inv.cb.keys, fun it hit => inv.cb.items it (hSubItems it hit)⟩, inv.stateOk, inv.pendingHooksOk, inv.clientsLe,
            fun cid hP => inv.openClients cid (hOpen _ ▸ hP), fun k => hOpen k ▸ inv.openLe k,
            fun it hit msg hB => inv.noClientlessErr it (hSubItems it hit) msg hB,
            fun it hit c hB => inv.cmdsOk it (hSubItems it hit) c hB,
            fun j hj => ⟨(inv.jobsOk j hj).1, fun b hb => ⟨((inv.jobsOk j hj).2 b hb).1,
              fun it hit hId => ((inv.jobsOk j hj).2 b hb).2 it (hSubItems it hit) hId⟩⟩,
            fun hF => by simp [hNoItem] at hF⟩
        · have hLive : ∀ cid, item.client = some cid → (clientAt st (some cid)).isSome = true := by
            intro cid hCl
            rw [hCl] at hDead
            cases hCA : clientAt st (some cid) with
            | none => simp [hCA] at hDead
            | some _ => rfl
          have hWfNum : qNum.WellFormed surplus := (wellFormedWith_none_iff qNum).mp (((wellFormedWith_none_iff q).mpr inv.wf).of_structSame hNumS)
          have hNumElems : queueElems M (ctxRankOf hooks rank) qNum = queueElems M (ctxRankOf hooks rank) q :=
            queueElems_of_structSame ((wellFormedWith_none_iff q).mpr inv.wf) inv.cb hNumS
          obtain ⟨next, newSurplus, hFC, hM, hWfN, hCfgN, hCbN, hStN, hPendN, hClN, hOClN, hOLeN, hNEN, hCN, hJN, hWN⟩ :=
            fireCommand_step_phase (q := qNum) inp hRankLt hRankDec inv.stateOk inv.pendingHooksOk hWfNum (inv.cb.of_structSame hNumS) inv.clientsLe
              inv.openClients inv.openLe hLive hItems hPh hBody inv.noClientlessErr inv.cmdsOk inv.jobsOk
          refine ⟨next, newSurplus, ?_, inv.cfg ▸ hM.changeBefore hNumS.jobs hNumElems, hWfN, hCfgN.trans inv.cfg, hCbN, hStN, hPendN, hClN, hOClN, hOLeN, hNEN, hCN, hJN, ?_⟩
          · unfold fireItem; dsimp only; rw [hPh, hBody]; dsimp only
            have hDeadF : (item.client.isSome && (clientAt st item.client).isNone) = false := by
              cases h : (item.client.isSome && (clientAt st item.client).isNone) <;> simp_all
            change (if (item.client.isSome && (clientAt st item.client).isNone) = true then _ else fireCommand p st qNum key item cmd) = _
            simp only [hDeadF, Bool.false_eq_true, ↓reduceIte]; exact hFC
          · intro hNotProg
            have hWait : (itemAt next.queue item.id).any (·.phase == .waiting) = true := by
              simp only [beq_self_eq_true, Bool.true_and, Bool.not_eq_false'] at hNotProg
              exact hNotProg
            exact hWN hWait

theorem fireItem_step {StateOk : State → Prop} {p : Params} {tree : SourceTree} {hooks : List Bytes}
    {calls : Bytes → Bytes → Prop} {rank : Bytes → Nat} {maxClients : Nat}
    (inp : TermInputs StateOk p tree hooks calls)
    (hRankLt : ∀ h ∈ hooks, rank h < hooks.length)
    (hRankDec : ∀ a ∈ hooks, ∀ b ∈ hooks, calls a b → rank b < rank a)
    {s : QState} {scan : Scan} {key : Option Nat} {item : Item}
    (inv : TermInv (surplus := surplus) StateOk p hooks calls maxClients s scan)
    (hHead : (items s.queue key).head? = some item)
    (hReady : item.phase ≠ .waiting) :
    let M := 50 * (maxClients + 1)
    ∃ next, fireItem p s.state s.queue key item = .ok next ∧
      MSetLt ElemLt (queueElems M (ctxRankOf hooks rank) next.queue) (queueElems M (ctxRankOf hooks rank) s.queue) ∧
      next.queue.WellFormed surplus ∧ next.queue.cfgFinished = true ∧ CtxBound next.queue ∧
      StateOk next.state ∧ PendingHooksOk StateOk next.queue ∧
      next.state.clients.length ≤ maxClients ∧
      (∀ cid, next.queue.openSources (some cid) > 0 → cid < maxClients) ∧
      (∀ k, next.queue.openSources k ≤ 50) ∧
      NoClientlessParseError next.queue ∧
      (∀ it ∈ next.queue.allItems, ∀ c, it.body = .command c → CmdInGraph p hooks calls (contextAt next.queue it.context) c) ∧
      (∀ j ∈ next.queue.jobs, JobOk p hooks calls next.queue j) ∧
      ((item.phase == .fresh && !((itemAt next.queue item.id).any (·.phase == .waiting))) = false →
        next.state = s.state ∧ ∀ k, k ≠ key → items next.queue k = items s.queue k) := by
  obtain ⟨next, newSurplus, ran, rankLt, wf, rest⟩ := fireItem_step_phase inp hRankLt hRankDec inv hHead hReady
  exact ⟨next, ran, rankLt.1, rankLt.2 ▸ wf, rest⟩

end Tmuxspec.Server.Queue
