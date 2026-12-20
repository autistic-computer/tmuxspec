import Tmuxspec.Server.QueueWaitThm
import Tmuxspec.Server.QueueWfBase

namespace Tmuxspec.Server.Queue

open Tmuxspec.Parse (bytes)

theorem bytesLE_refl (a : Bytes) : bytesLE a a = true := by
  induction a with
  | nil => rfl
  | cons x xs ih => simp [bytesLE, ih]

theorem bytesLE_trans (a b c : Bytes) (hab : bytesLE a b = true) (hbc : bytesLE b c = true) :
    bytesLE a c = true := by
  induction a generalizing b c with
  | nil => rfl
  | cons x xs ih =>
    cases b with
    | nil => simp [bytesLE] at hab
    | cons y ys =>
      cases c with
      | nil => simp [bytesLE] at hbc
      | cons z zs =>
        unfold bytesLE at hab hbc ⊢
        by_cases hxy : x = y
        · subst hxy
          simp only [beq_self_eq_true, ↓reduceIte] at hab
          by_cases hyz : x = z
          · subst hyz
            simp only [beq_self_eq_true, ↓reduceIte] at hbc ⊢
            exact ih ys zs hab hbc
          · have hne : (x == z) = false := by simp [hyz]
            simp only [hne, Bool.false_eq_true, ↓reduceIte] at hbc ⊢
            exact hbc
        · have hne1 : (x == y) = false := by simp [hxy]
          simp only [hne1, Bool.false_eq_true, ↓reduceIte] at hab
          by_cases hyz : y = z
          · subst hyz
            simp only [hne1, Bool.false_eq_true, ↓reduceIte]
            exact hab
          · have hne2 : (y == z) = false := by simp [hyz]
            simp only [hne2, Bool.false_eq_true, ↓reduceIte] at hbc
            have hlt1 : x.toNat < y.toNat := by simpa [UInt8.lt_iff_toNat_lt] using hab
            have hlt2 : y.toNat < z.toNat := by simpa [UInt8.lt_iff_toNat_lt] using hbc
            have hlt3 : x.toNat < z.toNat := Nat.lt_trans hlt1 hlt2
            have hxz : x ≠ z := by intro h; subst h; omega
            have hne3 : (x == z) = false := by simp [hxz]
            simp only [hne3, Bool.false_eq_true, ↓reduceIte]
            simpa [UInt8.lt_iff_toNat_lt] using hlt3

theorem bytesLE_total (a b : Bytes) : (bytesLE a b || bytesLE b a) = true := by
  induction a generalizing b with
  | nil => simp [bytesLE]
  | cons x xs ih =>
    cases b with
    | nil => simp [bytesLE]
    | cons y ys =>
      unfold bytesLE
      by_cases hxy : x = y
      · subst hxy
        simp only [beq_self_eq_true, ↓reduceIte]
        exact ih ys
      · have hne1 : (x == y) = false := by simp [hxy]
        have hne2 : (y == x) = false := by simp [Ne.symm hxy]
        simp only [hne1, hne2, Bool.false_eq_true, ↓reduceIte]
        have hneNat : x.toNat ≠ y.toNat := by
          intro h
          apply hxy
          exact UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)
        by_cases hlt : x.toNat < y.toNat
        · have : (x < y) = true := by simpa [UInt8.lt_iff_toNat_lt] using hlt
          simp [this]
        · have hgt : y.toNat < x.toNat := by omega
          have : (y < x) = true := by simpa [UInt8.lt_iff_toNat_lt] using hgt
          simp [this]

theorem isPrefixOf_append_right (a b : Bytes) : a.isPrefixOf (a ++ b) = true := by
  induction a with
  | nil => rfl
  | cons x xs ih => simp [List.isPrefixOf, ih]

theorem isPrefixOf_trans (a b c : Bytes) (hab : a.isPrefixOf b = true) (hbc : b.isPrefixOf c = true) :
    a.isPrefixOf c = true := by
  induction a generalizing b c with
  | nil => rfl
  | cons x xs ih =>
    cases b with
    | nil => simp [List.isPrefixOf] at hab
    | cons y ys =>
      cases c with
      | nil => simp [List.isPrefixOf] at hbc
      | cons z zs =>
        simp only [List.isPrefixOf, Bool.and_eq_true, beq_iff_eq] at hab hbc ⊢
        exact ⟨hab.1.trans hbc.1, ih ys zs hab.2 hbc.2⟩

theorem mapM_except_mem {α β ε : Type} (f : α → Except ε β) (xs : List α) (ys : List β)
    (h : xs.mapM f = .ok ys) : ∀ y ∈ ys, ∃ x ∈ xs, f x = .ok y := by
  induction xs generalizing ys with
  | nil =>
    simp only [List.mapM_nil, Pure.pure, Except.pure, Except.ok.injEq] at h
    subst h
    intro y hy
    cases hy
  | cons x rest ih =>
    simp only [List.mapM_cons, Bind.bind, Except.bind, Pure.pure, Except.pure] at h
    cases hx : f x with
    | error e => simp [hx] at h
    | ok y0 =>
      simp only [hx] at h
      cases hr : rest.mapM f with
      | error e => simp [hr] at h
      | ok ys' =>
        simp only [hr, Except.ok.injEq] at h
        subst h
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact ⟨x, List.mem_cons_self .., hx⟩
        · obtain ⟨x', hx', hfx'⟩ := ih ys' hr y hy'
          exact ⟨x', List.mem_cons_of_mem x hx', hfx'⟩

theorem globPaths_prefix (tree : SourceTree) (trailingSlash directoryOnly : Bool)
    (parts : List (Bytes × Bytes)) (actual : List Bytes) (printed : Bytes) (paths : List Bytes)
    (h : globPaths tree trailingSlash directoryOnly parts actual printed = .ok paths) :
    ∀ f ∈ paths, printed.isPrefixOf f = true := by
  induction parts generalizing actual printed paths with
  | nil =>
    unfold globPaths at h
    dsimp only at h
    split at h
    · injection h with hEq
      subst hEq
      intro f hf
      cases hf
    · injection h with hEq
      subst hEq
      intro f hf
      rw [List.mem_singleton.mp hf]
      exact isPrefixOf_append_right printed _
  | cons pair rest ih =>
    obtain ⟨sep, pat⟩ := pair
    unfold globPaths at h
    dsimp only at h
    split at h
    · simp only [Pure.pure, Except.pure, Except.ok.injEq] at h
      subst h
      intro f hf
      cases hf
    · simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at h
      cases hFilt : (if startsDot pat then bytes "." :: bytes ".." :: tree.children actual else tree.children actual).filterM (matchPathPart tree pat) with
      | error e => rw [hFilt] at h; cases h
      | ok cands =>
        simp only [hFilt] at h
        cases hMap : cands.mapM (fun name => globPaths tree trailingSlash directoryOnly rest (pathPush actual name) (printed ++ sep ++ name)) with
        | error e => rw [hMap] at h; cases h
        | ok lists =>
          simp only [hMap, Except.ok.injEq] at h
          subst h
          intro f hf
          obtain ⟨l, hlMem, hfMem⟩ := List.mem_flatten.mp hf
          obtain ⟨name, _, hGlob⟩ := mapM_except_mem _ cands lists hMap l hlMem
          have hPref := ih (pathPush actual name) (printed ++ sep ++ name) l hGlob f hfMem
          have hBase : printed.isPrefixOf (printed ++ (sep ++ name)) = true :=
            isPrefixOf_append_right printed (sep ++ name)
          rw [List.append_assoc] at hPref
          exact isPrefixOf_trans printed (printed ++ (sep ++ name)) f hBase hPref

theorem sourceTree_glob_sorted (tree : SourceTree) (cwd path : Bytes) (files : List Bytes)
    (h : tree.glob cwd path = .ok files) :
    files.Pairwise (fun a b => bytesLE a b = true) := by
  unfold SourceTree.glob at h
  dsimp only at h
  by_cases hEmpty : path.isEmpty = true
  · simp only [hEmpty, ↓reduceIte] at h
    split at h
    · simp only [Pure.pure, Except.pure, Except.ok.injEq] at h
      subst h
      exact List.pairwise_singleton _ _
    · simp only [Pure.pure, Except.pure, Except.ok.injEq] at h
      subst h
      exact List.Pairwise.nil
  · simp only [hEmpty, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hParts : (pathPatternParts (path.splitOn 47) (if (path.head? == some 47) = true then [] else [47])).isEmpty = true
    · simp only [hParts, ↓reduceIte, Pure.pure, Except.pure, Except.ok.injEq] at h
      subst h
      exact List.pairwise_singleton _ _
    · simp only [hParts, Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind, Pure.pure, Except.pure] at h
      cases hG : globPaths tree (path.getLast? == some 47)
          ((path.getLast? == some 47) && (pathPatternParts (path.splitOn 47) (if (path.head? == some 47) = true then [] else [47])).getLast?.any (hasPathMagic ∘ Prod.snd))
          (pathPatternParts (path.splitOn 47) (if (path.head? == some 47) = true then [] else [47]))
          (if (path.head? == some 47) = true then [] else pathKey cwd)
          (if (path.head? == some 47) = true then [] else cwd) with
      | error e => rw [hG] at h; cases h
      | ok paths =>
        simp only [hG, Except.ok.injEq] at h
        subst h
        exact List.pairwise_mergeSort (le := fun a b => bytesLE a b)
          (fun a b c hab hbc => bytesLE_trans a b c hab hbc)
          (fun a b => bytesLE_total a b)
          paths

theorem sourceTree_glob_relative_prefix (tree : SourceTree) (cwd path : Bytes) (files : List Bytes)
    (hNonEmpty : path.isEmpty = false)
    (hRel : path.head? ≠ some 47)
    (hParts : (pathPatternParts (path.splitOn 47) [47]).isEmpty = false)
    (h : tree.glob cwd path = .ok files) :
    ∀ f ∈ files, cwd.isPrefixOf f = true := by
  have hAbs : (path.head? == some 47) = false := by simp [hRel]
  unfold SourceTree.glob at h
  simp only [hNonEmpty, Bool.false_eq_true, ↓reduceIte, hAbs, hParts,
    Bind.bind, Except.bind, Pure.pure, Except.pure] at h
  cases hG : globPaths tree (path.getLast? == some 47)
      ((path.getLast? == some 47) && (pathPatternParts (path.splitOn 47) [47]).getLast?.any (hasPathMagic ∘ Prod.snd))
      (pathPatternParts (path.splitOn 47) [47]) (pathKey cwd) cwd with
  | error e => simp [hG] at h
  | ok paths =>
    simp only [hG, Except.ok.injEq] at h
    subst h
    intro f hf
    have hfPaths : f ∈ paths := (List.mergeSort_perm paths (fun a b => bytesLE a b)).mem_iff.mp hf
    exact globPaths_prefix tree _ _ _ _ cwd paths hG f hfPaths

theorem sourceMatches_relative_against_cwd_sorted (p : Params) (st : State) (client : Option Nat)
    (cwd path : Bytes) (tree : SourceTree) (files : List Bytes)
    (hNotDash : path ≠ bytes "-")
    (hRel : path.head? ≠ some 47)
    (hCwd : p.cwd st client = some cwd)
    (hTree : p.sourceTree = some tree)
    (hMatch : sourceMatches p st client path = .ok files) :
    sourceMatches p st client path = tree.glob cwd path ∧
    files.Pairwise (fun a b => bytesLE a b = true) ∧
    (path.isEmpty = false → (pathPatternParts (path.splitOn 47) [47]).isEmpty = false →
      ∀ f ∈ files, cwd.isPrefixOf f = true) := by
  have hDash : (path == bytes "-") = false := by simp [hNotDash]
  have hAbs : (path.head? == some 47) = false := by simp [hRel]
  have hEq : sourceMatches p st client path = tree.glob cwd path := by
    unfold sourceMatches
    simp [hDash, hAbs, hCwd, hTree, Bind.bind, Except.bind]
  have hGlob : tree.glob cwd path = .ok files := hEq.symm.trans hMatch
  exact ⟨hEq, sourceTree_glob_sorted tree cwd path files hGlob,
    fun hNE hP => sourceTree_glob_relative_prefix tree cwd path files hNE hRel hP hGlob⟩

theorem sourceMatches_relative_no_cwd_errors (p : Params) (st : State) (client : Option Nat) (path : Bytes)
    (hNotDash : path ≠ bytes "-")
    (hRel : path.head? ≠ some 47)
    (hNoCwd : p.cwd st client = none) :
    sourceMatches p st client path = .error (bytes "source-file cwd unavailable") := by
  have hDash : (path == bytes "-") = false := by simp [hNotDash]
  have hAbs : (path.head? == some 47) = false := by simp [hRel]
  unfold sourceMatches
  simp [hDash, hAbs, hNoCwd, Bind.bind, Except.bind]

theorem sourceMatches_absolute_ignores_cwd_sorted (p : Params) (st : State) (client : Option Nat)
    (path : Bytes) (tree : SourceTree) (files : List Bytes)
    (hAbs : path.head? = some 47)
    (hTree : p.sourceTree = some tree)
    (hMatch : sourceMatches p st client path = .ok files) :
    sourceMatches p st client path = tree.glob [47] path ∧
    files.Pairwise (fun a b => bytesLE a b = true) := by
  have hNotDash : (path == bytes "-") = false := by
    have hDashHead : (bytes "-").head? = some 45 := by decide +kernel
    have : path ≠ bytes "-" := by
      intro h; subst h; rw [hDashHead] at hAbs; cases hAbs
    simp [this]
  have hAbsB : (path.head? == some 47) = true := by simp [hAbs]
  have hEq : sourceMatches p st client path = tree.glob [47] path := by
    unfold sourceMatches
    simp [hNotDash, hAbsB, hTree, Bind.bind, Except.bind]
  exact ⟨hEq, sourceTree_glob_sorted tree [47] path files (hEq.symm.trans hMatch)⟩

theorem sourcePath_honours_F_and_q (p : Params) (st : State) (q : QueueData) (prep : Prepared)
    (raw : Bytes) :
    (∀ expanded, prep.command.has 'F' = true → expand p st q prep raw = .ok expanded →
      sourcePath p st q prep raw =
        (sourceMatches p st prep.client expanded).map fun files =>
          (files, if files.isEmpty && !prep.command.has 'q' then
            some (bytes "No such file or directory: " ++ expanded) else none)) ∧
    (prep.command.has 'F' = false →
      sourcePath p st q prep raw =
        (sourceMatches p st prep.client raw).map fun files =>
          (files, if files.isEmpty && !prep.command.has 'q' then
            some (bytes "No such file or directory: " ++ raw) else none)) := by
  constructor
  · intro expanded hF hExp
    unfold sourcePath
    simp only [hF, ↓reduceIte, Bind.bind, Except.bind, hExp, Pure.pure, Except.pure, Except.map]
  · intro hNoF
    unfold sourcePath
    simp only [hNoF, Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind, Pure.pure, Except.pure, Except.map]

theorem sourceFile_missing_honours_q (p : Params) (st : State) (q : QueueData) (prep : Prepared)
    (raw : Bytes)
    (hDepth : (get q.sourceDepth prep.client).getD 0 < 50)
    (hArgs : prep.command.args = [.text raw])
    (hNoF : prep.command.has 'F' = false)
    (hEmpty : sourceMatches p st prep.client raw = .ok []) :
    let qD := { q with sourceDepth := put q.sourceDepth prep.client ((get q.sourceDepth prep.client).getD 0 + 1) }
    (prep.command.has 'q' = true →
      sourceFile p st q prep = .ok (sourceCompleted p st qD prep prep.parent.id false prep.client, .normal)) ∧
    (prep.command.has 'q' = false →
      sourceFile p st q prep = .ok (sourceCompleted p st
        (error st qD prep.client (some prep.command) (bytes "No such file or directory: " ++ raw))
        prep prep.parent.id true prep.client, .error)) := by
  have hNotGe : ¬((get q.sourceDepth prep.client).getD 0 ≥ 50) := Nat.not_le.mpr hDepth
  constructor
  · intro hQ
    unfold sourceFile
    simp only [hNotGe, ↓reduceIte, hArgs, List.mapM_cons, List.mapM_nil, valueText,
      (sourcePath_honours_F_and_q p st _ prep raw).2 hNoF, hEmpty, Except.map, hQ,
      List.isEmpty_nil, Bool.not_true, Bool.and_false, Bool.false_eq_true,
      Bind.bind, Except.bind, Pure.pure, Except.pure, List.flatMap_cons, List.flatMap_nil,
      List.filterMap_cons, List.filterMap_nil, List.foldl_nil, List.append_nil]
  · intro hNoQ
    unfold sourceFile
    simp only [hNotGe, ↓reduceIte, hArgs, List.mapM_cons, List.mapM_nil, valueText,
      (sourcePath_honours_F_and_q p st _ prep raw).2 hNoF, hEmpty, Except.map, hNoQ,
      List.isEmpty_nil, Bool.not_false, Bool.and_self,
      Bind.bind, Except.bind, Pure.pure, Except.pure, List.flatMap_cons, List.flatMap_nil,
      List.filterMap_cons, List.filterMap_nil, List.foldl_cons, List.foldl_nil, List.append_nil]
    rfl

theorem sourceFile_enqueues_sorted_with_n_and_v (p : Params) (st : State) (q : QueueData) (prep : Prepared)
    (raw : Bytes) (files : List Bytes)
    (hDepth : (get q.sourceDepth prep.client).getD 0 < 50)
    (hArgs : prep.command.args = [.text raw])
    (hNoF : prep.command.has 'F' = false)
    (hFiles : sourceMatches p st prep.client raw = .ok files)
    (hNonEmpty : files.isEmpty = false) :
    let qD := { q with sourceDepth := put q.sourceDepth prep.client ((get q.sourceDepth prep.client).getD 0 + 1) }
    let verbose := !(clientAt st prep.client).any (·.control) && (prep.command.has 'v' || prep.command.verbose)
    sourceFile p st q prep =
      .ok (enqueueJob qD prep false (.source ⟨files, prep.parent.id, prep.command.has 'n', verbose, false⟩)) := by
  have hNotGe : ¬((get q.sourceDepth prep.client).getD 0 ≥ 50) := Nat.not_le.mpr hDepth
  unfold sourceFile
  simp only [hNotGe, ↓reduceIte, hArgs, List.mapM_cons, List.mapM_nil, valueText,
    (sourcePath_honours_F_and_q p st _ prep raw).2 hNoF, hFiles, Except.map, hNonEmpty,
    Bool.false_and, Bool.false_eq_true, Bind.bind, Except.bind, Pure.pure, Except.pure,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.filterMap_cons, List.filterMap_nil,
    List.foldl_nil, List.isEmpty_nil, Bool.not_true]

theorem completeSourceFile_honours_n_v_and_causes (p : Params) (st : State) (prep : Prepared)
    (q : QueueData) (batch : SourceBatch) (path text : Bytes)
    (hNotDash : path ≠ bytes "-")
    (hRead : readSource p st prep.client path = some (.ok text))
    (hNonEmpty : text.isEmpty = false) :
    let parseCtx := p.parseContext st { client := prep.client, current := prep.target } prep.target
    let anchor := (itemAt q batch.tail).getD prep.parent
    let parseCtx := withParseFormat p st q parseCtx prep.client {} (some anchor)
    let parseCtx := { parseCtx with
      file := some path
      firstLine := 1
      flags := { parseCtx.flags with oneGroup := false, parseOnly := batch.parseOnly } }
    let parsed := parseInto p parseCtx q batch.verbose text
    let qVerbose := parsed.2.2.foldl (fun q line => print st q prep.parent.client line) parsed.1
    (∀ message, parsed.2.1 = .error message →
      completeSourceFile p st prep q batch path =
        .ok ({ qVerbose with causes := qVerbose.causes ++ [message] }, { batch with failed := true })) ∧
    (∀ cmds, parsed.2.1 = .ok cmds → batch.parseOnly = true →
      completeSourceFile p st prep q batch path = .ok (qVerbose, batch) ∧
      qVerbose.queues = q.queues ∧ qVerbose.causes = q.causes) := by
  have hDash : (path == bytes "-") = false := by simp [hNotDash]
  have hPrintQ : ∀ (lines : List Bytes) (d : QueueData),
      (lines.foldl (fun d line => print st d prep.parent.client line) d).queues = d.queues ∧
      (lines.foldl (fun d line => print st d prep.parent.client line) d).causes = d.causes := by
    intro lines
    induction lines with
    | nil => intro d; exact ⟨rfl, rfl⟩
    | cons l ls ih =>
      intro d
      simp only [List.foldl_cons]
      have hOne : (print st d prep.parent.client l).queues = d.queues ∧
          (print st d prep.parent.client l).causes = d.causes := by
        unfold print reply
        cases (clientAt st prep.parent.client).bind (printStream st) with
        | none =>
          by_cases hC : d.capture = true
          · cases prep.parent.client <;> simp [hC]
            split <;> exact ⟨rfl, rfl⟩
          · simp [hC]
        | some s =>
          by_cases hC : d.capture = true
          · cases prep.parent.client <;> simp [hC, emit]
            split <;> exact ⟨rfl, rfl⟩
          · simp [hC, emit]
      exact ⟨(ih _).1.trans hOne.1, (ih _).2.trans hOne.2⟩
  constructor
  · intro message hErr
    unfold completeSourceFile
    simp only [hDash, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hRead, hNonEmpty]
    rw [hErr]
    rfl
  · intro cmds hOk hParseOnly
    refine ⟨?_, ?_, ?_⟩
    · unfold completeSourceFile
      simp only [hDash, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hRead, hNonEmpty]
      rw [hOk]
      simp only [hParseOnly, ↓reduceIte, Pure.pure, Except.pure]
    · exact (hPrintQ _ _).1
    · exact (hPrintQ _ _).2

theorem sourceCompleted_marks_failure_and_inserts_callback (p : Params) (st : State) (q : QueueData)
    (prep : Prepared) (tail : Nat) (failed : Bool) (client : Option Nat)
    (hCfg : q.cfgFinished = true) :
    let qFail := if !failed then q else
      match prep.client with
      | some id => if (clientAt st prep.client).any (·.session.isNone) then setRetval q id 1 else q
      | none => if p.literalCaller then { q with cliSourceFailed := true } else q
    sourceCompleted p st q prep tail failed client =
      (insertAfter qFail tail client 0 [.callback (.sourceComplete prep.client)]).1 := by
  unfold sourceCompleted
  simp only [hCfg, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rfl

theorem runCallback_sourceComplete_reports_causes_and_decrements_depth (p : Params) (st : State)
    (q : QueueData) (item : Item) (client : Option Nat) :
    let qPrinted := q.causes.foldl (fun q cause =>
      if (clientAt st item.client).any (·.control) then
        controlLine q item.client (bytes "%config-error " ++ cause)
      else print st q item.client cause) q
    runCallback p st q item (.sourceComplete client) =
      .ok { qPrinted with
        causes := []
        sourceDepth := put qPrinted.sourceDepth client ((get qPrinted.sourceDepth client).getD 0 - 1) } := by
  rfl

theorem sourceFile_depth_50_errors (p : Params) (st : State) (q : QueueData) (prep : Prepared)
    (hDepth : (get q.sourceDepth prep.client).getD 0 ≥ 50) :
    sourceFile p st q prep =
      .ok (error st q prep.client (some prep.command) (bytes "too many nested files"), .error) := by
  unfold sourceFile
  simp [hDepth, Pure.pure, Except.pure]

theorem parseInto_verbose_false (p : Params) (ctx : Parse.Ctx) (q : QueueData) (text : Bytes) :
    (parseInto p ctx q false text).2.2 = [] := by
  unfold parseInto parseText
  dsimp only
  split
  · rfl
  · split
    · rfl
    · rfl

def selfSourceCmd (path : Bytes) : Command :=
  { argv := [bytes "source-file", path]
    group := 1
    line := 1
    flags := []
    args := [.text path]
    file := none
    verbose := false
    parsed := none }

theorem selfSourceCmd_nameStr (path : Bytes) :
    String.fromUTF8! ⟨(selfSourceCmd path).name.toArray⟩ = "source-file" := by
  have h : String.fromUTF8! ⟨(bytes "source-file").toArray⟩ = "source-file" := by decide +kernel
  exact h

theorem map_phase_of_ne (l : List Item) (id : Nat) (ph : Phase) (h : ∀ r ∈ l, r.id ≠ id) :
    l.map (fun it => if it.id == id then { it with phase := ph } else it) = l := by
  induction l with
  | nil => rfl
  | cons r rs ih =>
    have hne : (r.id == id) = false := by simp [h r (List.mem_cons_self ..)]
    simp only [List.map_cons, hne, Bool.false_eq_true, ↓reduceIte]
    congr 1
    exact ih (fun x hx => h x (List.mem_cons_of_mem r hx))

theorem selfSourceCmd_flags (path : Bytes) :
    (selfSourceCmd path).has 'F' = false ∧
    (selfSourceCmd path).has 'q' = false ∧
    (selfSourceCmd path).has 'n' = false ∧
    (selfSourceCmd path).has 'v' = false :=
  ⟨rfl, rfl, rfl, rfl⟩

def QueueData.SourceDepthCovers (q : QueueData) : Prop :=
  ∀ key, q.openSources key ≤ (get q.sourceDepth key).getD 0

theorem QueueData.WellFormed.sourceDepthCovers {q : QueueData} {surplus : Option Nat → Nat}
    (wf : q.WellFormed surplus) : q.SourceDepthCovers := by
  intro owner
  rw [wf.sourceDepth]
  exact Nat.le_add_right ..

theorem sourceFile_startup_spec {p : Params} {st : State} {q out : QueueData}
    {prep : Prepared} {disp : Disposition} (startup : q.cfgFinished = false)
    (ran : sourceFile p st q prep = .ok (out, disp)) :
    out.cfgFinished = false ∧ (q.SourceDepthCovers → out.SourceDepthCovers) ∧
      out.queues = q.queues ∧ out.eventWaiters = q.eventWaiters ∧
      (∀ key, (get q.sourceDepth key).getD 0 ≤ (get out.sourceDepth key).getD 0) ∧
      let depth := (get q.sourceDepth prep.client).getD 0
      (depth ≥ 50 ∧ out.sourceDepth = q.sourceDepth ∧ out.jobs = q.jobs ∧ disp = .error) ∨
      (depth < 50 ∧ out.sourceDepth = put q.sourceDepth prep.client (depth + 1) ∧
        (out.jobs = q.jobs ∨ ∃ job batch, out.jobs = q.jobs ++ [job] ∧ job.work = .source batch)) := by
  unfold sourceFile at ran
  dsimp only at ran
  split at ran
  · rename_i limit
    simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ran
    obtain ⟨rfl, rfl⟩ := ran
    have same := error_structSame st q prep.client (some prep.command) (bytes "too many nested files")
    refine ⟨same.cfgFinished.trans startup, ?_, same.queues, same.eventWaiters,
      fun key => by simp only [same.depth, Nat.le_refl], Or.inl ⟨limit, same.depth, same.jobs, rfl⟩⟩
    intro covers key
    simpa [QueueData.openSources, QueueData.allItems, same.queues, same.jobs, same.depth] using covers key
  · rename_i below
    let raised : QueueData :=
      { q with sourceDepth := put q.sourceDepth prep.client ((get q.sourceDepth prep.client).getD 0 + 1) }
    change Except.bind (prep.command.args.mapM fun arg => sourcePath p st raised prep (valueText arg)) _ = _ at ran
    cases paths : prep.command.args.mapM (fun arg => sourcePath p st raised prep (valueText arg)) with
    | error why => simp [paths, Except.bind] at ran
    | ok pathsValue =>
      let files := pathsValue.flatMap Prod.fst
      let errors := pathsValue.filterMap Prod.snd
      let data := errors.foldl (fun d msg => error st d prep.client (some prep.command) msg) raised
      have same : StructSame raised data :=
        foldl_structSame errors _ raised (fun d msg => error_structSame st d prep.client (some prep.command) msg)
      have config : data.cfgFinished = false := same.cfgFinished.trans startup
      have raisedDepth (key : Option Nat) :
          (get data.sourceDepth key).getD 0 =
            (get q.sourceDepth key).getD 0 + (if prep.client == key then 1 else 0) := by
        rw [same.depth]
        by_cases owner : prep.client = key
        · simp [raised, owner, get_put_same]
        · simp [raised, get_put_diff _ _ _ _ owner, owner]
      let failed := !errors.isEmpty
      let verbose := !(clientAt st prep.client).any (·.control) && (prep.command.has 'v' || prep.command.verbose)
      let batch : SourceBatch := ⟨files, prep.parent.id, prep.command.has 'n', verbose, failed⟩
      simp only [paths, Except.bind] at ran
      change (if files.isEmpty then
        .ok (sourceCompleted p st data prep prep.parent.id failed prep.client, if failed then .error else .normal)
        else .ok (enqueueJob data prep false (.source batch))) = Except.ok (out, disp) at ran
      have result :
          (if files.isEmpty then
            .ok (data, if failed then .error else .normal)
          else .ok (enqueueJob data prep false (.source batch))) =
            (Except.ok (out, disp) : Except Bytes (QueueData × Disposition)) := by
        simpa only [sourceCompleted, config, Bool.not_false, ↓reduceIte] using ran
      split at result
      · simp only [Except.ok.injEq, Prod.mk.injEq] at result
        obtain ⟨rfl, _⟩ := result
        refine ⟨config, ?_, same.queues, same.eventWaiters, fun key => by rw [raisedDepth]; omega,
          Or.inr ⟨Nat.lt_of_not_ge below, same.depth, Or.inl same.jobs⟩⟩
        intro covers key
        rw [raisedDepth]
        have live : data.openSources key = q.openSources key := by
          simp [QueueData.openSources, QueueData.allItems, same.queues, same.jobs, raised]
        rw [live]
        exact Nat.le_trans (covers key) (Nat.le_add_right ..)
      · simp only [Except.ok.injEq] at result
        cases result
        let job : Job := ⟨data.nextId, prep, false, .source batch⟩
        have appended : (enqueueJob data prep false (.source batch)).1.jobs = q.jobs ++ [job] :=
          congrArg (· ++ [job]) same.jobs
        refine ⟨config, ?_, same.queues, same.eventWaiters,
          fun key => by change _ ≤ (get data.sourceDepth key).getD 0; rw [raisedDepth]; omega,
          Or.inr ⟨Nat.lt_of_not_ge below, same.depth, Or.inr ⟨job, batch, appended, rfl⟩⟩⟩
        intro covers key
        change (data.jobs ++ [job]).countP (sourceJobFor key) +
          data.allItems.countP (sourceCallbackFor key) ≤ (get data.sourceDepth key).getD 0
        have covered := covers key
        unfold QueueData.openSources at covered
        have sameItems : data.allItems = q.allItems := by simp [QueueData.allItems, same.queues, raised]
        have sameJobs : data.jobs = q.jobs := same.jobs
        rw [raisedDepth, List.countP_append, sameJobs, sameItems]
        by_cases owner : (prep.client == key) = true
        · have counted := List.countP_cons_of_pos (l := []) (p := sourceJobFor key) (a := job) owner
          rw [counted, ite_eq_left owner]
          simp only [List.countP_nil, Nat.zero_add]
          omega
        · have counted := List.countP_cons_of_neg (l := []) (p := sourceJobFor key) (a := job) owner
          rw [counted, ite_eq_right owner]
          simp only [List.countP_nil, Nat.add_zero]
          exact covered

theorem sourceFile_startup_depth_covers {p : Params} {st : State} {q out : QueueData}
    {prep : Prepared} {disp : Disposition} (startup : q.cfgFinished = false)
    (covers : q.SourceDepthCovers) (ran : sourceFile p st q prep = .ok (out, disp)) :
    out.cfgFinished = false ∧ out.SourceDepthCovers ∧
      ∀ key, (get q.sourceDepth key).getD 0 ≤ (get out.sourceDepth key).getD 0 :=
  let spec := sourceFile_startup_spec startup ran
  ⟨spec.1, spec.2.1 covers, spec.2.2.2.2.1⟩

structure SelfSourceCommand (path : Bytes) (cmd : Command) : Prop where
  name : cmd.name = bytes "source-file"
  flags : cmd.flags = []
  args : cmd.args = [.text path]
  verbose : cmd.verbose = false

def sourceLimitCause (cmd : Command) : Bytes :=
  (cmd.file.map (fun file => file ++ bytes s!":{cmd.line}: ")).getD [] ++ bytes "too many nested files"

theorem sourceFile_self_recursion_terminates (p : Params) (st : State) (path text : Bytes)
    (item0 : Item) (cmd0 : Command) (q : QueueData) (f depth : Nat) (finished : Bool)
    (hClients : st.clients = [])
    (hNotDash : path ≠ bytes "-")
    (hTextNonEmpty : text.isEmpty = false)
    (hChoose : ∀ id, p.chooseJob [id] = some id)
    (hMeta : (p.metadata (bytes "source-file")).targetClient = none ∧
      (p.metadata (bytes "source-file")).source = none ∧
      (p.metadata (bytes "source-file")).afterHook = false)
    (hTarget : ∀ inv, inv.client = none →
      ∃ t, targetFor p (toFind p.given st) inv none (selfSourceCmd path) (p.metadata (bytes "source-file")).target =
        .ok (t, none, false))
    (hMatch : sourceMatches p st none path = .ok [path])
    (hRead : readSource p st none path = some (.ok text))
    (hParse : ∀ ctx d, ctx.file = some path → ctx.flags.oneGroup = false →
      ctx.flags.parseOnly = false → ∃ cmd, (parseInto p ctx d false text).2.1 = .ok [cmd] ∧
        SelfSourceCommand path cmd)
    (hNoCmdErr : ∀ cur, hookOption st cur (bytes "command-error") = none)
    (hQueues : q.queues = [(none, [item0])])
    (hJobs : q.jobs = [])
    (hCfg : q.cfgFinished = finished)
    (hCapture : q.capture = false)
    (hCauses : q.causes = [])
    (hEvW : q.eventWaiters = [])
    (hDepth : (get q.sourceDepth none).getD 0 = depth) (hDepthLe : depth ≤ 50)
    (hItem0 : item0.client = none ∧ item0.phase = .fresh ∧ item0.body = .command cmd0)
    (hShape0 : SelfSourceCommand path cmd0)
    (hBound0 : item0.id < q.nextId)
    (hFuel : p.fuel = f + ((if finished then 4 else 3) * (50 - depth)) + 3) :
    ∃ (final : QState) (capped : Command),
      (if depth = 50 then capped = cmd0
        else ∃ ctx d, ctx.file = some path ∧ ctx.flags.oneGroup = false ∧ ctx.flags.parseOnly = false ∧
          (parseInto p ctx d false text).2.1 = .ok [capped]) ∧
      SelfSourceCommand path capped ∧
      run p ⟨st, q⟩ = .done final ∧
      (get final.queue.sourceDepth none).getD 0 = (if finished then depth else 50) ∧
      final.queue.output = q.output ++
        (if finished then [⟨none, .server, bytes "message: " ++ sourceLimitCause capped⟩] else []) ∧
      final.queue.queues = [(none, [])] ∧
      final.queue.jobs = [] ∧ final.queue.cfgFinished = finished ∧
      final.queue.causes = (if finished then [] else [sourceLimitCause capped]) ∧
      final.queue.SourceDepthCovers := by
  have hStart : startScan st = ⟨[none], false⟩ := by simp [startScan, hClients]
  have hSrvCl : (toFind p.given st).clients = [] := by simp [toFind, hClients]
  have hCurCl : ∀ cur, Find.Resolution.currentClient (toFind p.given st) ⟨none, cur⟩ = none := by
    intro cur
    unfold Find.Resolution.currentClient
    cases Find.Resolution.bestSession (toFind p.given st) {} (fun _ => true) <;>
      simp [Find.Resolution.bestClient, hSrvCl]
  have hFindCl : ∀ cur, Find.findClient (toFind p.given st) ⟨none, cur⟩ none = none := by
    intro cur; unfold Find.findClient; exact hCurCl cur
  obtain ⟨hPF, hPW, hPC⟩ := phase_ne_waiting
  have hDash : (path == bytes "-") = false := by simp [hNotDash]
  have hApplyNoop : ∀ (d : QueueData) (prep : Prepared) (res : Disposition),
      d.eventWaiters = [] →
      applyHooks p st d prep (p.metadata (bytes "source-file")) res = .ok d := by
    intro d prep res hEW
    unfold applyHooks
    cases res with
    | normal => simp [hMeta.2.2]
    | wait => simp [hMeta.2.2]
    | error =>
      have hErrEq : (Disposition.error == Disposition.error) = true := rfl
      simp only [hErrEq, ↓reduceIte]
      unfold fireCommandHook insertHook
      by_cases hNH : (contextAt d prep.parent.context).noHooks = true
      · simp [hNH, Pure.pure, Except.pure, Bind.bind, Except.bind]
      · simp only [hNH, Bool.false_eq_true, ↓reduceIte, hNoCmdErr, Pure.pure, Except.pure,
          Bind.bind, Except.bind]
        split
        · rfl
        · unfold notifyEventWaiters
          simp only [hEW, List.foldlM_nil, Bind.bind, Except.bind, Pure.pure, Except.pure, List.reverse_nil]
          cases d; simp_all
  let parsedFrom := fun capped => ∃ ctx d, ctx.file = some path ∧ ctx.flags.oneGroup = false ∧
    ctx.flags.parseOnly = false ∧ (parseInto p ctx d false text).2.1 = .ok [capped]
  have hPruneRest : ∀ (group : Nat) (rest : List Item), (∀ r ∈ rest, r.group = 0) →
      prune group rest = rest := by
    intro group rest hG
    by_cases hZero : group = 0
    · simp [prune, hZero]
    · have hG0 : (group == 0) = false := by simp [hZero]
      simp only [prune, hG0, Bool.false_eq_true, ↓reduceIte]
      apply List.filter_eq_self.mpr
      intro r hr
      simp [hG r hr, Ne.symm hZero]
  have hTargetFor : ∀ inv cmd, inv.client = none → SelfSourceCommand path cmd →
      ∃ t, targetFor p (toFind p.given st) inv none cmd (p.metadata (bytes "source-file")).target =
        .ok (t, none, false) := by
    intro inv cmd hInv shape
    obtain ⟨t, ht⟩ := hTarget inv hInv
    refine ⟨t, ?_⟩
    unfold targetFor at ht ⊢
    cases atTarget : (p.metadata (bytes "source-file")).target <;>
      simpa [atTarget, Command.flag, shape.flags, selfSourceCmd] using ht
  have hRec : ∀ (n : Nat) (d : QueueData) (item : Item) (cmd : Command) (rest : List Item),
      (get d.sourceDepth none).getD 0 = 50 - n →
      n ≤ 50 →
      d.queues = [(none, item :: rest)] →
      d.jobs = [] →
      d.cfgFinished = finished →
      d.capture = false →
      d.causes = [] →
      d.eventWaiters = [] →
      item.client = none →
      item.phase = .fresh →
      item.body = .command cmd →
      SelfSourceCommand path cmd →
      (∀ r ∈ rest, r.group = 0) →
      (∀ x ∈ item :: rest, x.id < d.nextId) →
      (∀ r ∈ rest, r.id ≠ item.id) →
      ∃ (dEnd : QueueData) (capped : Command),
        (if n = 0 then capped = cmd else parsedFrom capped) ∧ SelfSourceCommand path capped ∧
        (∀ k, drain p (k + ((if finished then 4 else 3) * n + 1)) ⟨st, d⟩ ⟨[none], false⟩ =
          drain p k ⟨st, dEnd⟩ ⟨[none], true⟩) ∧
        dEnd.queues = [(none, rest)] ∧
        dEnd.jobs = [] ∧
        dEnd.cfgFinished = finished ∧
        dEnd.capture = false ∧
        dEnd.causes = (if finished then [] else [sourceLimitCause capped]) ∧
        dEnd.eventWaiters = [] ∧
        (get dEnd.sourceDepth none).getD 0 = (if finished then 50 - n else 50) ∧
        dEnd.output = d.output ++
          (if finished then [⟨none, .server, bytes "message: " ++ sourceLimitCause capped⟩] else []) := by
    intro n
    induction n with
    | zero =>
      intro d item cmd rest hDep _ hDQ hDJ hDCfg hDCap hDCaus hDEW hICl hIPh hIBod shape hRestG hBound hNotIn
      have hDep50 : (get d.sourceDepth none).getD 0 ≥ 50 := by omega
      have hAct : action p d ⟨[none], false⟩ = .fire none item [none] := by
        unfold action; simp [items, hDQ, get, hIPh, hPF]
      let dNum := numbered d
      have hInvCl : (invocationFor p st dNum item).client = none := by
        unfold invocationFor; simp only [hICl]; split <;> simp [Option.orElse, hCurCl]
      obtain ⟨t, hTarg⟩ := hTargetFor (invocationFor p st dNum item) cmd hInvCl shape
      let prep0 : Prepared := ⟨none, none, t, item, cmd⟩
      have hPrep : prepare p st dNum item cmd (p.metadata (bytes "source-file")) =
          .ok (dNum, prep0, invocationFor p st dNum item, false) := by
        unfold prepare; dsimp only
        have hTC := hMeta.1; have hSrc := hMeta.2.1
        have hSrcEq : targetFor p (toFind p.given st) (invocationFor p st dNum item) none cmd none =
            .ok ((Find.fromClient (toFind p.given st) none {}).getD {}, none, false) := rfl
        simp only [hTC, Option.bind_none, hInvCl, hFindCl, Option.isSome_none, Bool.false_and,
          Bool.false_eq_true, ↓reduceIte, hSrc, hSrcEq, Pure.pure, Except.pure, Bind.bind,
          Except.bind, Option.elim_none, hTarg, prep0]
      let dErr := error st dNum none (some cmd) (bytes "too many nested files")
      have hErrOut : dErr = { dNum with
          output := d.output ++
            (if finished then [⟨none, .server, bytes "message: " ++ sourceLimitCause cmd⟩] else [])
          causes := if finished then [] else [sourceLimitCause cmd] } := by
        cases finished <;> simp [dErr, error, reply, hDCap, hDCfg, emit, dNum, numbered,
          sourceLimitCause, hDCaus]
      have hPlan : plan p st dNum prep0 = .ok (.complete dErr .error) := by
        unfold plan
        dsimp only
        rw [show prep0.command.name = (selfSourceCmd path).name from shape.name, selfSourceCmd_nameStr path]
        rw [sourceFile_depth_50_errors p st dNum prep0 hDep50]
        rfl
      have hFire : fireItem p st d none item = .ok ⟨st, setItems dErr none rest⟩ := by
        unfold fireItem
        simp only [hIPh, hIBod, hICl, Option.isSome_none, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        unfold fireCommand; dsimp only
        have hG0 : guard p st dNum item.client "begin" (contextAt dNum item.context).control = dNum := by
          simp [hICl, guard]
        have hName := shape.name
        change Except.bind (prepare p st (guard p st dNum item.client "begin" (contextAt dNum item.context).control) item cmd (p.metadata cmd.name)) _ = _
        rw [hG0, hName, hPrep]
        simp only [Except.bind, Bool.false_eq_true, ↓reduceIte, hPlan, enact]
        unfold finish
        have hErrEW : dErr.eventWaiters = [] := by rw [hErrOut]; exact hDEW
        rw [hApplyNoop dErr prep0 .error hErrEW]
        have hErrEq : (Disposition.error == Disposition.error) = true := rfl
        simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, Except.map, prep0, hICl, hErrEq, ↓reduceIte]
        have hG2 : guard p st dErr none "error" (contextAt dErr item.context).control = dErr := rfl
        have hErrQ : dErr.queues = [(none, item :: rest)] := by rw [hErrOut]; exact hDQ
        simp only [hG2, items, hErrQ, get, List.find?_cons, beq_self_eq_true, Option.map_some,
          Option.getD_some, List.drop_succ_cons, List.drop_zero, hPruneRest cmd.group rest hRestG]
      let dOut := setItems dErr none rest
      have hOutQ : dOut.queues = [(none, rest)] := by
        have hErrQ : dErr.queues = [(none, item :: rest)] := by rw [hErrOut]; exact hDQ
        simp [dOut, setItems, hErrQ, put]
      have hNotWait : (itemAt dOut item.id).any (·.phase == .waiting) = false := by
        have hNone : rest.find? (·.id == item.id) = none := by
          apply List.find?_eq_none.mpr
          intro r hr
          simp [hNotIn r hr]
        simp [itemAt, hOutQ, hNone]
      have hAdv : advance p ⟨st, d⟩ (action p d ⟨[none], false⟩) ⟨[none], false⟩ =
          .ok (⟨st, dOut⟩, ⟨[none], true⟩) := by
        rw [hAct]
        unfold advance; dsimp only
        change (match fireItem p st d none item with | _ => _) = _
        rw [hFire]
        change (Except.ok (QState.mk st dOut, Scan.mk [none] (false || (item.phase == .fresh && !((itemAt dOut item.id).any (·.phase == .waiting))))) : Except Result _) = _
        rw [hNotWait, hIPh]; rfl
      refine ⟨dOut, cmd, by simp, shape, ?_, hOutQ, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro k
        change drain p (k + 1) ⟨st, d⟩ ⟨[none], false⟩ = drain p k ⟨st, dOut⟩ ⟨[none], true⟩
        simp only [drain, hAdv]
      · simp [dOut, setItems, hErrOut, dNum, numbered, hDJ]
      · simp [dOut, setItems, hErrOut, dNum, numbered, hDCfg]
      · simp [dOut, setItems, hErrOut, dNum, numbered, hDCap]
      · simp [dOut, setItems, hErrOut, dNum, numbered, hDCaus]
      · simp [dOut, setItems, hErrOut, dNum, numbered, hDEW]
      · cases finished <;> simp [dOut, setItems, hErrOut, dNum, numbered, hDep]
      · simp [dOut, setItems, hErrOut]
    | succ m ih =>
      intro d item cmd rest hDep hLe hDQ hDJ hDCfg hDCap hDCaus hDEW hICl hIPh hIBod shape hRestG hBound hNotIn
      have hDepLt : (get d.sourceDepth none).getD 0 < 50 := by omega
      have hAct1 : action p d ⟨[none], false⟩ = .fire none item [none] := by
        unfold action; simp [items, hDQ, get, hIPh, hPF]
      let dNum := numbered d
      have hInvCl : (invocationFor p st dNum item).client = none := by
        unfold invocationFor; simp only [hICl]; split <;> simp [Option.orElse, hCurCl]
      obtain ⟨t, hTarg⟩ := hTargetFor (invocationFor p st dNum item) cmd hInvCl shape
      let prep0 : Prepared := ⟨none, none, t, item, cmd⟩
      have hPrep : prepare p st dNum item cmd (p.metadata (bytes "source-file")) =
          .ok (dNum, prep0, invocationFor p st dNum item, false) := by
        unfold prepare; dsimp only
        have hTC := hMeta.1; have hSrc := hMeta.2.1
        have hSrcEq : targetFor p (toFind p.given st) (invocationFor p st dNum item) none cmd none =
            .ok ((Find.fromClient (toFind p.given st) none {}).getD {}, none, false) := rfl
        simp only [hTC, Option.bind_none, hInvCl, hFindCl, Option.isSome_none, Bool.false_and,
          Bool.false_eq_true, ↓reduceIte, hSrc, hSrcEq, Pure.pure, Except.pure, Bind.bind,
          Except.bind, Option.elim_none, hTarg, prep0]
      let dDepth : QueueData := { dNum with sourceDepth := put d.sourceDepth none ((get d.sourceDepth none).getD 0 + 1) }
      let job0 : Job := ⟨d.nextId, prep0, false, .source ⟨[path], item.id, false, false, false⟩⟩
      let dJob : QueueData := { dDepth with nextId := d.nextId + 1, jobs := [job0] }
      have hPlan1 : plan p st dNum prep0 = .ok (.complete dJob .wait) := by
        unfold plan
        dsimp only
        rw [show prep0.command.name = (selfSourceCmd path).name from shape.name, selfSourceCmd_nameStr path]
        have hNoFlag : ∀ ch, cmd.has ch = false := by intro ch; simp [Command.has, shape.flags]
        rw [sourceFile_enqueues_sorted_with_n_and_v p st dNum prep0 path [path] hDepLt
          shape.args (hNoFlag 'F') hMatch rfl]
        have hNoN := hNoFlag 'n'
        have hNoV := hNoFlag 'v'
        have hNoVerb := shape.verbose
        simp [enqueueJob, hDJ, dJob, dDepth, job0, dNum, numbered, clientAt, prep0,
          hNoN, hNoV, hNoVerb, Except.map]
      let dWait := changePhase dJob item.id .waiting
      have hFire1 : fireItem p st d none item = .ok ⟨st, dWait⟩ := by
        unfold fireItem
        simp only [hIPh, hIBod, hICl, Option.isSome_none, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        unfold fireCommand; dsimp only
        have hG0 : guard p st dNum item.client "begin" (contextAt dNum item.context).control = dNum := by
          simp [hICl, guard]
        have hName := shape.name
        change Except.bind (prepare p st (guard p st dNum item.client "begin" (contextAt dNum item.context).control) item cmd (p.metadata cmd.name)) _ = _
        rw [hG0, hName, hPrep]
        simp only [Except.bind, Bool.false_eq_true, ↓reduceIte, hPlan1, enact]
        unfold finish
        have hJobEW : dJob.eventWaiters = [] := hDEW
        rw [hApplyNoop dJob prep0 .wait hJobEW]
        simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, Except.map, prep0, hICl]
        rfl
      have hRestMapWait : rest.map (fun it => if it.id == item.id then { it with phase := .waiting } else it) = rest :=
        map_phase_of_ne rest item.id .waiting hNotIn
      have hWaitQ : dWait.queues = [(none, { item with phase := .waiting } :: rest)] := by
        simp only [dWait, changePhase, dJob, dDepth, dNum, numbered, hDQ, List.map_cons, List.map_nil,
          beq_self_eq_true, ↓reduceIte, hRestMapWait]
      have hIsWait : (itemAt dWait item.id).any (·.phase == .waiting) = true := by
        simp [itemAt, hWaitQ]
      have hAdv1 : advance p ⟨st, d⟩ (action p d ⟨[none], false⟩) ⟨[none], false⟩ =
          .ok (⟨st, dWait⟩, ⟨[none], false⟩) := by
        rw [hAct1]
        unfold advance; dsimp only
        change (match fireItem p st d none item with | _ => _) = _
        rw [hFire1]
        change (Except.ok (QState.mk st dWait, Scan.mk [none] (false || (item.phase == .fresh && !((itemAt dWait item.id).any (·.phase == .waiting))))) : Except Result _) = _
        rw [hIsWait]; simp
      have hAct2 : action p dWait ⟨[none], false⟩ = .complete job0 := by
        unfold action
        have hWaitJ : dWait.jobs = [job0] := rfl
        simp [items, hWaitQ, get, hWaitJ, hChoose]
      let dNoJob : QueueData := { dWait with jobs := [] }
      have hFilterJob : dWait.jobs.filter (·.id != job0.id) = [] := by
        change [job0].filter (·.id != job0.id) = []
        simp
      let parseCtx0 := p.parseContext st { client := none, current := t } t
      let anchor0 := (itemAt dNoJob item.id).getD item
      let parseCtx1 := withParseFormat p st dNoJob parseCtx0 none {} (some anchor0)
      let parseCtx2 := { parseCtx1 with
        file := some path
        firstLine := 1
        flags := { parseCtx1.flags with oneGroup := false, parseOnly := false } }
      let parsedRes := parseInto p parseCtx2 dNoJob false text
      obtain ⟨childCmd, hParsedOk, hChildShape⟩ := hParse parseCtx2 dNoJob rfl rfl rfl
      have hLastParsed (capped : Command) (origin : if m = 0 then capped = childCmd else parsedFrom capped) :
          parsedFrom capped := by
        by_cases empty : m = 0
        · have eq : capped = childCmd := by simpa [empty] using origin
          exact ⟨parseCtx2, dNoJob, rfl, rfl, rfl, eq ▸ hParsedOk⟩
        · simpa [empty] using origin
      have hParsedVerb : parsedRes.2.2 = [] := parseInto_verbose_false p parseCtx2 dNoJob text
      let dP : QueueData := parsedRes.1
      have hDPQ : dP.queues = [(none, { item with phase := .waiting } :: rest)] := hWaitQ
      have hDPNext : dP.nextId = d.nextId + 1 := rfl
      have hDPDepth : dP.sourceDepth = put d.sourceDepth none ((get d.sourceDepth none).getD 0 + 1) := rfl
      have hDPCfg : dP.cfgFinished = finished := hDCfg
      have hDPCap : dP.capture = false := hDCap
      have hDPCaus : dP.causes = [] := hDCaus
      have hDPEW : dP.eventWaiters = [] := hDEW
      have hDPOut : dP.output = d.output := rfl
      have hDPJobs : dP.jobs = [] := rfl
      let ctxNew : Context :=
        { (itemAt dP item.id).map (fun it => contextAt dP it.context) |>.getD {} with
          current := validCurrent (toFind p.given st) t
          savedTarget := saveContextTarget st (validCurrent (toFind p.given st) t)
          formats := [(bytes "current_file", path)] }
      let fc := freshContext dP ctxNew
      let ins1 := insertAfter fc.1 item.id none fc.2 [.command childCmd]
      let childItem : Item := ⟨d.nextId + 2, .command childCmd, d.nextId + 1, none, .fresh⟩
      have hFcQ : fc.1.queues = [(none, { item with phase := .waiting } :: rest)] := hDPQ
      have hFcNext : fc.1.nextId = d.nextId + 2 := rfl
      have hFc2 : fc.2 = d.nextId + 1 := rfl
      have hIns1 : ins1 = (setItems { fc.1 with nextId := d.nextId + 3 } none ({ item with phase := .waiting } :: childItem :: rest), d.nextId + 2) := by
        unfold ins1 insertAfter
        simp only [hFcQ, List.find?, List.any_cons, List.any_nil, beq_self_eq_true, Bool.true_or,
          mkItems, List.length_singleton, List.zipIdx_cons, List.zipIdx_nil, List.map_cons, List.map_nil,
          hFcNext, hFc2, List.span, List.span.loop, bne_self_eq_false, List.take_succ_cons, List.take_zero,
          List.drop_succ_cons, List.drop_zero, List.nil_append, List.cons_append, List.reverse_nil,
          List.getLast?_singleton, Option.map_some, Option.getD_some]
        rfl
      have hIns1Q : ins1.1.queues = [(none, { item with phase := .waiting } :: childItem :: rest)] := by
        rw [hIns1]; simp [setItems, hFcQ, put]
      have hIns1Next : ins1.1.nextId = d.nextId + 3 := by rw [hIns1]; rfl
      have hItemNeChild : item.id ≠ childItem.id := by
        have hlt := hBound item (List.mem_cons_self ..)
        change item.id ≠ d.nextId + 2
        omega
      have hCSF : completeSourceFile p st prep0 dNoJob ⟨[path], item.id, false, false, false⟩ path =
          .ok (ins1.1, ⟨[path], childItem.id, false, false, false⟩) := by
        unfold completeSourceFile
        simp only [prep0, hICl, hDash, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hRead, hTextNonEmpty]
        dsimp only [parseCtx2, parseCtx1, parseCtx0, anchor0] at hParsedOk
        rw [hParsedOk]
        simp only [parseInto_verbose_false, List.foldl_nil, commandBodies, List.map_cons, List.map_nil,
          Pure.pure, Except.pure]
        apply congrArg Except.ok
        apply Prod.ext
        · rfl
        · simp only [SourceBatch.mk.injEq, true_and, and_true]
          change ins1.2 = childItem.id
          rw [hIns1]
      by_cases phase : finished = true
      · let cbItem : Item := ⟨d.nextId + 3, .callback (.sourceComplete none), 0, none, .fresh⟩
        let ins2 := insertAfter ins1.1 childItem.id none 0 [.callback (.sourceComplete none)]
        have hIns2 : ins2 = (setItems { ins1.1 with nextId := d.nextId + 4 } none ({ item with phase := .waiting } :: childItem :: cbItem :: rest), d.nextId + 3) := by
          have hNeB : (item.id != childItem.id) = true := by simp [hItemNeChild]
          have hEqB : (item.id == childItem.id) = false := by simp [hItemNeChild]
          unfold ins2 insertAfter
          simp only [hIns1Q, List.find?, List.any_cons, List.any_nil, hEqB, beq_self_eq_true,
            Bool.false_or, Bool.true_or, mkItems, List.length_singleton, List.zipIdx_cons, List.zipIdx_nil,
            List.map_cons, List.map_nil, hIns1Next, List.span, List.span.loop, hNeB, bne_self_eq_false,
            List.reverse_cons, List.reverse_nil, List.nil_append, List.take_succ_cons, List.take_zero,
            List.drop_succ_cons, List.drop_zero, List.cons_append, List.getLast?_singleton,
            Option.map_some, Option.getD_some]
          rfl
        have hIns2Q : ins2.1.queues = [(none, { item with phase := .waiting } :: childItem :: cbItem :: rest)] := by
          rw [hIns2]; simp [setItems, hIns1Q, put]
        let dCont := changePhase ins2.1 item.id .continued
        have hCompJob : completeJob p st dWait job0 = .ok dCont := by
          unfold completeJob
          simp only [job0, hFilterJob, Bind.bind, Except.bind, List.isEmpty_nil, ↓reduceIte,
            Pure.pure, Except.pure, Bool.false_eq_true]
          change Except.bind (completeSourceFile p st prep0 dNoJob ⟨[path], item.id, false, false, false⟩ path) _ = _
          rw [hCSF]
          simp only [Except.bind, List.isEmpty_nil, ↓reduceIte, Pure.pure, Except.pure, Bool.false_eq_true, prep0, hICl]
          have hSC : sourceCompleted p st ins1.1 prep0 childItem.id false none = ins2.1 := by
            unfold sourceCompleted
            have hIns1Cfg : ins1.1.cfgFinished = true := by
              rw [hIns1]
              change dP.cfgFinished = true
              exact hDPCfg.trans phase
            simp only [hIns1Cfg, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            rfl
          rw [hSC]
        have hAdv2 : advance p ⟨st, dWait⟩ (action p dWait ⟨[none], false⟩) ⟨[none], false⟩ =
            .ok (⟨st, dCont⟩, ⟨[none], false⟩) := by
          rw [hAct2]
          unfold advance; dsimp only
          rw [hCompJob, hStart]
        have hChildNeItem : (childItem.id == item.id) = false := by simp [Ne.symm hItemNeChild]
        have hCbNeItem : (cbItem.id == item.id) = false := by
          have hlt := hBound item (List.mem_cons_self ..)
          have : cbItem.id ≠ item.id := by change d.nextId + 3 ≠ item.id; omega
          simp [this]
        have hRestMapCont : rest.map (fun it => if it.id == item.id then { it with phase := .continued } else it) = rest :=
          map_phase_of_ne rest item.id .continued hNotIn
        have hContQ : dCont.queues = [(none, { item with phase := .continued } :: childItem :: cbItem :: rest)] := by
          simp only [dCont, changePhase, hIns2Q, List.map_cons, List.map_nil, beq_self_eq_true,
            hChildNeItem, hCbNeItem, Bool.false_eq_true, ↓reduceIte, hRestMapCont]
        have hAct3 : action p dCont ⟨[none], false⟩ = .fire none { item with phase := .continued } [none] := by
          unfold action; simp [items, hContQ, get, hPC]
        let dChild := setItems dCont none (childItem :: cbItem :: rest)
        have hAdv3 : advance p ⟨st, dCont⟩ (action p dCont ⟨[none], false⟩) ⟨[none], false⟩ =
            .ok (⟨st, dChild⟩, ⟨[none], false⟩) := by
          rw [hAct3]
          unfold advance fireItem; dsimp only
          simp only [items, hContQ, get, List.find?_cons, beq_self_eq_true, Option.map_some,
            Option.getD_some, List.drop_succ_cons, List.drop_zero]
          rfl
        have hChildQ : dChild.queues = [(none, childItem :: cbItem :: rest)] := by
          simp [dChild, setItems, hContQ, put]
        have hChildDep : (get dChild.sourceDepth none).getD 0 = 50 - m := by
          have hSD : dChild.sourceDepth = put d.sourceDepth none ((get d.sourceDepth none).getD 0 + 1) := by
            simp [dChild, setItems, dCont, changePhase, hIns2, hIns1, fc, freshContext, hDPDepth]
          rw [hSD, get_put_same]
          simp only [Option.getD_some]
          omega
        have hChildJobs : dChild.jobs = [] := by
          simp [dChild, setItems, dCont, changePhase, hIns2, hIns1, fc, freshContext, hDPJobs]
        have hChildCfg : dChild.cfgFinished = finished := by
          simp [dChild, setItems, dCont, changePhase, hIns2, hIns1, fc, freshContext, hDPCfg]
        have hChildCap : dChild.capture = false := by
          simp [dChild, setItems, dCont, changePhase, hIns2, hIns1, fc, freshContext, hDPCap]
        have hChildCaus : dChild.causes = [] := by
          simp [dChild, setItems, dCont, changePhase, hIns2, hIns1, fc, freshContext, hDPCaus]
        have hChildEW : dChild.eventWaiters = [] := by
          simp [dChild, setItems, dCont, changePhase, hIns2, hIns1, fc, freshContext, hDPEW]
        have hChildOut : dChild.output = d.output := by
          simp [dChild, setItems, dCont, changePhase, hIns2, hIns1, fc, freshContext, hDPOut]
        have hChildNext : dChild.nextId = d.nextId + 4 := by
          simp [dChild, setItems, dCont, changePhase, hIns2]
        have hChildRestG : ∀ r ∈ cbItem :: rest, r.group = 0 := by
          intro r hr
          rcases List.mem_cons.mp hr with rfl | hr'
          · rfl
          · exact hRestG r hr'
        have hChildBound : ∀ x ∈ childItem :: cbItem :: rest, x.id < dChild.nextId := by
          rw [hChildNext]
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx1
          · change d.nextId + 2 < d.nextId + 4; omega
          · rcases List.mem_cons.mp hx1 with rfl | hx2
            · change d.nextId + 3 < d.nextId + 4; omega
            · have := hBound x (List.mem_cons_of_mem item hx2); omega
        have hChildNotIn : ∀ r ∈ cbItem :: rest, r.id ≠ childItem.id := by
          intro r hr
          rcases List.mem_cons.mp hr with rfl | hr'
          · change d.nextId + 3 ≠ d.nextId + 2; omega
          · have := hBound r (List.mem_cons_of_mem item hr')
            change r.id ≠ d.nextId + 2; omega
        obtain ⟨dMid, capped, origin, cappedShape, hDrainMid, hMidQ, hMidJ, hMidCfg, hMidCap, hMidCaus, hMidEW, hMidDep, hMidOut⟩ :=
          ih dChild childItem childCmd (cbItem :: rest) hChildDep (by omega) hChildQ hChildJobs hChildCfg
            hChildCap hChildCaus hChildEW rfl rfl rfl hChildShape hChildRestG hChildBound hChildNotIn
        have hMidCaus' : dMid.causes = [] := by simpa [phase] using hMidCaus
        have hMidDep' : (get dMid.sourceDepth none).getD 0 = 50 - m := by simpa [phase] using hMidDep
        have hAct4 : action p dMid ⟨[none], true⟩ = .fire none cbItem [none] := by
          unfold action; simp [items, hMidQ, get, hPF]
        let dCb : QueueData := { numbered dMid with
          causes := []
          sourceDepth := put dMid.sourceDepth none ((get dMid.sourceDepth none).getD 0 - 1) }
        let dEnd := setItems dCb none rest
        have hAdv4 : advance p ⟨st, dMid⟩ (action p dMid ⟨[none], true⟩) ⟨[none], true⟩ =
            .ok (⟨st, dEnd⟩, ⟨[none], true⟩) := by
          rw [hAct4]
          unfold advance fireItem; dsimp only
          simp only [cbItem, runCallback, hMidCaus', List.foldl_nil, Except.map, items, hMidQ, get,
            List.find?_cons, beq_self_eq_true, Option.map_some, Option.getD_some,
            List.drop_succ_cons, List.drop_zero, dEnd, dCb, numbered]
          rfl
        have hEndQ : dEnd.queues = [(none, rest)] := by
          have hCbQ : dCb.queues = [(none, cbItem :: rest)] := hMidQ
          simp [dEnd, setItems, hCbQ, put]
        have hEndDep : (get dEnd.sourceDepth none).getD 0 = 50 - (m + 1) := by
          change (get (put dMid.sourceDepth none ((get dMid.sourceDepth none).getD 0 - 1)) none).getD 0 = _
          rw [get_put_same]
          simp only [Option.getD_some, hMidDep']
          omega
        refine ⟨dEnd, capped, by simpa using hLastParsed capped origin, cappedShape, ?_, hEndQ, hMidJ, hMidCfg, hMidCap, ?_, hMidEW, ?_, ?_⟩
        · intro k
          simp only [phase, ite_true]
          have hFuelEq : k + (4 * (m + 1) + 1) = (((k + 1) + (4 * m + 1)) + 1) + 1 + 1 := by omega
          rw [hFuelEq]
          rw [drain, hAdv1]; dsimp only
          rw [drain, hAdv2]; dsimp only
          rw [drain, hAdv3]; dsimp only
          rw [show drain p (k + 1 + (4 * m + 1)) ⟨st, dChild⟩ ⟨[none], false⟩ = _ from
            by simpa only [phase, ite_true] using hDrainMid (k + 1)]
          rw [drain, hAdv4]
        · simp [phase, dEnd, dCb, setItems]
        · simpa [phase] using hEndDep
        · change dMid.output = _
          rw [hMidOut, hChildOut]
      · have startup : finished = false := by cases finished <;> simp_all
        let dCont := changePhase ins1.1 item.id .continued
        have hCompJob : completeJob p st dWait job0 = .ok dCont := by
          unfold completeJob
          simp only [job0, hFilterJob, Bind.bind, Except.bind, List.isEmpty_nil, ↓reduceIte,
            Pure.pure, Except.pure, Bool.false_eq_true]
          change Except.bind (completeSourceFile p st prep0 dNoJob ⟨[path], item.id, false, false, false⟩ path) _ = _
          rw [hCSF]
          have config : ins1.1.cfgFinished = false := by
            rw [hIns1]
            change dP.cfgFinished = false
            exact hDPCfg.trans startup
          simp only [Except.bind, List.isEmpty_nil, ↓reduceIte, Pure.pure, Except.pure, Bool.false_eq_true,
            sourceCompleted, config, Bool.not_false, prep0, hICl, dCont]
        have hAdv2 : advance p ⟨st, dWait⟩ (action p dWait ⟨[none], false⟩) ⟨[none], false⟩ =
            .ok (⟨st, dCont⟩, ⟨[none], false⟩) := by
          rw [hAct2]
          unfold advance; dsimp only
          rw [hCompJob, hStart]
        have hChildNeItem : (childItem.id == item.id) = false := by simp [Ne.symm hItemNeChild]
        have hRestMapCont : rest.map (fun it => if it.id == item.id then { it with phase := .continued } else it) = rest :=
          map_phase_of_ne rest item.id .continued hNotIn
        have hContQ : dCont.queues = [(none, { item with phase := .continued } :: childItem :: rest)] := by
          simp only [dCont, changePhase, hIns1Q, List.map_cons, List.map_nil, beq_self_eq_true,
            hChildNeItem, Bool.false_eq_true, ↓reduceIte, hRestMapCont]
        have hAct3 : action p dCont ⟨[none], false⟩ = .fire none { item with phase := .continued } [none] := by
          unfold action
          simp [items, hContQ, get, hPC]
        let dChild := setItems dCont none (childItem :: rest)
        have hAdv3 : advance p ⟨st, dCont⟩ (action p dCont ⟨[none], false⟩) ⟨[none], false⟩ =
            .ok (⟨st, dChild⟩, ⟨[none], false⟩) := by
          rw [hAct3]
          unfold advance fireItem; dsimp only
          simp only [items, hContQ, get, List.find?_cons, beq_self_eq_true, Option.map_some,
            Option.getD_some, List.drop_succ_cons, List.drop_zero]
          rfl
        have childQueues : dChild.queues = [(none, childItem :: rest)] := by
          simp [dChild, setItems, hContQ, put]
        have childDepth : (get dChild.sourceDepth none).getD 0 = 50 - m := by
          have same : dChild.sourceDepth = put d.sourceDepth none ((get d.sourceDepth none).getD 0 + 1) := by
            simp [dChild, setItems, dCont, changePhase, hIns1, fc, freshContext, hDPDepth]
          rw [same, get_put_same]
          simp only [Option.getD_some]
          omega
        have childId : dChild.nextId = d.nextId + 3 := by
          simp [dChild, setItems, dCont, changePhase, hIns1]
        have childBound : ∀ x ∈ childItem :: rest, x.id < dChild.nextId := by
          rw [childId]
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · change d.nextId + 2 < d.nextId + 3
            omega
          · have := hBound x (List.mem_cons_of_mem item hx)
            omega
        have childDistinct : ∀ r ∈ rest, r.id ≠ childItem.id := by
          intro r hr
          have := hBound r (List.mem_cons_of_mem item hr)
          change r.id ≠ d.nextId + 2
          omega
        obtain ⟨out, capped, origin, cappedShape, drained, queues, jobs, config, capture, causes, events, depth, output⟩ :=
          ih dChild childItem childCmd rest childDepth (by omega) childQueues
            (by simp [dChild, setItems, dCont, changePhase, hIns1, fc, freshContext, hDPJobs])
            (by simp [dChild, setItems, dCont, changePhase, hIns1, fc, freshContext, hDPCfg])
            (by simp [dChild, setItems, dCont, changePhase, hIns1, fc, freshContext, hDPCap])
            (by simp [dChild, setItems, dCont, changePhase, hIns1, fc, freshContext, hDPCaus])
            (by simp [dChild, setItems, dCont, changePhase, hIns1, fc, freshContext, hDPEW])
            rfl rfl rfl hChildShape hRestG childBound childDistinct
        refine ⟨out, capped, by simpa using hLastParsed capped origin, cappedShape, ?_, queues, jobs, config, capture, causes, events, ?_, ?_⟩
        · intro k
          simp only [startup, Bool.false_eq_true, ite_false]
          have fuel : k + (3 * (m + 1) + 1) = (((k + (3 * m + 1)) + 1) + 1) + 1 := by omega
          rw [fuel]
          rw [drain, hAdv1]; dsimp only
          rw [drain, hAdv2]; dsimp only
          rw [drain, hAdv3]; dsimp only
          simpa only [startup, Bool.false_eq_true, ite_false] using drained k
        · simpa only [startup, Bool.false_eq_true, ite_false] using depth
        · have childOutput : dChild.output = d.output := by
            simp [dChild, setItems, dCont, changePhase, hIns1, fc, freshContext, hDPOut]
          rw [output, childOutput]
  have depthEq : 50 - (50 - depth) = depth := by omega
  obtain ⟨qEnd, capped, origin, cappedShape, hDrainEnd, hEndQ, hEndJ, hEndCfg, _, hEndCauses, _, hEndDep, hEndOut⟩ :=
    hRec (50 - depth) q item0 cmd0 [] (hDepth.trans depthEq.symm) (by omega) hQueues hJobs hCfg hCapture hCauses hEvW
      hItem0.1 hItem0.2.1 hItem0.2.2 hShape0 (fun _ h => nomatch h)
      (fun x hx => by rw [List.mem_singleton.mp hx]; exact hBound0)
      (fun _ h => nomatch h)
  have hRescan : advance p ⟨st, qEnd⟩ (action p qEnd ⟨[none], true⟩) ⟨[none], true⟩ =
      .ok (⟨st, qEnd⟩, ⟨[none], false⟩) := by
    have hAct : action p qEnd ⟨[none], true⟩ = .rescan := by
      unfold action; simp [items, hEndQ, get]
    rw [hAct]; simp [advance, hStart]
  have hStop : advance p ⟨st, qEnd⟩ (action p qEnd ⟨[none], false⟩) ⟨[none], false⟩ =
      .error (.done ⟨st, qEnd⟩) := by
    have hAct : action p qEnd ⟨[none], false⟩ = .stop := by
      unfold action; simp [items, hEndQ, get, hEndJ]
    rw [hAct]; simp [advance, stopped, hEndQ]
  have covers : qEnd.SourceDepthCovers := by
    intro key
    simp [QueueData.openSources, QueueData.allItems, hEndJ, hEndQ]
  have cappedOrigin : (if depth = 50 then capped = cmd0 else parsedFrom capped) := by
    have zero : 50 - depth = 0 ↔ depth = 50 := by omega
    simpa only [zero] using origin
  refine ⟨⟨st, qEnd⟩, capped, cappedOrigin, cappedShape, ?_, by simpa only [depthEq] using hEndDep, hEndOut, hEndQ,
    hEndJ, hEndCfg, hEndCauses, covers⟩
  unfold run
  rw [hFuel, hStart]
  have fuel : f + ((if finished then 4 else 3) * (50 - depth)) + 3 =
      (f + 2) + ((if finished then 4 else 3) * (50 - depth) + 1) := by omega
  rw [fuel, hDrainEnd (f + 2)]
  simp only [drain, hRescan, hStop]

theorem sourceFile_self_recursion_stops_at_50 (p : Params) (st : State) (path text : Bytes)
    (item0 : Item) (cmd0 : Command) (q : QueueData) (f : Nat)
    (hClients : st.clients = [])
    (hNotDash : path ≠ bytes "-")
    (hTextNonEmpty : text.isEmpty = false)
    (hChoose : ∀ id, p.chooseJob [id] = some id)
    (hMeta : (p.metadata (bytes "source-file")).targetClient = none ∧
      (p.metadata (bytes "source-file")).source = none ∧
      (p.metadata (bytes "source-file")).afterHook = false)
    (hTarget : ∀ inv, inv.client = none →
      ∃ t, targetFor p (toFind p.given st) inv none (selfSourceCmd path) (p.metadata (bytes "source-file")).target =
        .ok (t, none, false))
    (hMatch : sourceMatches p st none path = .ok [path])
    (hRead : readSource p st none path = some (.ok text))
    (hParse : ∀ ctx d, ctx.file = some path → ctx.flags.oneGroup = false →
      ctx.flags.parseOnly = false → ∃ cmd, (parseInto p ctx d false text).2.1 = .ok [cmd] ∧
        SelfSourceCommand path cmd)
    (hNoCmdErr : ∀ cur, hookOption st cur (bytes "command-error") = none)
    (hQueues : q.queues = [(none, [item0])])
    (hJobs : q.jobs = [])
    (hCfg : q.cfgFinished = true)
    (hCapture : q.capture = false)
    (hCauses : q.causes = [])
    (hEvW : q.eventWaiters = [])
    (hDepth0 : (get q.sourceDepth none).getD 0 = 0)
    (hItem0 : item0.client = none ∧ item0.phase = .fresh ∧ item0.body = .command cmd0)
    (hShape0 : SelfSourceCommand path cmd0)
    (hBound0 : item0.id < q.nextId)
    (hFuel : p.fuel = f + 203) :
    ∃ (final : QState) (capped : Command),
      (∃ ctx d, ctx.file = some path ∧ ctx.flags.oneGroup = false ∧ ctx.flags.parseOnly = false ∧
        (parseInto p ctx d false text).2.1 = .ok [capped]) ∧
      SelfSourceCommand path capped ∧
      run p ⟨st, q⟩ = .done final ∧
      (get final.queue.sourceDepth none).getD 0 = 0 ∧
      final.queue.output = q.output ++ [⟨none, .server, bytes "message: " ++ sourceLimitCause capped⟩] ∧
      final.queue.queues = [(none, [])] ∧
      final.queue.jobs = [] := by
  obtain ⟨final, capped, origin, shape, ran, depth, output, queues, jobs, _, _, _⟩ :=
    sourceFile_self_recursion_terminates p st path text item0 cmd0 q f 0 true hClients hNotDash
      hTextNonEmpty hChoose hMeta hTarget hMatch hRead hParse hNoCmdErr hQueues hJobs hCfg
      hCapture hCauses hEvW hDepth0 (by decide) hItem0 hShape0 hBound0 (by simpa using hFuel)
  exact ⟨final, capped, by simpa using origin, shape, ran, depth, output, queues, jobs⟩

end Tmuxspec.Server.Queue
