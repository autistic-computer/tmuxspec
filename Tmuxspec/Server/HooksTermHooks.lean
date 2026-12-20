import Tmuxspec.Server.HooksTermSource

namespace Tmuxspec.Server.Queue

variable {surplus : Option Nat → Nat}

open Parse (bytes)

theorem elemLt_active_le_depth_lt_rank {g d1 d2 s h1 h2 b1 b2 k1 k2 : Nat}
    (hd : d1 ≤ d2) (hh : h1 < h2) :
    ElemLt (.active g d1 s h1 b1 k1) (.active g d2 s h2 b2 k2) := by
  rcases Nat.lt_or_eq_of_le hd with hlt | rfl
  · exact elemLt_active_depth hlt g s s h1 h2 b1 b2 k1 k2
  · exact elemLt_active_rank hh g d1 s b1 b2 k1 k2

theorem elemLt_active_le_depth_lt_block {g d1 d2 s hr b1 b2 k1 k2 : Nat}
    (hd : d1 ≤ d2) (hb : b1 < b2) :
    ElemLt (.active g d1 s hr b1 k1) (.active g d2 s hr b2 k2) := by
  rcases Nat.lt_or_eq_of_le hd with hlt | rfl
  · exact elemLt_active_depth hlt g s s hr hr b1 b2 k1 k2
  · exact elemLt_active_block hb g d1 s hr k1 k2

theorem ctxRankOf_le_len {hooks : List Bytes} {rank : Bytes → Nat}
    (hRankLt : ∀ h ∈ hooks, rank h < hooks.length) {c : Context} (hNH : c.noHooks = true) :
    ctxRankOf hooks rank c ≤ hooks.length := by
  unfold ctxRankOf
  simp only [hNH, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  cases get c.formats (bytes "hook") with
  | none => exact Nat.le_refl _
  | some h =>
    cases hC : hooks.contains h with
    | false => dsimp only; rw [hC]; simp
    | true =>
      dsimp only; rw [hC]; simp only [↓reduceIte]
      exact Nat.le_of_lt (hRankLt h (List.contains_iff_mem.mp hC))

theorem ctxRankOf_lt_noHooks {hooks : List Bytes} {rank : Bytes → Nat}
    (hRankLt : ∀ h ∈ hooks, rank h < hooks.length) {c1 c2 : Context}
    (hNH1 : c1.noHooks = true) (hNH2 : c2.noHooks = false) :
    ctxRankOf hooks rank c1 < ctxRankOf hooks rank c2 := by
  have h1 := ctxRankOf_le_len hRankLt hNH1
  have h2 : ctxRankOf hooks rank c2 = hooks.length + 1 := by simp [ctxRankOf, hNH2]
  omega

theorem ctxRankOf_lt_of_call {hooks : List Bytes} {calls : Bytes → Bytes → Prop} {rank : Bytes → Nat}
    (hRankLt : ∀ h ∈ hooks, rank h < hooks.length)
    (hRankDec : ∀ a ∈ hooks, ∀ b ∈ hooks, calls a b → rank b < rank a)
    {parent child : Context} {b : Bytes}
    (hChildNH : child.noHooks = true)
    (hChildFmt : get child.formats (bytes "hook") = some b)
    (hBIn : b ∈ hooks)
    (hCall : ∀ a, get parent.formats (bytes "hook") = some a → a ∈ hooks → calls a b) :
    ctxRankOf hooks rank child < ctxRankOf hooks rank parent := by
  cases hPNH : parent.noHooks with
  | false => exact ctxRankOf_lt_noHooks hRankLt hChildNH hPNH
  | true =>
    unfold ctxRankOf
    simp only [hChildNH, hPNH, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hChildFmt,
      List.contains_iff_mem.mpr hBIn]
    cases hPFmt : get parent.formats (bytes "hook") with
    | none => exact hRankLt b hBIn
    | some a =>
      cases hAC : hooks.contains a with
      | false =>
        dsimp only; rw [hAC]; simp only [Bool.false_eq_true, ↓reduceIte]
        exact hRankLt b hBIn
      | true =>
        dsimp only; rw [hAC]; simp only [↓reduceIte]
        have hAIn := List.contains_iff_mem.mp hAC
        exact hRankDec a hAIn b hBIn (hCall a hPFmt hAIn)

theorem get_hookFormats_hook_aux (name : Bytes) (cmd : Command) :
    get (hookFormats name cmd) (bytes "hook") = some name := by
  unfold hookFormats get
  have hNe : (bytes "command" == bytes "hook") = false := by decide +kernel
  simp [hNe]

theorem get_hooks_formats_hook_aux (ev : Hooks.Payload) :
    get (Hooks.formats ev) (bytes "hook") = some ev.name := by
  simp [Hooks.formats, Hooks.field, get]

theorem get_field_hook_aux (name : Bytes) :
    get (Hooks.field "hook" name) (bytes "hook") = some name := by
  simp [Hooks.field, get]

theorem perm_sublist_perm {α : Type} {a b c : List α} (hSub : a.Sublist b) (hPerm : b.Perm c) :
    ∃ a', a.Perm a' ∧ a'.Sublist c := by
  induction hPerm generalizing a with
  | nil => cases hSub; exact ⟨[], .nil, .slnil⟩
  | cons x _ ih =>
    cases hSub with
    | cons _ hS =>
      obtain ⟨a', hp, hs⟩ := ih hS
      exact ⟨a', hp, List.Sublist.cons x hs⟩
    | cons_cons _ hS =>
      obtain ⟨a', hp, hs⟩ := ih hS
      exact ⟨x :: a', List.Perm.cons x hp, List.Sublist.cons_cons x hs⟩
  | swap x y l =>
    cases hSub with
    | cons _ h1 =>
      cases h1 with
      | cons _ h2 => exact ⟨a, List.Perm.refl _, List.Sublist.cons x (List.Sublist.cons y h2)⟩
      | cons_cons _ h2 => exact ⟨x :: _, List.Perm.refl _, List.Sublist.cons_cons x (List.Sublist.cons y h2)⟩
    | cons_cons _ h1 =>
      cases h1 with
      | cons _ h2 => exact ⟨y :: _, List.Perm.refl _, List.Sublist.cons x (List.Sublist.cons_cons y h2)⟩
      | cons_cons _ h2 => exact ⟨x :: y :: _, List.Perm.swap x y _, List.Sublist.cons_cons x (List.Sublist.cons_cons y h2)⟩
  | trans _ _ ih1 ih2 =>
    obtain ⟨a1, hp1, hs1⟩ := ih1 hSub
    obtain ⟨a2, hp2, hs2⟩ := ih2 hs1
    exact ⟨a2, hp1.trans hp2, hs2⟩

theorem sublist_append_split {α : Type} {xs l1 l2 : List α} (h : xs.Sublist (l1 ++ l2)) :
    ∃ x1 x2, xs = x1 ++ x2 ∧ x1.Sublist l1 ∧ x2.Sublist l2 := by
  induction l1 generalizing xs with
  | nil => exact ⟨[], xs, rfl, .slnil, h⟩
  | cons a as ih =>
    simp only [List.cons_append] at h
    cases h with
    | cons _ hS =>
      obtain ⟨x1, x2, rfl, h1, h2⟩ := ih hS
      exact ⟨x1, x2, rfl, List.Sublist.cons a h1, h2⟩
    | cons_cons _ hS =>
      obtain ⟨x1, x2, rfl, h1, h2⟩ := ih hS
      exact ⟨a :: x1, x2, rfl, List.Sublist.cons_cons a h1, h2⟩

def BelowMSet {α : Type} (r : α → α → Prop) (bound : α) (ys xs : List α) : Prop :=
  ∃ rep keep, (∀ e ∈ rep, r e bound) ∧ keep.Sublist xs ∧ ys.Perm (rep ++ keep)

theorem belowMSet_refl {α : Type} {r : α → α → Prop} {bound : α} (xs : List α) :
    BelowMSet r bound xs xs :=
  ⟨[], xs, by simp, List.Sublist.refl _, List.Perm.refl _⟩

theorem belowMSet_of_perm {α : Type} {r : α → α → Prop} {bound : α} {xs ys : List α}
    (hp : ys.Perm xs) : BelowMSet r bound ys xs :=
  ⟨[], xs, by simp, List.Sublist.refl _, hp⟩

theorem belowMSet_of_sublist {α : Type} {r : α → α → Prop} {bound : α} {xs ys : List α}
    (hs : ys.Sublist xs) : BelowMSet r bound ys xs :=
  ⟨[], ys, by simp, hs, List.Perm.refl _⟩

theorem belowMSet_of_add {α : Type} {r : α → α → Prop} {bound : α} {xs ys rep : List α}
    (hRep : ∀ e ∈ rep, r e bound) (hp : ys.Perm (rep ++ xs)) :
    BelowMSet r bound ys xs :=
  ⟨rep, xs, hRep, List.Sublist.refl _, hp⟩

theorem belowMSet_trans {α : Type} {r : α → α → Prop} {bound : α} {xs ys zs : List α}
    (hZY : BelowMSet r bound zs ys) (hYX : BelowMSet r bound ys xs) :
    BelowMSet r bound zs xs := by
  obtain ⟨r1, k1, hR1, hK1, hP1⟩ := hYX
  obtain ⟨r2, k2, hR2, hK2, hP2⟩ := hZY
  obtain ⟨k2', hP2', hS2'⟩ := perm_sublist_perm hK2 hP1
  obtain ⟨r1', k1', rfl, hSubR1, hSubK1⟩ := sublist_append_split hS2'
  refine ⟨r2 ++ r1', k1', fun e he => ?_, hSubK1.trans hK1, ?_⟩
  · rcases List.mem_append.mp he with h2 | h1
    · exact hR2 e h2
    · exact hR1 e (hSubR1.subset h1)
  · exact hP2.trans (by simpa only [List.append_assoc] using List.Perm.append_left r2 hP2')

theorem belowMSet_weaken {α : Type} {r : α → α → Prop} {b1 b2 : α} {xs ys : List α}
    (hW : ∀ e, r e b1 → r e b2) (h : BelowMSet r b1 ys xs) : BelowMSet r b2 ys xs := by
  obtain ⟨rep, keep, hRep, hK, hP⟩ := h
  exact ⟨rep, keep, fun e he => hW e (hRep e he), hK, hP⟩

theorem msetLt_of_below_drop_head {α : Type} {r : α → α → Prop}
    {bound : α} {xs ys ysDrop rest : List α}
    (hXs : xs.Perm (bound :: rest))
    (hBelow : BelowMSet r bound ys xs)
    (hYs : ys.Perm (bound :: ysDrop)) :
    MSetLt r ysDrop xs := by
  obtain ⟨rep, keep, hRep, hK, hP⟩ := hBelow
  obtain ⟨keep', hKeepPerm, hKeepSub⟩ := perm_sublist_perm hK hXs
  cases hKeepSub with
  | cons _ hRestSub =>
    have hYsPerm : ys.Perm (rep ++ keep') := hP.trans (List.Perm.append_left rep hKeepPerm)
    have hLtYs : MSetLt r ys xs := msetLt_of_perm_sublist_replace hXs hRestSub hYsPerm hRep
    have hDropStep : OneStepLt r ysDrop ys := ⟨bound, [], ysDrop, hYs, List.Perm.refl _, fun _ h => by cases h⟩
    exact msetLt_trans (MSetLt.single hDropStep) hLtYs
  | cons_cons _ hRestSub =>
    rename_i keepRest
    have hPermBoth : (bound :: ysDrop).Perm (bound :: (rep ++ keepRest)) :=
      (hYs.symm.trans hP).trans ((List.Perm.append_left rep hKeepPerm).trans
        (List.perm_middle (l₁ := rep) (l₂ := keepRest) (a := bound)))
    have hDropPerm : ysDrop.Perm (rep ++ keepRest) := hPermBoth.cons_inv
    exact msetLt_of_perm_sublist_replace hXs hRestSub hDropPerm hRep

theorem msetLt_of_below_rest {α : Type} {r : α → α → Prop}
    {bound : α} {xs ys rest : List α}
    (hXs : xs.Perm (bound :: rest))
    (hBelow : BelowMSet r bound ys rest) :
    MSetLt r ys xs := by
  obtain ⟨rep, keep, hRep, hK, hP⟩ := hBelow
  exact msetLt_of_perm_sublist_replace hXs hK hP hRep

theorem openSources_of_structSame {a b : QueueData} (s : StructSame a b) (k : Option Nat) :
    b.openSources k = a.openSources k := by
  simp [QueueData.openSources, QueueData.allItems, s.queues, s.jobs]

theorem openSources_changePhase (q : QueueData) (id : Nat) (ph : Phase) (k : Option Nat) :
    (changePhase q id ph).openSources k = q.openSources k := by
  unfold QueueData.openSources QueueData.allItems changePhase
  dsimp only
  congr 1
  rw [List.flatMap_map, List.countP_flatMap, List.countP_flatMap]
  congr 1
  apply List.map_congr_left
  intro e _
  simp only [Function.comp_apply, List.countP_map]
  apply List.countP_congr
  intro it _
  simp only [Function.comp_apply]
  split <;> simp [sourceCallbackFor]

theorem openSources_continueItems (q : QueueData) (ids : List Nat) (k : Option Nat) :
    (continueItems q ids).openSources k = q.openSources k := by
  have hFold : ∀ (xs : List Nat) (d : QueueData),
      (xs.foldl (fun acc id => changePhase acc id .continued) d).openSources k = d.openSources k := by
    intro xs
    induction xs with
    | nil => intro d; rfl
    | cons x rest ih =>
      intro d
      rw [List.foldl_cons, ih, openSources_changePhase]
  exact hFold ids q

theorem openSources_append_commandBodies {pending : Option Nat} {q : QueueData} (wf : q.WellFormedWith pending surplus)
    (key : Option Nat) (ctx : Nat) (cmds : List Command) (k : Option Nat) :
    (append q key ctx (commandBodies cmds)).openSources k = q.openSources k := by
  unfold QueueData.openSources
  have hJ : (append q key ctx (commandBodies cmds)).jobs = q.jobs := rfl
  rw [hJ]
  congr 1
  let newItems := (mkItems q key ctx (commandBodies cmds)).2
  have hNoCb : ∀ it ∈ newItems, sourceCallbackFor k it = false := by
    intro it hit
    have hNC := mkItems_no_sourceComplete q key ctx cmds it hit
    unfold isSourceCompleteCb at hNC
    unfold sourceCallbackFor
    cases hb : it.body with
    | command _ => rfl
    | callback cb =>
      cases cb with
      | sourceComplete _ => simp [hb] at hNC
      | _ => rfl
  have hCountNew : newItems.countP (sourceCallbackFor k) = 0 :=
    List.countP_eq_zero.mpr (fun it hit => by simp [hNoCb it hit])
  unfold QueueData.allItems
  cases hGet : get q.queues key with
  | none =>
    have hQ' : (append q key ctx (commandBodies cmds)).queues = put q.queues key newItems := by
      simp [append, setItems, mkItems, items, hGet, newItems]
    rw [hQ']
    have hPerm := flatMap_put_none_perm q.queues (fun xs => xs) key newItems hGet
    rw [hPerm.countP_eq, List.countP_append, hCountNew, Nat.zero_add]
  | some old =>
    have hQ' : (append q key ctx (commandBodies cmds)).queues = put q.queues key (old ++ newItems) := by
      simp [append, setItems, mkItems, items, hGet, newItems]
    rw [hQ']
    obtain ⟨rest, hP1, hP2⟩ := flatMap_put_perm q.queues (fun xs => xs) key old (old ++ newItems) hGet
    rw [hP2.countP_eq, hP1.countP_eq, List.countP_append, List.countP_append, List.countP_append, hCountNew, Nat.add_zero]

theorem openSources_insertAfter_commandBodies {pending : Option Nat} {q : QueueData} (wf : q.WellFormedWith pending surplus)
    (anchor : Nat) (client : Option Nat) (ctx : Nat) (cmds : List Command) (k : Option Nat) :
    (insertAfter q anchor client ctx (commandBodies cmds)).1.openSources k = q.openSources k := by
  unfold insertAfter
  cases hf : q.queues.find? (fun entry => entry.2.any (·.id == anchor)) with
  | none => rfl
  | some entry =>
    obtain ⟨key, list⟩ := entry
    dsimp only
    have hEntryMem : (key, list) ∈ q.queues := List.mem_of_find?_eq_some hf
    have hGet : get q.queues key = some list :=
      (get_eq_some_iff_mem q.queues wf.queueKeys key list).mpr hEntryMem
    have hHas := List.find?_some hf
    obtain ⟨anc, suf, hAft, _, hListEq⟩ := span_split_mem list anchor hHas
    let newItems := (mkItems q client ctx (commandBodies cmds)).2
    have hNoCb : ∀ it ∈ newItems, sourceCallbackFor k it = false := by
      intro it hit
      have hNC := mkItems_no_sourceComplete q client ctx cmds it hit
      unfold isSourceCompleteCb at hNC
      unfold sourceCallbackFor
      cases hb : it.body with
      | command _ => rfl
      | callback cb =>
        cases cb with
        | sourceComplete _ => simp [hb] at hNC
        | _ => rfl
    have hCountNew : newItems.countP (sourceCallbackFor k) = 0 :=
      List.countP_eq_zero.mpr (fun it hit => by simp [hNoCb it hit])
    unfold QueueData.openSources QueueData.allItems
    dsimp only [setItems]
    congr 1
    obtain ⟨rest, hP1, hP2⟩ := flatMap_put_perm q.queues (fun xs => xs) key list
      ((list.span (·.id != anchor)).1 ++ (list.span (·.id != anchor)).2.take 1 ++ newItems ++
        (list.span (·.id != anchor)).2.drop 1) hGet
    change ((put q.queues key ((list.span (·.id != anchor)).1 ++ (list.span (·.id != anchor)).2.take 1 ++
      newItems ++ (list.span (·.id != anchor)).2.drop 1)).flatMap (fun e => e.2)).countP (sourceCallbackFor k) =
      (q.queues.flatMap (fun e => e.2)).countP (sourceCallbackFor k)
    rw [hP2.countP_eq, hP1.countP_eq]
    let before := (list.span (·.id != anchor)).1
    have hNewList : before ++ (list.span (·.id != anchor)).2.take 1 ++ newItems ++
        (list.span (·.id != anchor)).2.drop 1 = before ++ [anc] ++ newItems ++ suf := by
      rw [hAft]; rfl
    have hOldList : list = before ++ [anc] ++ suf := by
      rw [hListEq]; simp [before, List.append_assoc]
    change List.countP (sourceCallbackFor k) ((before ++ (list.span (·.id != anchor)).2.take 1 ++ newItems ++
      (list.span (·.id != anchor)).2.drop 1) ++ rest) = List.countP (sourceCallbackFor k) (list ++ rest)
    rw [hNewList, hOldList]
    simp only [List.countP_append, hCountNew, Nat.add_zero]

theorem queueElems_changePhase_to_continued_any {M : Nat} {hooks : List Bytes} {rank : Bytes → Nat}
    {bound : ElemKey} (q : QueueData) (id : Nat) (hContLt : ElemLt .cont bound) :
    BelowMSet ElemLt bound
      (queueElems M (ctxRankOf hooks rank) (changePhase q id .continued))
      (queueElems M (ctxRankOf hooks rank) q) := by
  have hList : ∀ (xs : List Item),
      BelowMSet ElemLt bound
        (queueListElems M (ctxRankOf hooks rank) (changePhase q id .continued)
          (xs.map fun it => if it.id == id then { it with phase := .continued } else it))
        (queueListElems M (ctxRankOf hooks rank) q xs) := by
    intro xs
    induction xs with
    | nil => exact belowMSet_refl []
    | cons x suf ih =>
      obtain ⟨rep, keep, hRep, hK, hP⟩ := ih
      have hMapCbs : sourceCbsBehind (suf.map fun it => if it.id == id then { it with phase := .continued } else it) =
          sourceCbsBehind suf := by
        unfold sourceCbsBehind
        rw [List.countP_map]
        apply List.countP_congr
        intro it _
        simp only [Function.comp_apply]
        split <;> simp [isSourceCompleteCb]
      have hMapIds : ((suf.map fun it => if it.id == id then { it with phase := .continued } else it).map Item.id) =
          suf.map Item.id := by
        rw [List.map_map]
        apply List.map_congr_left
        intro it _
        simp only [Function.comp_apply]
        split <;> rfl
      simp only [List.map_cons, queueListElems]
      by_cases hEq : x.id = id
      · have hB : (x.id == id) = true := beq_iff_eq.mpr hEq
        simp only [hB, ↓reduceIte]
        cases x.phase with
        | waiting =>
          refine ⟨.cont :: rep, keep, fun e he => ?_, hK, List.Perm.cons .cont hP⟩
          rcases List.mem_cons.mp he with rfl | hR; exact hContLt; exact hRep e hR
        | continued =>
          refine ⟨rep, .cont :: keep, hRep, List.Sublist.cons_cons .cont hK, ?_⟩
          exact (List.Perm.cons .cont hP).trans (List.perm_middle (l₁ := rep) (l₂ := keep) (a := .cont)).symm
        | fresh =>
          refine ⟨.cont :: rep, keep, fun e he => ?_, ?_, List.Perm.cons .cont hP⟩
          · rcases List.mem_cons.mp he with rfl | hR; exact hContLt; exact hRep e hR
          · cases x.body <;> exact List.Sublist.cons _ hK
      · have hB : (x.id == id) = false := beq_false_of_ne hEq
        simp only [hB, Bool.false_eq_true, ↓reduceIte]
        cases x.phase with
        | waiting => exact ⟨rep, keep, hRep, hK, hP⟩
        | continued =>
          refine ⟨rep, .cont :: keep, hRep, List.Sublist.cons_cons .cont hK, ?_⟩
          exact (List.Perm.cons .cont hP).trans (List.perm_middle (l₁ := rep) (l₂ := keep) (a := .cont)).symm
        | fresh =>
          cases x.body with
          | callback _ =>
            refine ⟨rep, .callback :: keep, hRep, List.Sublist.cons_cons .callback hK, ?_⟩
            exact (List.Perm.cons .callback hP).trans (List.perm_middle (l₁ := rep) (l₂ := keep) (a := .callback)).symm
          | command cmd =>
            have hD : itemDepth (changePhase q id .continued).jobs x
                (suf.map fun it => if it.id == id then { it with phase := .continued } else it) =
                itemDepth q.jobs x suf := by
              unfold itemDepth; rw [hMapCbs]; simp only [changePhase, List.map_cons, hMapIds]
            have hCtx : contextAt (changePhase q id .continued) x.context = contextAt q x.context := rfl
            rw [hD, hCtx]
            refine ⟨rep, _ :: keep, hRep, List.Sublist.cons_cons _ hK, ?_⟩
            exact (List.Perm.cons _ hP).trans (List.perm_middle (l₁ := rep) (l₂ := keep) (a := _)).symm
  have hQBelow : ∀ (qs : List (Option Nat × List Item)),
      BelowMSet ElemLt bound
        ((qs.map fun e => (e.1, e.2.map fun it => if it.id == id then { it with phase := .continued } else it)).flatMap
          (fun e => queueListElems M (ctxRankOf hooks rank) (changePhase q id .continued) e.2))
        (qs.flatMap (fun e => queueListElems M (ctxRankOf hooks rank) q e.2)) := by
    intro qs
    induction qs with
    | nil => exact belowMSet_refl []
    | cons hd tl ih =>
      obtain ⟨r1, k1, hR1, hK1, hP1⟩ := hList hd.2
      obtain ⟨r2, k2, hR2, hK2, hP2⟩ := ih
      refine ⟨r1 ++ r2, k1 ++ k2, fun e he => ?_, hK1.append hK2, ?_⟩
      · rcases List.mem_append.mp he with h1 | h2; exact hR1 e h1; exact hR2 e h2
      · simp only [List.map_cons, List.flatMap_cons]
        have hApp := List.Perm.append hP1 hP2
        have hReord : ((r1 ++ k1) ++ (r2 ++ k2)).Perm ((r1 ++ r2) ++ (k1 ++ k2)) := by
          simp only [List.append_assoc]
          apply List.Perm.append_left r1
          have hMid := List.Perm.append_right k2 (List.perm_append_comm (l₁ := k1) (l₂ := r2))
          simpa only [List.append_assoc] using hMid
        exact hApp.trans hReord
  obtain ⟨rep, keep, hRep, hK, hP⟩ := hQBelow q.queues
  have hJobEq : (changePhase q id .continued).jobs.map (jobElem M (ctxRankOf hooks rank) (changePhase q id .continued)) =
      q.jobs.map (jobElem M (ctxRankOf hooks rank) q) := by
    apply List.map_congr_left
    intro j _
    refine jobElem_congr ⟨rfl, rfl⟩ ?_ ?_
    · intro _ _ _; exact suffixAfterItem_changePhase_cbs q id .continued _
    · intro _ _; exact suffixAfterItem_changePhase_cbs q id .continued _
  refine ⟨rep, keep ++ q.jobs.map (jobElem M (ctxRankOf hooks rank) q), hRep, hK.append (List.Sublist.refl _), ?_⟩
  unfold queueElems
  rw [hJobEq]
  have hP' : ((changePhase q id .continued).queues.flatMap
      (fun e => queueListElems M (ctxRankOf hooks rank) (changePhase q id .continued) e.2)).Perm (rep ++ keep) := hP
  simpa only [List.append_assoc] using List.Perm.append_right (q.jobs.map (jobElem M (ctxRankOf hooks rank) q)) hP'

theorem queueElems_changePhase_to_waiting_sublist {M : Nat} {hooks : List Bytes} {rank : Bytes → Nat}
    (q : QueueData) (id : Nat) :
    (queueElems M (ctxRankOf hooks rank) (changePhase q id .waiting)).Sublist
      (queueElems M (ctxRankOf hooks rank) q) := by
  have hList : ∀ (xs : List Item),
      (queueListElems M (ctxRankOf hooks rank) (changePhase q id .waiting)
        (xs.map fun it => if it.id == id then { it with phase := .waiting } else it)).Sublist
        (queueListElems M (ctxRankOf hooks rank) q xs) := by
    intro xs
    induction xs with
    | nil => exact .slnil
    | cons x suf ih =>
      have hMapCbs : sourceCbsBehind (suf.map fun it => if it.id == id then { it with phase := .waiting } else it) =
          sourceCbsBehind suf := by
        unfold sourceCbsBehind
        rw [List.countP_map]
        apply List.countP_congr
        intro it _
        simp only [Function.comp_apply]
        split <;> simp [isSourceCompleteCb]
      have hMapIds : ((suf.map fun it => if it.id == id then { it with phase := .waiting } else it).map Item.id) =
          suf.map Item.id := by
        rw [List.map_map]
        apply List.map_congr_left
        intro it _
        simp only [Function.comp_apply]
        split <;> rfl
      simp only [List.map_cons, queueListElems]
      by_cases hEq : x.id = id
      · have hB : (x.id == id) = true := beq_iff_eq.mpr hEq
        simp only [hB, ↓reduceIte]
        cases x.phase with
        | waiting => exact ih
        | continued => exact List.Sublist.cons .cont ih
        | fresh => cases x.body <;> exact List.Sublist.cons _ ih
      · have hB : (x.id == id) = false := beq_false_of_ne hEq
        simp only [hB, Bool.false_eq_true, ↓reduceIte]
        cases x.phase with
        | waiting => exact ih
        | continued => exact List.Sublist.cons_cons .cont ih
        | fresh =>
          cases x.body with
          | callback _ => exact List.Sublist.cons_cons .callback ih
          | command cmd =>
            have hD : itemDepth (changePhase q id .waiting).jobs x
                (suf.map fun it => if it.id == id then { it with phase := .waiting } else it) =
                itemDepth q.jobs x suf := by
              unfold itemDepth; rw [hMapCbs]; simp only [changePhase, List.map_cons, hMapIds]
            have hCtx : contextAt (changePhase q id .waiting) x.context = contextAt q x.context := rfl
            rw [hD, hCtx]
            exact List.Sublist.cons_cons _ ih
  have hQSub : ∀ (qs : List (Option Nat × List Item)),
      ((qs.map fun e => (e.1, e.2.map fun it => if it.id == id then { it with phase := .waiting } else it)).flatMap
        (fun e => queueListElems M (ctxRankOf hooks rank) (changePhase q id .waiting) e.2)).Sublist
        (qs.flatMap (fun e => queueListElems M (ctxRankOf hooks rank) q e.2)) := by
    intro qs
    induction qs with
    | nil => exact .slnil
    | cons hd tl ih =>
      simp only [List.map_cons, List.flatMap_cons]
      exact (hList hd.2).append ih
  have hJobEq : (changePhase q id .waiting).jobs.map (jobElem M (ctxRankOf hooks rank) (changePhase q id .waiting)) =
      q.jobs.map (jobElem M (ctxRankOf hooks rank) q) := by
    apply List.map_congr_left
    intro j _
    refine jobElem_congr ⟨rfl, rfl⟩ ?_ ?_
    · intro _ _ _; exact suffixAfterItem_changePhase_cbs q id .waiting _
    · intro _ _; exact suffixAfterItem_changePhase_cbs q id .waiting _
  unfold queueElems
  rw [hJobEq]
  exact (hQSub q.queues).append (List.Sublist.refl _)

theorem queueElems_changePhase_drop_id_lt {M : Nat} {hooks : List Bytes} {rank : Bytes → Nat}
    {q : QueueData} {id : Nat} (wf : q.WellFormedWith (some id) surplus) {key : Option Nat} {head : Item} {tail : List Item}
    (hItems : items q key = head :: tail) (hId : head.id = id) (hReady : head.phase ≠ .waiting) :
    ∃ a, (queueElems M (ctxRankOf hooks rank) q).Perm
      (a :: queueElems M (ctxRankOf hooks rank) (changePhase q id .waiting)) := by
  cases hPh : head.phase with
  | waiting => exact (hReady hPh).elim
  | fresh =>
    obtain ⟨cmd, hBody⟩ : ∃ cmd, head.body = .command cmd := by
      obtain ⟨e, hE, x, hX, hXid, hCmd⟩ := wf.pendingHead id rfl
      have hGet : get q.queues key = some (head :: tail) := by
        unfold items at hItems
        cases hG : get q.queues key with
        | none => simp [hG] at hItems
        | some xs => simp only [hG, Option.getD_some] at hItems; rw [hItems]
      have hKeyMem : (key, head :: tail) ∈ q.queues := (get_eq_some_iff_mem q.queues wf.queueKeys key _).mp hGet
      have hXIn : x ∈ e.2 := List.mem_of_head? hX
      have hSameE : e = (key, head :: tail) := by
        by_cases h : e = (key, head :: tail)
        · exact h
        · exact (flatMap_nodup_disjoint wf.queueKeys wf.distinct hE hKeyMem h hXIn (List.mem_cons_self ..) (hXid.trans hId.symm)).elim
      subst hSameE
      simp only [List.head?_cons, Option.some.injEq] at hX
      subst hX
      exact hCmd
    rw [← hId]
    exact ⟨_, queueElems_head_fresh_to_waiting wf hItems hPh hBody⟩
  | continued =>
    have hGet : get q.queues key = some (head :: tail) := by
      unfold items at hItems
      cases hG : get q.queues key with
      | none => simp [hG] at hItems
      | some xs => simp only [hG, Option.getD_some] at hItems; rw [hItems]
    have hKeyMem : (key, head :: tail) ∈ q.queues := (get_eq_some_iff_mem q.queues wf.queueKeys key _).mp hGet
    have hChgQueues : (changePhase q id .waiting).queues = put q.queues key ({ head with phase := .waiting } :: tail) := by
      rw [← hId]
      have hAux : ∀ (qs : List (Option Nat × List Item)),
          (qs.map Prod.fst).Nodup → ((qs.flatMap Prod.snd).map Item.id).Nodup → (key, head :: tail) ∈ qs →
          (qs.map fun (k, xs) => (k, xs.map fun it => if it.id == head.id then { it with phase := .waiting } else it)) =
            put qs key ({ head with phase := .waiting } :: tail) := by
        intro qs
        induction qs with
        | nil => intro _ _ hm; cases hm
        | cons row rest ih =>
          obtain ⟨k0, v0⟩ := row
          intro hKNd hINd hm
          obtain ⟨hKFresh, hKRest⟩ := List.nodup_cons.mp hKNd
          rw [List.flatMap_cons, List.map_append, List.nodup_append] at hINd
          rcases List.mem_cons.mp hm with hEq | hInRest
          · cases hEq
            simp only [List.map_cons, put, beq_self_eq_true, ↓reduceIte]
            congr 1
            · congr 1
              have hTailNoHead : tail.map (fun it => if it.id == head.id then { it with phase := .waiting } else it) = tail := by
                apply list_map_id_of_mem
                intro it hit
                have hNe : it.id ≠ head.id := by
                  have hNdH := hINd.1
                  rw [List.map_cons, List.nodup_cons] at hNdH
                  intro eq
                  exact hNdH.1 (List.mem_map.mpr ⟨it, hit, eq⟩)
                simp [beq_false_of_ne hNe]
              exact congrArg ({ head with phase := .waiting } :: ·) hTailNoHead
            · apply list_map_id_of_mem
              intro e he
              have hNoHead : ∀ it ∈ e.2, it.id ≠ head.id := by
                intro it hit eq
                have hInR : it.id ∈ (rest.flatMap Prod.snd).map Item.id :=
                  List.mem_map.mpr ⟨it, List.mem_flatMap.mpr ⟨e, he, hit⟩, rfl⟩
                exact hINd.2.2 head.id (List.mem_cons_self ..) it.id hInR eq.symm
              exact Prod.ext rfl (list_map_id_of_mem (fun it hit => by simp [beq_false_of_ne (hNoHead it hit)]))
          · have hNeK : k0 ≠ key := fun eq => hKFresh (eq ▸ List.mem_map.mpr ⟨(key, head :: tail), hInRest, rfl⟩)
            have hB : (k0 == key) = false := beq_false_of_ne hNeK
            simp only [List.map_cons, put, hB, Bool.false_eq_true, ↓reduceIte]
            congr 1
            · have hNoHead : ∀ it ∈ v0, it.id ≠ head.id := by
                intro it hit eq
                have hInR : head.id ∈ (rest.flatMap Prod.snd).map Item.id :=
                  List.mem_map.mpr ⟨head, List.mem_flatMap.mpr ⟨(key, head :: tail), hInRest, List.mem_cons_self ..⟩, rfl⟩
                exact hINd.2.2 it.id (List.mem_map.mpr ⟨it, hit, rfl⟩) head.id hInR eq
              exact Prod.ext rfl (list_map_id_of_mem (fun it hit => by simp [beq_false_of_ne (hNoHead it hit)]))
            · exact ih hKRest hINd.2.1 hInRest
      exact hAux q.queues wf.queueKeys wf.distinct hKeyMem
    have hElemEq : ∀ xs, queueListElems M (ctxRankOf hooks rank) (changePhase q id .waiting) xs =
        queueListElems M (ctxRankOf hooks rank) q xs := fun xs =>
      queueListElems_congr (fun _ _ _ _ _ _ => rfl) (fun _ _ _ _ => ⟨rfl, rfl⟩)
    have hJobsEq : (changePhase q id .waiting).jobs.map (jobElem M (ctxRankOf hooks rank) (changePhase q id .waiting)) =
        q.jobs.map (jobElem M (ctxRankOf hooks rank) q) := by
      apply List.map_congr_left; intro j _
      refine jobElem_congr ⟨rfl, rfl⟩ (fun _ _ _ => suffixAfterItem_changePhase_cbs q id .waiting _)
        (fun _ _ => suffixAfterItem_changePhase_cbs q id .waiting _)
    obtain ⟨rest, hP1, hP2⟩ := flatMap_put_perm q.queues (queueListElems M (ctxRankOf hooks rank) q)
      key (head :: tail) ({ head with phase := .waiting } :: tail) hGet
    have hM1 : (changePhase q id .waiting).queues.flatMap (fun e => queueListElems M (ctxRankOf hooks rank) (changePhase q id .waiting) e.2) =
        (put q.queues key ({ head with phase := .waiting } :: tail)).flatMap (fun e => queueListElems M (ctxRankOf hooks rank) q e.2) := by
      rw [flatMap_congr (fun e _ => hElemEq e.2), hChgQueues]
    have hHeadStep : queueListElems M (ctxRankOf hooks rank) q (head :: tail) =
        .cont :: queueListElems M (ctxRankOf hooks rank) q ({ head with phase := .waiting } :: tail) := by
      simp only [queueListElems, hPh]
    refine ⟨.cont, ?_⟩
    unfold queueElems
    rw [hJobsEq, hM1]
    rw [hHeadStep] at hP1
    exact (List.Perm.append_right _ hP1).trans
      (by simpa only [List.cons_append] using List.Perm.cons .cont (List.Perm.append_right _ hP2.symm))

theorem belowMSet_cancel_head {α : Type} {r : α → α → Prop} {bound : α}
    {xs ys restX restY : List α}
    (hXs : xs.Perm (bound :: restX)) (hYs : ys.Perm (bound :: restY))
    (hBelow : BelowMSet r bound ys xs) : BelowMSet r bound restY restX := by
  obtain ⟨rep, keep, hRep, hK, hP⟩ := hBelow
  obtain ⟨keep', hKeepPerm, hKeepSub⟩ := perm_sublist_perm hK hXs
  cases hKeepSub with
  | cons _ hRestSub =>
    have hYToRest : BelowMSet r bound ys restX :=
      ⟨rep, keep', hRep, hRestSub, hP.trans (List.Perm.append_left rep hKeepPerm)⟩
    have hSubY : BelowMSet r bound restY ys :=
      belowMSet_trans (belowMSet_of_sublist (List.Sublist.cons bound (List.Sublist.refl restY)))
        (belowMSet_of_perm hYs.symm)
    exact belowMSet_trans hSubY hYToRest
  | cons_cons _ hRestSub =>
    rename_i keepRest
    have hPermBoth : (bound :: restY).Perm (bound :: (rep ++ keepRest)) :=
      (hYs.symm.trans hP).trans ((List.Perm.append_left rep hKeepPerm).trans
        (List.perm_middle (l₁ := rep) (l₂ := keepRest) (a := bound)))
    exact ⟨rep, keepRest, hRep, hRestSub, hPermBoth.cons_inv⟩

structure StepBelow (p : Params) (hooks : List Bytes) (calls : Bytes → Bytes → Prop)
    (M : Nat) (rank : Bytes → Nat) (pending : Option Nat) (bound : ElemKey) (a b : QueueData) (surplus : Option Nat → Nat := fun _ => 0) : Prop where
  wf : b.WellFormedWith pending surplus
  cb : CtxBound b
  cp : CtxPres a b
  cfg : b.cfgFinished = a.cfgFinished
  cap : b.capture = a.capture
  jobs : b.jobs = a.jobs
  openEq : ∀ k, b.openSources k = a.openSources k
  headIdPres : ∀ key head, (items a key).head? = some head →
    ∃ head', (items b key).head? = some head' ∧ head'.id = head.id ∧ head'.body = head.body ∧
      head'.context = head.context ∧ head'.client = head.client ∧
      (head.phase = .fresh → head'.phase = .fresh ∨ (pending = some head.id ∧ head'.phase = .continued)) ∧
      (head.phase = .continued → head'.phase = .continued) ∧
      sourceCbsBehind ((items b key).drop 1) = sourceCbsBehind ((items a key).drop 1) ∧
      itemDepth b.jobs head' ((items b key).drop 1) = itemDepth a.jobs head ((items a key).drop 1)
  oldOfLt : ∀ it ∈ b.allItems, it.id < a.nextId →
    ∃ old ∈ a.allItems, old.id = it.id ∧ old.body = it.body ∧ old.context = it.context ∧ old.client = it.client
  allItemsOk : ∀ it ∈ b.allItems,
    (∃ old ∈ a.allItems, old.id = it.id ∧ old.body = it.body ∧ old.context = it.context ∧ old.client = it.client) ∨
    ((∀ cmd, it.body = .command cmd → CmdInGraph p hooks calls (contextAt b it.context) cmd) ∧
     (∀ msg, it.body ≠ .callback (.parseError msg false)))
  elems : BelowMSet ElemLt bound (queueElems M (ctxRankOf hooks rank) b) (queueElems M (ctxRankOf hooks rank) a)
  droppedIfCont : ∀ key head tailA head', items a key = head :: tailA → head.phase = .fresh →
    (items b key).head? = some head' → head'.phase = .continued →
    (∀ cmd, head.body = .command cmd →
      bound = .active (globalTierOf (contextAt a head.context)) (M - itemDepth a.jobs head tailA) 1
        (ctxRankOf hooks rank (contextAt a head.context)) (cmdBlockDepth cmd) 1) →
    ∀ restA, (queueElems M (ctxRankOf hooks rank) a).Perm (bound :: restA) →
    BelowMSet ElemLt bound (queueElems M (ctxRankOf hooks rank) b) restA

theorem stepBelow_refl {p : Params} {hooks : List Bytes} {calls : Bytes → Bytes → Prop}
    {M : Nat} {rank : Bytes → Nat} {pending : Option Nat} {bound : ElemKey} {q : QueueData}
    (wf : q.WellFormedWith pending surplus) (cb : CtxBound q) :
    StepBelow (surplus := surplus) p hooks calls M rank pending bound q q where
  wf := wf
  cb := cb
  cp := ctxPres_refl q
  cfg := rfl
  cap := rfl
  jobs := rfl
  openEq := fun _ => rfl
  headIdPres := fun _ head h => ⟨head, h, rfl, rfl, rfl, rfl, fun hf => Or.inl hf, fun hc => hc, rfl, rfl⟩
  oldOfLt := fun it hit _ => ⟨it, hit, rfl, rfl, rfl, rfl⟩
  allItemsOk := fun it hit => Or.inl ⟨it, hit, rfl, rfl, rfl, rfl⟩
  elems := belowMSet_refl _
  droppedIfCont := fun _ head tailA head' hA hF hB hC _ => by
    rw [hA, List.head?_cons, Option.some.injEq] at hB; subst hB; rw [hF] at hC; cases hC

theorem stepBelow_trans {p : Params} {hooks : List Bytes} {calls : Bytes → Bytes → Prop}
    {M : Nat} {rank : Bytes → Nat} {pending : Option Nat} {bound : ElemKey} {a b c : QueueData}
    (wfA : a.WellFormedWith pending surplus) (cbA : CtxBound a)
    (ab : StepBelow (surplus := surplus) p hooks calls M rank pending bound a b)
    (bc : StepBelow (surplus := surplus) p hooks calls M rank pending bound b c) :
    StepBelow (surplus := surplus) p hooks calls M rank pending bound a c where
  wf := bc.wf
  cb := bc.cb
  cp := ctxPres_trans ab.cp bc.cp
  cfg := bc.cfg.trans ab.cfg
  cap := bc.cap.trans ab.cap
  jobs := bc.jobs.trans ab.jobs
  openEq := fun k => (bc.openEq k).trans (ab.openEq k)
  headIdPres := fun key head hA => by
    obtain ⟨hb, hHB, hId1, hB1, hC1, hCl1, hPh1, hCont1, hCbs1, hD1⟩ := ab.headIdPres key head hA
    obtain ⟨hc, hHC, hId2, hB2, hC2, hCl2, hPh2, hCont2, hCbs2, hD2⟩ := bc.headIdPres key hb hHB
    refine ⟨hc, hHC, hId2.trans hId1, hB2.trans hB1, hC2.trans hC1, hCl2.trans hCl1, ?_,
      fun hcA => hCont2 (hCont1 hcA), hCbs2.trans hCbs1, hD2.trans hD1⟩
    intro hF
    rcases hPh1 hF with hF1 | ⟨hPend, hC1'⟩
    · rcases hPh2 hF1 with hF2 | ⟨hPend2, hC2'⟩
      · exact Or.inl hF2
      · exact Or.inr ⟨hId1 ▸ hPend2, hC2'⟩
    · exact Or.inr ⟨hPend, hCont2 hC1'⟩
  oldOfLt := fun it hit hlt => by
    obtain ⟨m, hm, h1, h2, h3, h4⟩ := bc.oldOfLt it hit (Nat.lt_of_lt_of_le hlt ab.cp.1)
    obtain ⟨o, ho, h1', h2', h3', h4'⟩ := ab.oldOfLt m hm (h1 ▸ hlt)
    exact ⟨o, ho, h1'.trans h1, h2'.trans h2, h3'.trans h3, h4'.trans h4⟩
  allItemsOk := fun it hit => by
    rcases bc.allItemsOk it hit with ⟨m, hm, h1, h2, h3, h4⟩ | hNew
    · rcases ab.allItemsOk m hm with ⟨o, ho, h1', h2', h3', h4'⟩ | ⟨hCmd, hNoErr⟩
      · exact Or.inl ⟨o, ho, h1'.trans h1, h2'.trans h2, h3'.trans h3, h4'.trans h4⟩
      · right
        refine ⟨fun cmd hB => ?_, fun msg hE => hNoErr msg (h2.trans hE)⟩
        have hLt := ab.cb.items m hm
        obtain ⟨hNH, _, hFmt⟩ := bc.cp.2 m.context hLt
        rw [← h3]
        exact (cmdInGraph_congr hNH hFmt).mpr (hCmd cmd (h2.trans hB))
    · exact Or.inr hNew
  elems := belowMSet_trans bc.elems ab.elems
  droppedIfCont := fun key head tailA hc hLA hF hC hContC hBoundHead restA hPermA => by
    have hA : (items a key).head? = some head := by rw [hLA]; rfl
    obtain ⟨hb, hHB, hId1, hB1, hC1, hCl1, hPh1, hCont1, hCbs1, hD1⟩ := ab.headIdPres key head hA
    rcases hPh1 hF with hFB | ⟨hPend, hContB⟩
    · obtain ⟨hc', hHC', _, _, _, _, hPh2, _, _, _⟩ := bc.headIdPres key hb hHB
      rw [hC, Option.some.injEq] at hHC'; subst hHC'
      rcases hPh2 hFB with hFC | ⟨hPend2, _⟩
      · rw [hFC] at hContC; cases hContC
      · have hPendA : pending = some head.id := hId1 ▸ hPend2
        cases hLB : items b key with
        | nil => simp [hLB] at hHB
        | cons hdB tailB =>
          rw [hLB, List.head?_cons, Option.some.injEq] at hHB; subst hHB
          have hHdInA : head ∈ a.allItems := by
            unfold items at hLA
            cases hG : get a.queues key with
            | none => simp [hG] at hLA
            | some xs =>
              simp only [hG, Option.getD_some] at hLA
              have hMem := (get_eq_some_iff_mem a.queues wfA.queueKeys key xs).mp hG
              exact List.mem_flatMap.mpr ⟨(key, xs), hMem, by rw [hLA]; simp⟩
          obtain ⟨cmd, hCmdA⟩ : ∃ cmd, head.body = .command cmd := by
            obtain ⟨e, hE, x, hX, hXid, hCmd⟩ := wfA.pendingHead head.id hPendA
            have hXIn : x ∈ a.allItems := List.mem_flatMap.mpr ⟨e, hE, List.mem_of_head? hX⟩
            have hAt1 := itemAt_eq_some_of_mem a wfA.distinct hXIn
            have hAt2 := itemAt_eq_some_of_mem a wfA.distinct hHdInA
            rw [hXid] at hAt1
            have hEqX : x = head := Option.some.inj (hAt1.symm.trans hAt2)
            subst hEqX; exact hCmd
          have hBoundEq := hBoundHead cmd hCmdA
          have hCmdB : hdB.body = .command cmd := hB1.trans hCmdA
          have hPermB0 := queueElems_head_fresh_to_waiting (M := M) (hooks := hooks) (rank := rank)
            ab.wf hLB hFB hCmdB
          have hCtxLt := cbA.items head hHdInA
          obtain ⟨hNH, hGH, hFmt⟩ := ab.cp.2 head.context hCtxLt
          have hDropEq : itemDepth b.jobs hdB tailB = itemDepth a.jobs head tailA := by
            simpa [hLA, hLB] using hD1
          have hElemB : ElemKey.active (globalTierOf (contextAt b hdB.context)) (M - itemDepth b.jobs hdB tailB) 1
              (ctxRankOf hooks rank (contextAt b hdB.context)) (cmdBlockDepth cmd) 1 = bound := by
            rw [hBoundEq, hC1, hDropEq, globalTierOf_congr hNH hGH, ctxRankOf_congr hNH hFmt]
          rw [hElemB] at hPermB0
          have hCancel := belowMSet_cancel_head hPermA hPermB0 ab.elems
          have hBoundB : ∀ cmd', hdB.body = .command cmd' →
              bound = .active (globalTierOf (contextAt b hdB.context)) (M - itemDepth b.jobs hdB tailB) 1
                (ctxRankOf hooks rank (contextAt b hdB.context)) (cmdBlockDepth cmd') 1 := by
            intro cmd' hB'
            have hEqCmd : cmd' = cmd := by rw [hCmdB] at hB'; cases hB'; rfl
            subst hEqCmd; exact hElemB.symm
          have hDropBC := bc.droppedIfCont key hdB tailB hc hLB hFB hC hContC hBoundB _ hPermB0
          exact belowMSet_trans hDropBC hCancel
    · exact belowMSet_trans bc.elems (ab.droppedIfCont key head tailA hb hLA hF hHB hContB hBoundHead restA hPermA)

theorem stepBelow_of_structSame {p : Params} {hooks : List Bytes} {calls : Bytes → Bytes → Prop}
    {M : Nat} {rank : Bytes → Nat} {pending : Option Nat} {bound : ElemKey} {a b : QueueData}
    (wfA : a.WellFormedWith pending surplus) (cbA : CtxBound a)
    (s : StructSame a b) (hCap : b.capture = a.capture) :
    StepBelow (surplus := surplus) p hooks calls M rank pending bound a b where
  wf := wfA.of_structSame s
  cb := cbA.of_structSame s
  cp := ctxPres_of_structSame s
  cfg := s.cfgFinished
  cap := hCap
  jobs := s.jobs
  openEq := openSources_of_structSame s
  headIdPres := fun key head hA => by
    have hIt : items b key = items a key := by simp [items, s.queues]
    exact ⟨head, hIt.symm ▸ hA, rfl, rfl, rfl, rfl, fun hf => Or.inl hf, fun hc => hc, by rw [hIt], by rw [hIt, s.jobs]⟩
  oldOfLt := fun it hit _ => ⟨it, by simpa [QueueData.allItems, s.queues] using hit, rfl, rfl, rfl, rfl⟩
  allItemsOk := fun it hit => Or.inl ⟨it, by simpa [QueueData.allItems, s.queues] using hit, rfl, rfl, rfl, rfl⟩
  elems := by
    rw [queueElems_of_structSame wfA cbA s]
    exact belowMSet_refl _
  droppedIfCont := fun key head tailA head' hA hF hB hC _ => by
    have hIt : items b key = items a key := by simp [items, s.queues]
    rw [hIt, hA, List.head?_cons, Option.some.injEq] at hB; subst hB; rw [hF] at hC; cases hC

theorem stepBelow_of_ctx_same {p : Params} {hooks : List Bytes} {calls : Bytes → Bytes → Prop}
    {M : Nat} {rank : Bytes → Nat} {pending : Option Nat} {bound : ElemKey} {a b : QueueData}
    (wfA : a.WellFormedWith pending surplus) (wfB : b.WellFormedWith pending surplus)
    (cbA : CtxBound a) (cbB : CtxBound b)
    (hQ : b.queues = a.queues) (hJ : b.jobs = a.jobs)
    (hCfg : b.cfgFinished = a.cfgFinished) (hCap : b.capture = a.capture) (hCP : CtxPres a b) :
    StepBelow (surplus := surplus) p hooks calls M rank pending bound a b where
  wf := wfB
  cb := cbB
  cp := hCP
  cfg := hCfg
  cap := hCap
  jobs := hJ
  openEq := fun k => by simp [QueueData.openSources, QueueData.allItems, hQ, hJ]
  headIdPres := fun key head hA => by
    have hIt : items b key = items a key := by simp [items, hQ]
    exact ⟨head, hIt.symm ▸ hA, rfl, rfl, rfl, rfl, fun hf => Or.inl hf, fun hc => hc, by rw [hIt], by rw [hIt, hJ]⟩
  oldOfLt := fun it hit _ => ⟨it, by simpa [QueueData.allItems, hQ] using hit, rfl, rfl, rfl, rfl⟩
  allItemsOk := fun it hit => Or.inl ⟨it, by simpa [QueueData.allItems, hQ] using hit, rfl, rfl, rfl, rfl⟩
  elems := by
    rw [queueElems_of_ctx_same wfA cbA hQ hJ hCP]
    exact belowMSet_refl _
  droppedIfCont := fun key head tailA head' hA hF hB hC _ => by
    have hIt : items b key = items a key := by simp [items, hQ]
    rw [hIt, hA, List.head?_cons, Option.some.injEq] at hB; subst hB; rw [hF] at hC; cases hC

theorem stepBelow_writeCurrent {p : Params} {hooks : List Bytes} {calls : Bytes → Bytes → Prop}
    {M : Nat} {rank : Bytes → Nat} {pending : Option Nat} {bound : ElemKey} {q : QueueData}
    (wf : q.WellFormedWith pending surplus) (cb : CtxBound q)
    (id : Nat) (hIdLt : id < q.nextId) (cur : Option Find.FindState) (saved : Option Sessions.SavedTarget := none) :
    StepBelow (surplus := surplus) p hooks calls M rank pending bound q (writeCurrent q id cur saved) := by
  have hWf : (writeCurrent q id cur saved).WellFormedWith pending surplus := by
    cases cur with
    | none => exact wf
    | some c =>
      exact {
        distinct := wf.distinct
        contexts := fun it hit cmd hb => by
          by_cases hEq : it.context = id
          · subst hEq; simp [writeCurrent, get_put_same]
          · simp [writeCurrent, get_put_ne q.contexts id it.context _ (Ne.symm hEq)]; exact wf.contexts it hit cmd hb
        waiters := wf.waiters
        foreground := wf.foreground
        sourceDepth := wf.sourceDepth
        events := wf.events
        queueKeys := wf.queueKeys
        channelKeys := wf.channelKeys
        idBound := wf.idBound
        jobIds := wf.jobIds
        jobBound := wf.jobBound
        jobContexts := fun j hj hbg => by
          by_cases hEq : j.prepared.parent.context = id
          · rw [hEq]; simp [writeCurrent, get_put_same]
          · simp [writeCurrent, get_put_ne q.contexts id j.prepared.parent.context _ (Ne.symm hEq)]
            exact wf.jobContexts j hj hbg
        tailFresh := wf.tailFresh
        nonFreshCommand := wf.nonFreshCommand
        uniqueWaits := wf.uniqueWaits
        sourceJobs := wf.sourceJobs
        pendingHead := wf.pendingHead
      }
  have hQ : (writeCurrent q id cur saved).queues = q.queues := by cases cur <;> rfl
  have hJ : (writeCurrent q id cur saved).jobs = q.jobs := by cases cur <;> rfl
  have hCfg : (writeCurrent q id cur saved).cfgFinished = q.cfgFinished := by cases cur <;> rfl
  have hCap : (writeCurrent q id cur saved).capture = q.capture := by cases cur <;> rfl
  exact stepBelow_of_ctx_same wf hWf cb (writeCurrent_ctxBound q cb id cur saved hIdLt) hQ hJ hCfg hCap
    (ctxPres_writeCurrent q id cur saved)

theorem stepBelow_recordStep {p : Params} {hooks : List Bytes} {calls : Bytes → Bytes → Prop}
    {M : Nat} {rank : Bytes → Nat} {pending : Option Nat} {bound : ElemKey} {q : QueueData}
    (wf : q.WellFormedWith pending surplus) (cb : CtxBound q) (st : State) (prep : Prepared) (step : Step)
    (hCtxLt : prep.parent.context < q.nextId) :
    StepBelow (surplus := surplus) p hooks calls M rank pending bound q (recordStep q st prep step) := by
  let q1 := writeCurrent q prep.parent.context step.current (step.current.bind (saveContextTarget step.state))
  have h1 := stepBelow_writeCurrent (p := p) (hooks := hooks) (calls := calls) (M := M) (rank := rank)
    (bound := bound) wf cb prep.parent.context hCtxLt step.current (step.current.bind (saveContextTarget step.state))
  have hSS : StructSame q1 (recordStep q st prep step) := by
    have hPrintSS : ∀ (lines : List Bytes) (d : QueueData),
        StructSame d (lines.foldl (fun acc line => print st acc prep.client line) d) := by
      intro lines
      induction lines with
      | nil => intro d; exact StructSame.refl d
      | cons l ls ih => intro d; exact (print_structSame st d prep.client l).trans (ih _)
    have h2 := hPrintSS step.lines q1
    let q2 := step.lines.foldl (fun acc line => print st acc prep.client line) q1
    have h3 : StructSame q2 (if step.status == .error && step.error.isNone then reply q2 prep.client (.error none) else q2) := by
      split
      · exact reply_structSame q2 prep.client (.error none)
      · exact StructSame.refl q2
    let q3 := if step.status == .error && step.error.isNone then reply q2 prep.client (.error none) else q2
    have h4 : StructSame q3 (step.error.elim q3 (error st q3 prep.client (some prep.command))) := by
      cases step.error with
      | none => exact StructSame.refl q3
      | some msg => exact error_structSame st q3 prep.client (some prep.command) msg
    exact (h2.trans h3).trans h4
  have hCap : (recordStep q st prep step).capture = q1.capture := by
    unfold recordStep
    change (let q := q1;
      let q := step.lines.foldl (fun q line => print st q prep.client line) q;
      let q := if step.status == .error && step.error.isNone then reply q prep.client (.error none) else q;
      step.error.elim q (error st q prep.client (some prep.command))).capture = q1.capture
    have hReplyCap : ∀ (acc : QueueData) c r, (reply acc c r).capture = acc.capture := by
      intro acc c r; unfold reply; split
      · rfl
      · cases c with
        | none => rfl
        | some id => dsimp only; split <;> rfl
    have hPrintCap : ∀ (acc : QueueData) c line, (print st acc c line).capture = acc.capture := by
      intro acc c line; unfold print
      cases (clientAt st c).bind (printStream st) with
      | none => exact hReplyCap _ _ _
      | some _ => exact hReplyCap _ _ _
    have hErrorCap : ∀ (acc : QueueData) c cmd msg, (error st acc c cmd msg).capture = acc.capture := by
      intro acc c cmd msg; unfold error
      cases c with
      | none => dsimp only; split <;> exact hReplyCap _ _ _
      | some id =>
        cases clientAt st (some id) with
        | none => dsimp only; split <;> exact hReplyCap _ _ _
        | some cl => dsimp only; split <;> exact hReplyCap _ _ _
    have hFoldCap : ∀ (lines : List Bytes) (acc : QueueData),
        (lines.foldl (fun q line => print st q prep.client line) acc).capture = acc.capture := by
      intro lines
      induction lines with
      | nil => intro acc; rfl
      | cons l ls ih => intro acc; exact (ih _).trans (hPrintCap acc prep.client l)
    have hErrCap : ∀ (acc : QueueData),
        (step.error.elim acc (error st acc prep.client (some prep.command))).capture = acc.capture := by
      intro acc
      cases step.error with
      | none => rfl
      | some msg => exact hErrorCap acc prep.client (some prep.command) msg
    have hMidCap : ∀ (acc : QueueData),
        (if step.status == .error && step.error.isNone then reply acc prep.client (.error none) else acc).capture = acc.capture := by
      intro acc; split
      · exact hReplyCap acc prep.client (.error none)
      · rfl
    dsimp only
    exact (hErrCap _).trans ((hMidCap _).trans (hFoldCap _ _))
  have h2 := stepBelow_of_structSame (p := p) (hooks := hooks) (calls := calls) (M := M) (rank := rank)
    (bound := bound) h1.wf h1.cb hSS hCap
  exact stepBelow_of_ctx_same wf h2.wf cb h2.cb (hSS.queues.trans (by dsimp only [q1]; cases step.current <;> rfl))
    (hSS.jobs.trans (by dsimp only [q1]; cases step.current <;> rfl))
    (h2.cfg.trans h1.cfg) (h2.cap.trans h1.cap) (ctxPres_trans h1.cp h2.cp)

theorem stepBelow_append_commandBodies {p : Params} {hooks : List Bytes} {calls : Bytes → Bytes → Prop}
    {M : Nat} {rank : Bytes → Nat} {pending : Option Nat} {bound : ElemKey} {q : QueueData}
    (wf : q.WellFormedWith pending surplus) (cb : CtxBound q)
    (key : Option Nat) (ctx : Nat) (hCtx : ctx < q.nextId) (hCtxSome : (get q.contexts ctx).isSome = true)
    (cmds : List Command)
    (hCmdsOk : ∀ c ∈ cmds, CmdInGraph p hooks calls (contextAt q ctx) c)
    (hElemsLt : ElemLt .callback bound ∧
      ∀ c ∈ cmds, ElemLt (.active (globalTierOf (contextAt q ctx)) M 1
        (ctxRankOf hooks rank (contextAt q ctx)) (cmdBlockDepth c) 1) bound) :
    StepBelow (surplus := surplus) p hooks calls M rank pending bound q (append q key ctx (commandBodies cmds)) := by
  let newItems := (mkItems q key ctx (commandBodies cmds)).2
  let q' := append q key ctx (commandBodies cmds)
  have hWf' : q'.WellFormedWith pending surplus :=
    (append_wf wf key ctx (commandBodies cmds) (fun _ _ _ _ => hCtxSome) (fun b hb owner hB => by
      cases cmds with
      | nil => simp [commandBodies] at hb; subst hb; cases hB
      | cons c cs =>
        simp only [commandBodies, List.mem_map] at hb
        obtain ⟨_, _, rfl⟩ := hb
        cases hB)).1
  have hCb' : CtxBound q' := ctxBound_append wf cb key ctx hCtx (commandBodies cmds)
  have hCP : CtxPres q q' := ⟨Nat.le_add_right _ _, fun _ _ => ⟨rfl, rfl, rfl⟩⟩
  have hNewNoCb : ∀ x ∈ newItems, isSourceCompleteCb x = false := mkItems_no_sourceComplete q key ctx cmds
  have hNewGe : ∀ x ∈ newItems, q.nextId ≤ x.id := mkItems_id_ge q key ctx (commandBodies cmds)
  have hNoSrcNew : ∀ j ∈ q.jobs, ∀ b, j.work = .source b → b.tail ∉ newItems.map Item.id := by
    intro j hj b hw hm
    obtain ⟨x, hx, hxt⟩ := List.mem_map.mp hm
    obtain ⟨_, e, hE, _, ⟨t, hT, hTid⟩⟩ := wf.sourceJobs j hj b hw
    have hLt := wf.idBound t (List.mem_flatMap.mpr ⟨e, hE, hT⟩)
    have hGe := hNewGe x hx
    omega
  have hNewOk : ∀ it ∈ newItems, (∀ cmd, it.body = .command cmd → CmdInGraph p hooks calls (contextAt q' it.context) cmd) ∧
      (∀ msg, it.body ≠ .callback (.parseError msg false)) := by
    intro it hit
    unfold newItems mkItems at hit
    obtain ⟨⟨b, id⟩, hb, rfl⟩ := List.mem_map.mp hit
    have hbMem := mem_fst_of_mem_zipIdx hb
    cases cmds with
    | nil =>
      simp only [commandBodies, List.mem_singleton] at hbMem
      subst hbMem
      exact ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩
    | cons c cs =>
      simp only [commandBodies] at hbMem
      obtain ⟨cmd, hIn, rfl⟩ := List.mem_map.mp hbMem
      exact ⟨(fun cmd' h => by cases h; exact hCmdsOk cmd hIn), (fun _ h => by cases h)⟩
  obtain ⟨rep, hRepShape, hPerm⟩ := queueElems_append_commandBodies (M := M) (hooks := hooks) (rank := rank) wf key ctx cmds
  have hRepLt : ∀ e ∈ rep, ElemLt e bound := by
    intro e he
    rcases hRepShape e he with rfl | ⟨cmd, hIn, rfl⟩
    · exact hElemsLt.1
    · exact hElemsLt.2 cmd hIn
  refine {
    wf := hWf'
    cb := hCb'
    cp := hCP
    cfg := rfl
    cap := rfl
    jobs := rfl
    openEq := openSources_append_commandBodies wf key ctx cmds
    headIdPres := fun k head hA => by
      by_cases hEq : k = key
      · subst hEq
        have hIt : items q' k = items q k ++ newItems := by
          simp [q', append, items, setItems, mkItems, get_put_same, newItems]
        cases hL : items q k with
        | nil => simp [hL] at hA
        | cons hd tl =>
          rw [hL, List.head?_cons, Option.some.injEq] at hA; subst hA
          refine ⟨hd, by rw [hIt, hL]; rfl, rfl, rfl, rfl, rfl, fun hf => Or.inl hf, fun hc => hc, ?_, ?_⟩
          · rw [hIt, hL]
            simp only [List.cons_append, List.drop_succ_cons, List.drop_zero,
              sourceCbsBehind_append, sourceCbsBehind_eq_zero hNewNoCb, Nat.add_zero]
          · rw [hIt, hL]
            simp only [List.cons_append, List.drop_succ_cons, List.drop_zero]
            unfold itemDepth
            rw [sourceCbsBehind_append, sourceCbsBehind_eq_zero hNewNoCb, Nat.add_zero]
            congr 1
            apply sourceJobsCovering_congr
            intro j hj b hw
            have hNot := hNoSrcNew j hj b hw
            simp only [List.map_cons, List.map_append]
            by_cases hIn : b.tail ∈ hd.id :: tl.map Item.id
            · rw [List.contains_iff_mem.mpr (by
                rcases List.mem_cons.mp hIn with hE | hT
                · rw [hE]; exact List.mem_cons_self ..
                · exact List.mem_cons_of_mem _ (List.mem_append_left _ hT)),
                List.contains_iff_mem.mpr hIn]
            · have hNot1 : b.tail ∉ hd.id :: (tl.map Item.id ++ newItems.map Item.id) := by
                intro hm
                rcases List.mem_cons.mp hm with hE | hApp
                · exact hIn (by rw [hE]; exact List.mem_cons_self ..)
                · rcases List.mem_append.mp hApp with hT | hN
                  · exact hIn (List.mem_cons_of_mem _ hT)
                  · exact hNot hN
              have h1 : (hd.id :: (tl.map Item.id ++ newItems.map Item.id)).contains b.tail = false := by
                cases h : (hd.id :: (tl.map Item.id ++ newItems.map Item.id)).contains b.tail with
                | false => rfl
                | true => exact (hNot1 (List.contains_iff_mem.mp h)).elim
              have h2 : (hd.id :: tl.map Item.id).contains b.tail = false := by
                cases h : (hd.id :: tl.map Item.id).contains b.tail with
                | false => rfl
                | true => exact (hIn (List.contains_iff_mem.mp h)).elim
              rw [h1, h2]
      · have hIt : items q' k = items q k := by
          simp [q', append, items, setItems, mkItems, get_put_ne q.queues key k _ (Ne.symm hEq)]
        exact ⟨head, hIt.symm ▸ hA, rfl, rfl, rfl, rfl, fun hf => Or.inl hf, fun hc => hc, by rw [hIt], by rw [hIt]; rfl⟩
    oldOfLt := fun it hit hlt => by
      obtain ⟨e, hE, hIt⟩ := List.mem_flatMap.mp hit
      change e ∈ put q.queues key (items q key ++ newItems) at hE
      rcases put_mem_nodup q.queues wf.queueKeys key _ e hE with rfl | ⟨hOld, _⟩
      · rcases List.mem_append.mp hIt with hOldIt | hNewIt
        · unfold items at hOldIt
          cases hg : get q.queues key with
          | none => simp [hg] at hOldIt
          | some list =>
            simp only [hg, Option.getD_some] at hOldIt
            exact ⟨it, List.mem_flatMap.mpr ⟨(key, list), (get_eq_some_iff_mem q.queues wf.queueKeys key list).mp hg, hOldIt⟩, rfl, rfl, rfl, rfl⟩
        · have := hNewGe it hNewIt; omega
      · exact ⟨it, List.mem_flatMap.mpr ⟨e, hOld, hIt⟩, rfl, rfl, rfl, rfl⟩
    allItemsOk := fun it hit => by
      obtain ⟨e, hE, hIt⟩ := List.mem_flatMap.mp hit
      change e ∈ put q.queues key (items q key ++ newItems) at hE
      rcases put_mem_nodup q.queues wf.queueKeys key _ e hE with rfl | ⟨hOld, _⟩
      · rcases List.mem_append.mp hIt with hOldIt | hNewIt
        · unfold items at hOldIt
          cases hg : get q.queues key with
          | none => simp [hg] at hOldIt
          | some list =>
            simp only [hg, Option.getD_some] at hOldIt
            exact Or.inl ⟨it, List.mem_flatMap.mpr ⟨(key, list), (get_eq_some_iff_mem q.queues wf.queueKeys key list).mp hg, hOldIt⟩, rfl, rfl, rfl, rfl⟩
        · exact Or.inr (hNewOk it hNewIt)
      · exact Or.inl ⟨it, List.mem_flatMap.mpr ⟨e, hOld, hIt⟩, rfl, rfl, rfl, rfl⟩
    elems := belowMSet_of_add hRepLt hPerm
    droppedIfCont := fun k head tailA head' hA hF hB hC _ => by
      by_cases hEq : k = key
      · subst hEq
        have hIt : items q' k = items q k ++ newItems := by
          simp [q', append, items, setItems, mkItems, get_put_same, newItems]
        rw [hIt, hA, List.cons_append, List.head?_cons, Option.some.injEq] at hB; subst hB
        rw [hF] at hC; cases hC
      · have hIt : items q' k = items q k := by
          simp [q', append, items, setItems, mkItems, get_put_ne q.queues key k _ (Ne.symm hEq)]
        rw [hIt, hA, List.head?_cons, Option.some.injEq] at hB; subst hB; rw [hF] at hC; cases hC
  }

theorem stepBelow_insertAfter_commandBodies {p : Params} {hooks : List Bytes} {calls : Bytes → Bytes → Prop}
    {M : Nat} {rank : Bytes → Nat} {pending : Option Nat} {bound : ElemKey} {q : QueueData}
    (wf : q.WellFormedWith pending surplus) (cb : CtxBound q)
    (anchor : Nat) (client : Option Nat) (ctx : Nat) (hCtx : ctx < q.nextId) (hCtxSome : (get q.contexts ctx).isSome = true)
    (cmds : List Command)
    (hCmdsOk : ∀ c ∈ cmds, CmdInGraph p hooks calls (contextAt q ctx) c)
    (hElemsLt : ElemLt .callback bound ∧
      ∀ c ∈ cmds, ElemLt (.active (globalTierOf (contextAt q ctx))
        (M - (sourceCbsBehind (suffixAfterItem q.queues anchor) +
          sourceJobsCovering q.jobs ((suffixAfterItem q.queues anchor).map Item.id)))
        1 (ctxRankOf hooks rank (contextAt q ctx)) (cmdBlockDepth c) 1) bound) :
    StepBelow (surplus := surplus) p hooks calls M rank pending bound q (insertAfter q anchor client ctx (commandBodies cmds)).1 := by
  cases hf : q.queues.find? (fun entry => entry.2.any (·.id == anchor)) with
  | none =>
    have hEq : (insertAfter q anchor client ctx (commandBodies cmds)).1 = q := by unfold insertAfter; rw [hf]
    rw [hEq]
    exact stepBelow_refl wf cb
  | some entry =>
    obtain ⟨key, list⟩ := entry
    have hEntryMem : (key, list) ∈ q.queues := List.mem_of_find?_eq_some hf
    have hGet : get q.queues key = some list :=
      (get_eq_some_iff_mem q.queues wf.queueKeys key list).mpr hEntryMem
    have hHas := List.find?_some hf
    obtain ⟨anc, suf, hAft, hAncId, hListEq⟩ := span_split_mem list anchor hHas
    let before := (list.span (·.id != anchor)).1
    let newItems := (mkItems q client ctx (commandBodies cmds)).2
    let q' := (insertAfter q anchor client ctx (commandBodies cmds)).1
    have hQ'Eq : q' = setItems (mkItems q client ctx (commandBodies cmds)).1 key (before ++ [anc] ++ newItems ++ suf) := by
      dsimp only [q', insertAfter]
      rw [hf]
      dsimp only [before, newItems]
      rw [hAft]; rfl
    have hWf' : q'.WellFormedWith pending surplus :=
      (insertAfter_wf wf anchor client ctx (commandBodies cmds) (fun _ _ _ _ => hCtxSome) (fun b hb owner hB => by
        cases cmds with
        | nil => simp [commandBodies] at hb; subst hb; cases hB
        | cons c cs =>
          simp only [commandBodies, List.mem_map] at hb
          obtain ⟨_, _, rfl⟩ := hb
          cases hB)).1
    have hCb' : CtxBound q' := ctxBound_insertAfter wf cb anchor client ctx hCtx (commandBodies cmds)
    have hCP : CtxPres q q' := by
      rw [hQ'Eq]; exact ⟨Nat.le_add_right _ _, fun _ _ => ⟨rfl, rfl, rfl⟩⟩
    have hNewNoCb : ∀ x ∈ newItems, isSourceCompleteCb x = false := mkItems_no_sourceComplete q client ctx cmds
    have hNewGe : ∀ x ∈ newItems, q.nextId ≤ x.id := mkItems_id_ge q client ctx (commandBodies cmds)
    have hNoSrcNew : ∀ j ∈ q.jobs, ∀ b, j.work = .source b → b.tail ∉ newItems.map Item.id := by
      intro j hj b hw hm
      obtain ⟨x, hx, hxt⟩ := List.mem_map.mp hm
      obtain ⟨_, e, hE, _, ⟨t, hT, hTid⟩⟩ := wf.sourceJobs j hj b hw
      have hLt := wf.idBound t (List.mem_flatMap.mpr ⟨e, hE, hT⟩)
      have hGe := hNewGe x hx
      omega
    have hNewOk : ∀ it ∈ newItems, (∀ cmd, it.body = .command cmd → CmdInGraph p hooks calls (contextAt q' it.context) cmd) ∧
        (∀ msg, it.body ≠ .callback (.parseError msg false)) := by
      intro it hit
      unfold newItems mkItems at hit
      obtain ⟨⟨b, id⟩, hb, rfl⟩ := List.mem_map.mp hit
      have hbMem := mem_fst_of_mem_zipIdx hb
      have hCtxEq : contextAt q' ctx = contextAt q ctx := by rw [hQ'Eq]; rfl
      cases cmds with
      | nil =>
        simp only [commandBodies, List.mem_singleton] at hbMem
        subst hbMem
        exact ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩
      | cons c cs =>
        simp only [commandBodies] at hbMem
        obtain ⟨cmd, hIn, rfl⟩ := List.mem_map.mp hbMem
        exact ⟨(fun cmd' h => by cases h; rw [hCtxEq]; exact hCmdsOk cmd hIn), (fun _ h => by cases h)⟩
    obtain ⟨rep, hRepShape, hPerm⟩ := queueElems_insertAfter_commandBodies (M := M) (hooks := hooks) (rank := rank)
      wf anchor client ctx cmds
    have hRepLt : ∀ e ∈ rep, ElemLt e bound := by
      intro e he
      rcases hRepShape e he with rfl | ⟨cmd, hIn, rfl⟩
      · exact hElemsLt.1
      · exact hElemsLt.2 cmd hIn
    have hQ'It : items q' key = before ++ [anc] ++ newItems ++ suf := by
      rw [hQ'Eq]; simp [items, setItems, mkItems, get_put_same]
    have hQIt : items q key = before ++ anc :: suf := by
      unfold items; rw [hGet, Option.getD_some]; exact hListEq
    have hHeadSame : (items q' key).head? = (items q key).head? ∧
        sourceCbsBehind ((items q' key).drop 1) = sourceCbsBehind ((items q key).drop 1) ∧
        ∀ hd, (items q key).head? = some hd →
          itemDepth q'.jobs hd ((items q' key).drop 1) = itemDepth q.jobs hd ((items q key).drop 1) := by
      rw [hQ'It, hQIt]
      have hJ : q'.jobs = q.jobs := by rw [hQ'Eq]; rfl
      cases before with
      | nil =>
        refine ⟨rfl, ?_, fun hd hHd => ?_⟩
        · simp only [List.nil_append, List.cons_append, List.drop_succ_cons, List.drop_zero,
            sourceCbsBehind_append, sourceCbsBehind_eq_zero hNewNoCb, Nat.zero_add]
        · simp only [List.nil_append, List.cons_append, List.drop_succ_cons, List.drop_zero]
          unfold itemDepth
          rw [hJ, sourceCbsBehind_append, sourceCbsBehind_eq_zero hNewNoCb, Nat.zero_add]
          congr 1
          apply sourceJobsCovering_congr
          intro j hj b hw
          have hNot := hNoSrcNew j hj b hw
          simp only [List.map_cons, List.map_append]
          by_cases hIn : b.tail ∈ hd.id :: suf.map Item.id
          · rw [List.contains_iff_mem.mpr (by
              rcases List.mem_cons.mp hIn with hE | hS
              · rw [hE]; exact List.mem_cons_self ..
              · exact List.mem_cons_of_mem _ (List.mem_append_right _ hS)),
              List.contains_iff_mem.mpr hIn]
          · have hNot1 : b.tail ∉ hd.id :: (newItems.map Item.id ++ suf.map Item.id) := by
              intro hm
              rcases List.mem_cons.mp hm with hE | hApp
              · exact hIn (by rw [hE]; exact List.mem_cons_self ..)
              · rcases List.mem_append.mp hApp with hN | hS
                · exact hNot hN
                · exact hIn (List.mem_cons_of_mem _ hS)
            have h1 : (hd.id :: (newItems.map Item.id ++ suf.map Item.id)).contains b.tail = false := by
              cases h : (hd.id :: (newItems.map Item.id ++ suf.map Item.id)).contains b.tail with
              | false => rfl
              | true => exact (hNot1 (List.contains_iff_mem.mp h)).elim
            have h2 : (hd.id :: suf.map Item.id).contains b.tail = false := by
              cases h : (hd.id :: suf.map Item.id).contains b.tail with
              | false => rfl
              | true => exact (hIn (List.contains_iff_mem.mp h)).elim
            rw [h1, h2]
      | cons b0 bs =>
        refine ⟨rfl, ?_, fun hd _ => ?_⟩
        · simp only [List.cons_append, List.drop_succ_cons, List.drop_zero]
          rw [sourceCbsBehind_append, sourceCbsBehind_append, sourceCbsBehind_eq_zero hNewNoCb, Nat.add_zero,
            ← sourceCbsBehind_append]
          simp [List.append_assoc]
        · simp only [List.cons_append, List.drop_succ_cons, List.drop_zero]
          unfold itemDepth
          rw [hJ]
          have hCbsEq : sourceCbsBehind (((bs ++ [anc]) ++ newItems) ++ suf) = sourceCbsBehind (bs ++ anc :: suf) := by
            rw [sourceCbsBehind_append, sourceCbsBehind_append, sourceCbsBehind_eq_zero hNewNoCb, Nat.add_zero,
              ← sourceCbsBehind_append]
            simp [List.append_assoc]
          rw [hCbsEq]
          congr 1
          apply sourceJobsCovering_congr
          intro j hj b hw
          have hNot := hNoSrcNew j hj b hw
          have hL1 : bs ++ anc :: suf = (bs ++ [anc]) ++ suf := by simp [List.append_assoc]
          rw [hL1]
          simp only [List.map_cons, List.map_nil, List.map_append]
          by_cases hIn : b.tail ∈ hd.id :: ((bs.map Item.id ++ [anc.id]) ++ suf.map Item.id)
          · rw [List.contains_iff_mem.mpr (by
              rcases List.mem_cons.mp hIn with hE | hApp
              · rw [hE]; exact List.mem_cons_self ..
              · rcases List.mem_append.mp hApp with hBA | hS
                · exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ hBA))
                · exact List.mem_cons_of_mem _ (List.mem_append_right _ hS)),
              List.contains_iff_mem.mpr hIn]
          · have hNot1 : b.tail ∉ hd.id :: (((bs.map Item.id ++ [anc.id]) ++ newItems.map Item.id) ++ suf.map Item.id) := by
              intro hm
              rcases List.mem_cons.mp hm with hE | hApp
              · exact hIn (by rw [hE]; exact List.mem_cons_self ..)
              · rcases List.mem_append.mp hApp with hBAN | hS
                · rcases List.mem_append.mp hBAN with hBA | hN
                  · exact hIn (List.mem_cons_of_mem _ (List.mem_append_left _ hBA))
                  · exact hNot hN
                · exact hIn (List.mem_cons_of_mem _ (List.mem_append_right _ hS))
            have h1 : (hd.id :: (((bs.map Item.id ++ [anc.id]) ++ newItems.map Item.id) ++ suf.map Item.id)).contains b.tail = false := by
              cases h : (hd.id :: (((bs.map Item.id ++ [anc.id]) ++ newItems.map Item.id) ++ suf.map Item.id)).contains b.tail with
              | false => rfl
              | true => exact (hNot1 (List.contains_iff_mem.mp h)).elim
            have h2 : (hd.id :: ((bs.map Item.id ++ [anc.id]) ++ suf.map Item.id)).contains b.tail = false := by
              cases h : (hd.id :: ((bs.map Item.id ++ [anc.id]) ++ suf.map Item.id)).contains b.tail with
              | false => rfl
              | true => exact (hIn (List.contains_iff_mem.mp h)).elim
            rw [h1, h2]
    refine {
      wf := hWf'
      cb := hCb'
      cp := hCP
      cfg := by change q'.cfgFinished = q.cfgFinished; rw [hQ'Eq]; rfl
      cap := by change q'.capture = q.capture; rw [hQ'Eq]; rfl
      jobs := by change q'.jobs = q.jobs; rw [hQ'Eq]; rfl
      openEq := openSources_insertAfter_commandBodies wf anchor client ctx cmds
      headIdPres := fun k head hA => by
        by_cases hEq : k = key
        · subst hEq
          exact ⟨head, hHeadSame.1.trans hA, rfl, rfl, rfl, rfl, fun hf => Or.inl hf, fun hc => hc,
            hHeadSame.2.1, hHeadSame.2.2 head hA⟩
        · have hIt : items q' k = items q k := by
            rw [hQ'Eq]; simp [items, setItems, mkItems, get_put_ne q.queues key k _ (Ne.symm hEq)]
          have hJ : q'.jobs = q.jobs := by rw [hQ'Eq]; rfl
          exact ⟨head, hIt.symm ▸ hA, rfl, rfl, rfl, rfl, fun hf => Or.inl hf, fun hc => hc, by rw [hIt], by rw [hIt, hJ]⟩
      oldOfLt := fun it hit hlt => by
        change it ∈ q'.allItems at hit
        rw [hQ'Eq] at hit
        obtain ⟨e, hE, hIt⟩ := List.mem_flatMap.mp hit
        change e ∈ put q.queues key (before ++ [anc] ++ newItems ++ suf) at hE
        rcases put_mem_nodup q.queues wf.queueKeys key _ e hE with rfl | ⟨hOld, _⟩
        · rcases List.mem_append.mp hIt with h123 | h4
          · rcases List.mem_append.mp h123 with h12 | h3
            · have hInList : it ∈ list := by
                rw [hListEq]
                rcases List.mem_append.mp h12 with h1 | h2
                · exact List.mem_append_left _ h1
                · simp only [List.mem_singleton] at h2; subst h2; simp
              exact ⟨it, List.mem_flatMap.mpr ⟨(key, list), hEntryMem, hInList⟩, rfl, rfl, rfl, rfl⟩
            · have := hNewGe it h3; omega
          · exact ⟨it, List.mem_flatMap.mpr ⟨(key, list), hEntryMem, by rw [hListEq]; exact List.mem_append_right _ (List.mem_cons_of_mem anc h4)⟩, rfl, rfl, rfl, rfl⟩
        · exact ⟨it, List.mem_flatMap.mpr ⟨e, hOld, hIt⟩, rfl, rfl, rfl, rfl⟩
      allItemsOk := fun it hit => by
        change it ∈ q'.allItems at hit
        rw [hQ'Eq] at hit
        obtain ⟨e, hE, hIt⟩ := List.mem_flatMap.mp hit
        change e ∈ put q.queues key (before ++ [anc] ++ newItems ++ suf) at hE
        rcases put_mem_nodup q.queues wf.queueKeys key _ e hE with rfl | ⟨hOld, _⟩
        · rcases List.mem_append.mp hIt with h123 | h4
          · rcases List.mem_append.mp h123 with h12 | h3
            · have hInList : it ∈ list := by
                rw [hListEq]
                rcases List.mem_append.mp h12 with h1 | h2
                · exact List.mem_append_left _ h1
                · simp only [List.mem_singleton] at h2; subst h2; simp
              exact Or.inl ⟨it, List.mem_flatMap.mpr ⟨(key, list), hEntryMem, hInList⟩, rfl, rfl, rfl, rfl⟩
            · exact Or.inr (hNewOk it h3)
          · exact Or.inl ⟨it, List.mem_flatMap.mpr ⟨(key, list), hEntryMem, by rw [hListEq]; exact List.mem_append_right _ (List.mem_cons_of_mem anc h4)⟩, rfl, rfl, rfl, rfl⟩
        · exact Or.inl ⟨it, List.mem_flatMap.mpr ⟨e, hOld, hIt⟩, rfl, rfl, rfl, rfl⟩
      elems := belowMSet_of_add hRepLt hPerm
      droppedIfCont := fun k head tailA head' hA hF hB hC _ => by
        by_cases hEq : k = key
        · subst hEq
          rw [hHeadSame.1, hA, List.head?_cons, Option.some.injEq] at hB; subst hB; rw [hF] at hC; cases hC
        · have hIt : items q' k = items q k := by
            rw [hQ'Eq]; simp [items, setItems, mkItems, get_put_ne q.queues key k _ (Ne.symm hEq)]
          rw [hIt, hA, List.head?_cons, Option.some.injEq] at hB; subst hB; rw [hF] at hC; cases hC
    }

end Tmuxspec.Server.Queue
