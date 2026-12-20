import Tmuxspec.Server.HooksTerm

namespace Tmuxspec.Server.Queue

variable {surplus : Option Nat → Nat}

open Parse (bytes)

def ctxRankOf (hooks : List Bytes) (rank : Bytes → Nat) (c : Context) : Nat :=
  if !c.noHooks then hooks.length + 1
  else match get c.formats (bytes "hook") with
    | some h => if hooks.contains h then rank h else hooks.length
    | none => hooks.length

theorem ctxRankOf_congr {hooks : List Bytes} {rank : Bytes → Nat} {c1 c2 : Context}
    (hNH : c1.noHooks = c2.noHooks) (hFmt : c1.formats = c2.formats) :
    ctxRankOf hooks rank c1 = ctxRankOf hooks rank c2 := by
  simp [ctxRankOf, hNH, hFmt]

theorem globalTierOf_congr {c1 c2 : Context}
    (hNH : c1.noHooks = c2.noHooks) (hGH : c1.globalHook = c2.globalHook) :
    globalTierOf c1 = globalTierOf c2 := by
  simp [globalTierOf, hNH, hGH]

theorem cmdInGraphFlat_congr {p : Params} {hooks : List Bytes} {calls : Bytes → Bytes → Prop}
    {c1 c2 : Context} {cmd : Command}
    (hNH : c1.noHooks = c2.noHooks) (hFmt : c1.formats = c2.formats) :
    CmdInGraphFlat p hooks calls c1 cmd ↔ CmdInGraphFlat p hooks calls c2 cmd := by
  simp [CmdInGraphFlat, hNH, hFmt]

mutual
theorem valCmdsOk_congr {P Q : Command → Prop} (h : ∀ c, P c ↔ Q c)
    {file : Option Bytes} {verbose : Bool} : ∀ v : Parse.Value,
    ValCmdsOk P file verbose v ↔ ValCmdsOk Q file verbose v
  | .text _ => Iff.rfl
  | .block cmds => cmdListOk_congr h cmds

theorem cmdOkParse_congr {P Q : Command → Prop} (h : ∀ c, P c ↔ Q c)
    {file : Option Bytes} {verbose : Bool} : ∀ c : Parse.Cmd,
    CmdOkParse P file verbose c ↔ CmdOkParse Q file verbose c
  | .mk idx line grp fl args => and_congr (h (commandOf file verbose (.mk idx line grp fl args))) (valListOk_congr h args)

theorem cmdListOk_congr {P Q : Command → Prop} (h : ∀ c, P c ↔ Q c)
    {file : Option Bytes} {verbose : Bool} : ∀ cs : List Parse.Cmd,
    CmdListOk P file verbose cs ↔ CmdListOk Q file verbose cs
  | [] => Iff.rfl
  | c :: cs => and_congr (cmdOkParse_congr h c) (cmdListOk_congr h cs)

theorem valListOk_congr {P Q : Command → Prop} (h : ∀ c, P c ↔ Q c)
    {file : Option Bytes} {verbose : Bool} : ∀ vs : List Parse.Value,
    ValListOk P file verbose vs ↔ ValListOk Q file verbose vs
  | [] => Iff.rfl
  | v :: vs => and_congr (valCmdsOk_congr h v) (valListOk_congr h vs)
end

theorem cmdInGraph_congr {p : Params} {hooks : List Bytes} {calls : Bytes → Bytes → Prop}
    {c1 c2 : Context} {cmd : Command}
    (hNH : c1.noHooks = c2.noHooks) (hFmt : c1.formats = c2.formats) :
    CmdInGraph p hooks calls c1 cmd ↔ CmdInGraph p hooks calls c2 cmd := by
  unfold CmdInGraph
  rw [cmdInGraphFlat_congr hNH hFmt, valListOk_congr (fun _ => cmdInGraphFlat_congr hNH hFmt)]

theorem elemLt_cont_shellJob : ElemLt .cont .shellJob := Or.inl (by omega)
theorem elemLt_cont_active (g d s h b k : Nat) : ElemLt .cont (.active g d s h b k) := Or.inl (by omega)
theorem elemLt_callback_active (g d s h b k : Nat) : ElemLt .callback (.active g d s h b k) := Or.inl (by omega)
theorem elemLt_shellJob_active (g d s h b k : Nat) : ElemLt .shellJob (.active g d s h b k) := Or.inl (by omega)

theorem elemLt_active_gt {g1 g2 : Nat} (h : g1 < g2) (d1 d2 s1 s2 h1 h2 b1 b2 k1 k2 : Nat) :
    ElemLt (.active g1 d1 s1 h1 b1 k1) (.active g2 d2 s2 h2 b2 k2) :=
  Or.inr ⟨rfl, Or.inl h⟩

theorem elemLt_active_depth {d1 d2 : Nat} (h : d1 < d2) (g s1 s2 h1 h2 b1 b2 k1 k2 : Nat) :
    ElemLt (.active g d1 s1 h1 b1 k1) (.active g d2 s2 h2 b2 k2) :=
  Or.inr ⟨rfl, Or.inr ⟨rfl, Or.inl h⟩⟩

theorem elemLt_active_subtier {s1 s2 : Nat} (h : s1 < s2) (g d h1 h2 b1 b2 k1 k2 : Nat) :
    ElemLt (.active g d s1 h1 b1 k1) (.active g d s2 h2 b2 k2) :=
  Or.inr ⟨rfl, Or.inr ⟨rfl, Or.inr ⟨rfl, Or.inl h⟩⟩⟩

theorem elemLt_active_rank {h1 h2 : Nat} (h : h1 < h2) (g d s b1 b2 k1 k2 : Nat) :
    ElemLt (.active g d s h1 b1 k1) (.active g d s h2 b2 k2) :=
  Or.inr ⟨rfl, Or.inr ⟨rfl, Or.inr ⟨rfl, Or.inr ⟨rfl, Or.inl h⟩⟩⟩⟩

theorem elemLt_active_block {b1 b2 : Nat} (h : b1 < b2) (g d s hr k1 k2 : Nat) :
    ElemLt (.active g d s hr b1 k1) (.active g d s hr b2 k2) :=
  Or.inr ⟨rfl, Or.inr ⟨rfl, Or.inr ⟨rfl, Or.inr ⟨rfl, Or.inr ⟨rfl, Or.inl h⟩⟩⟩⟩⟩

theorem elemLt_active_kind {k1 k2 : Nat} (h : k1 < k2) (g d s hr b : Nat) :
    ElemLt (.active g d s hr b k1) (.active g d s hr b k2) :=
  Or.inr ⟨rfl, Or.inr ⟨rfl, Or.inr ⟨rfl, Or.inr ⟨rfl, Or.inr ⟨rfl, Or.inr ⟨rfl, Or.inl h⟩⟩⟩⟩⟩⟩

theorem elemLt_trans {a b c : ElemKey} (h1 : ElemLt a b) (h2 : ElemLt b c) : ElemLt a c := by
  have hT : ∀ k (x y z : Tuple k), TupleLt k x y → TupleLt k y z → TupleLt k x z := by
    intro k
    induction k with
    | zero => intro _ _ _ h; cases h
    | succ m ih =>
      intro ⟨a1, r1⟩ ⟨a2, r2⟩ ⟨a3, r3⟩ hxy hyz
      rcases hxy with h1 | ⟨rfl, h1⟩ <;> rcases hyz with h2 | ⟨rfl, h2⟩
      · exact Or.inl (Nat.lt_trans h1 h2)
      · exact Or.inl h1
      · exact Or.inl h2
      · exact Or.inr ⟨rfl, ih r1 r2 r3 h1 h2⟩
  exact hT 7 _ _ _ h1 h2

theorem term_bestClient_lt (srv : Find.Server) (s : Find.Session) (i : Nat)
    (h : Find.Resolution.bestClient srv s = some i) : i < srv.clients.length := by
  unfold Find.Resolution.bestClient at h
  have inv : ∀ (xs : List (Find.Client × Nat)) (acc : Option (Find.Client × Nat)),
      (∀ p, acc = some p → p.2 < srv.clients.length) →
      (∀ p ∈ xs, p.2 < srv.clients.length) →
      ∀ p, xs.foldl (fun best (c, idx) =>
        if c.session.isSome && (s.attached == 0 || c.session == some s.id) &&
            (best.all fun (b, _) => Find.Resolution.newer c.activity b.activity)
        then some (c, idx) else best) acc = some p → p.2 < srv.clients.length := by
    intro xs
    induction xs with
    | nil => intro acc hAcc _ p hp; exact hAcc p hp
    | cons hd tl ih =>
      intro acc hAcc hMem p hp
      apply ih _ _ (fun q hq => hMem q (List.mem_cons_of_mem _ hq)) p hp
      intro q hq
      dsimp only at hq
      split at hq
      · cases hq; exact hMem hd (List.mem_cons_self ..)
      · exact hAcc q hq
  obtain ⟨pair, hFold, rfl⟩ := Option.map_eq_some_iff.mp h
  exact inv srv.clients.zipIdx none (fun _ h => by cases h)
    (fun p hp => by have hz := List.mem_zipIdx hp; omega) pair hFold

theorem term_currentClient_lt (srv : Find.Server) (ctx : Find.Context) (i : Nat)
    (h : Find.Resolution.currentClient srv ctx = some i) : i < srv.clients.length := by
  unfold Find.Resolution.currentClient at h
  cases hc : ctx.client with
  | none =>
    simp only [hc, Find.Resolution.clientAt, Option.bind_none] at h
    obtain ⟨s, _, hBest⟩ := Option.bind_eq_some_iff.mp h
    exact term_bestClient_lt srv s i hBest
  | some k =>
    cases hAt : Find.Resolution.clientAt srv (some k) with
    | none =>
      simp only [hc, hAt] at h
      obtain ⟨s, _, hBest⟩ := Option.bind_eq_some_iff.mp h
      exact term_bestClient_lt srv s i hBest
    | some c =>
      simp only [hc, hAt] at h
      split at h
      · cases h
        simp only [Find.Resolution.clientAt, Option.bind_some] at hAt
        exact match Nat.lt_or_ge i srv.clients.length with
          | .inl lt => lt
          | .inr ge => by simp [List.getElem?_eq_none ge] at hAt
      · cases hIn : Find.Resolution.insidePane srv c with
        | none =>
          simp only [hIn] at h
          obtain ⟨s, _, hBest⟩ := Option.bind_eq_some_iff.mp h
          exact term_bestClient_lt srv s i hBest
        | some wp =>
          simp only [hIn] at h
          obtain ⟨s, _, hBest⟩ := Option.bind_eq_some_iff.mp h
          exact term_bestClient_lt srv s i hBest

theorem term_openSources_pos_iff (q : QueueData) (k : Option Nat) :
    q.openSources k > 0 ↔
      (∃ j ∈ q.jobs, sourceJobFor k j = true) ∨
      (∃ it ∈ q.allItems, sourceCallbackFor k it = true) := by
  unfold QueueData.openSources
  constructor
  · intro h
    have hOr : q.jobs.countP (sourceJobFor k) > 0 ∨ q.allItems.countP (sourceCallbackFor k) > 0 := by omega
    rcases hOr with hJ | hI
    · exact Or.inl (List.countP_pos_iff.mp hJ)
    · exact Or.inr (List.countP_pos_iff.mp hI)
  · intro h
    rcases h with ⟨j, hJ, hS⟩ | ⟨it, hIt, hCb⟩
    · have := List.countP_pos_iff.mpr ⟨j, hJ, hS⟩; omega
    · have := List.countP_pos_iff.mpr ⟨it, hIt, hCb⟩; omega

def isSourceJob (j : Job) : Bool :=
  match j.work with
  | .source _ => true
  | _ => false

theorem countP_partition_opt {α : Type} (xs : List α) (pred : α → Bool) (key : α → Option Nat)
    (n : Nat) (hBound : ∀ x ∈ xs, pred x = true → ∀ cid, key x = some cid → cid < n) :
    xs.countP pred =
      xs.countP (fun x => pred x && (key x == none)) +
      (List.range n).foldl (fun acc c => acc + xs.countP (fun x => pred x && (key x == some c))) 0 := by
  have hFoldAdd : ∀ (cs : List Nat) (init : Nat) (f : Nat → Nat),
      cs.foldl (fun acc c => acc + f c) init = init + cs.foldl (fun acc c => acc + f c) 0 := by
    intro cs
    induction cs with
    | nil => intro init f; simp
    | cons c rest ih =>
      intro init f
      simp only [List.foldl_cons, Nat.zero_add]
      rw [ih (init + f c), ih (f c)]
      omega
  have hStep : ∀ (a : α) (cs : List Nat), cs.Nodup →
      (cs.foldl (fun acc c => acc + (if (pred a && (key a == some c)) = true then 1 else 0)) 0) =
      if pred a && (match key a with | some c => cs.contains c | none => false) then 1 else 0 := by
    intro a cs hNd
    induction cs with
    | nil =>
      cases key a <;> simp
    | cons c rest ih =>
      obtain ⟨hNotIn, hRestNd⟩ := List.nodup_cons.mp hNd
      simp only [List.foldl_cons, Nat.zero_add]
      rw [hFoldAdd, ih hRestNd]
      cases hp : pred a with
      | false => simp
      | true =>
        cases hk : key a with
        | none => simp
        | some v =>
          by_cases hv : v = c
          · subst hv
            have hNotMem : rest.contains v = false := by
              cases h : rest.contains v with
              | false => rfl
              | true => exact (hNotIn (List.contains_iff_mem.mp h)).elim
            simp [hNotMem, hNotIn]
          · have hNeB : (some v == some c) = false := beq_false_of_ne (fun h => hv (Option.some.inj h))
            have hNotC : (c == v) = false := beq_false_of_ne (Ne.symm hv)
            simp [hNeB, List.contains_cons, hNotC, hv]
  induction xs with
  | nil =>
    have hZero : ∀ cs : List Nat, cs.foldl (fun acc _ => acc + 0) 0 = 0 := by
      intro cs; induction cs with
      | nil => rfl
      | cons _ rest ih => simp [List.foldl_cons]; exact ih
    simpa [List.countP_nil] using (hZero (List.range n)).symm
  | cons a as ih =>
    have hTail := ih (fun x hx => hBound x (List.mem_cons_of_mem a hx))
    have hSplit : ∀ (cs : List Nat) (init : Nat),
        cs.foldl (fun acc c => acc + ((a :: as).countP (fun x => pred x && (key x == some c)))) init =
        init + cs.foldl (fun acc c => acc + (if (pred a && (key a == some c)) = true then 1 else 0)) 0 +
          cs.foldl (fun acc c => acc + as.countP (fun x => pred x && (key x == some c))) 0 := by
      intro cs
      induction cs with
      | nil => intro init; simp
      | cons c rest ihc =>
        intro init
        simp only [List.foldl_cons, Nat.zero_add]
        rw [ihc, hFoldAdd rest (if (pred a && (key a == some c)) = true then 1 else 0),
          hFoldAdd rest (as.countP (fun x => pred x && (key x == some c))), List.countP_cons]
        omega
    rw [hSplit (List.range n) 0, hStep a (List.range n) List.nodup_range]
    simp only [List.countP_cons, Nat.zero_add]
    cases hp : pred a with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and, Nat.add_zero]
      omega
    | true =>
      cases hk : key a with
      | none =>
        have hNo : (none == (none : Option Nat)) = true := rfl
        simp only [↓reduceIte, Bool.true_and, hNo, Bool.and_false, Bool.false_eq_true, Nat.add_zero]
        omega
      | some cid =>
        have hLt : cid < n := hBound a (List.mem_cons_self ..) hp cid hk
        have hCont : (List.range n).contains cid = true :=
          List.contains_iff_mem.mpr (List.mem_range.mpr hLt)
        have hNeNone : (some cid == none) = false := rfl
        simp only [↓reduceIte, Bool.true_and, hCont, hNeNone, Bool.false_eq_true, Nat.add_zero]
        omega

theorem totalOpenSources_le {q : QueueData} {maxClients : Nat}
    (hOpenClients : ∀ cid, q.openSources (some cid) > 0 → cid < maxClients)
    (hOpenLe : ∀ k, q.openSources k ≤ 50) :
    q.jobs.countP isSourceJob + q.allItems.countP isSourceCompleteCb ≤ 50 * (maxClients + 1) := by
  have hJobs := countP_partition_opt q.jobs isSourceJob (fun j => j.prepared.client) maxClients (by
    intro j hj hS cid hCl
    apply hOpenClients cid
    exact (term_openSources_pos_iff q (some cid)).mpr (Or.inl ⟨j, hj, by
      unfold isSourceJob at hS
      unfold sourceJobFor
      cases hw : j.work with
      | shell _ _ => simp [hw] at hS
      | commands _ => simp [hw] at hS
      | source _ => simp [hw, hCl]⟩))
  let cbOwner : Item → Option Nat := fun it =>
    match it.body with
    | .callback (.sourceComplete o) => o
    | _ => none
  have hCbs := countP_partition_opt q.allItems isSourceCompleteCb cbOwner maxClients (by
    intro it hit hS cid hCl
    apply hOpenClients cid
    exact (term_openSources_pos_iff q (some cid)).mpr (Or.inr ⟨it, hit, by
      unfold isSourceCompleteCb at hS
      unfold cbOwner at hCl
      unfold sourceCallbackFor
      cases hb : it.body with
      | command _ => simp [hb] at hS
      | callback cb =>
        cases cb with
        | sourceComplete o => simp [hb] at hCl ⊢; exact hCl
        | _ => simp [hb] at hS⟩))
  have hJobEq : ∀ k, q.jobs.countP (fun j => isSourceJob j && (j.prepared.client == k)) =
      q.jobs.countP (sourceJobFor k) := by
    intro k
    apply List.countP_congr
    intro j _
    unfold isSourceJob sourceJobFor
    cases j.work <;> simp
  have hCbEq : ∀ k, q.allItems.countP (fun it => isSourceCompleteCb it && (cbOwner it == k)) =
      q.allItems.countP (sourceCallbackFor k) := by
    intro k
    apply List.countP_congr
    intro it _
    unfold isSourceCompleteCb cbOwner sourceCallbackFor
    cases it.body with
    | command _ => simp
    | callback cb => cases cb <;> simp
  have hFoldSum : ∀ (cs : List Nat) (f g : Nat → Nat),
      (∀ c ∈ cs, f c + g c ≤ 50) →
      cs.foldl (fun acc c => acc + f c) 0 + cs.foldl (fun acc c => acc + g c) 0 ≤ 50 * cs.length := by
    intro cs f g hFG
    have hShift : ∀ (xs : List Nat) (a b : Nat),
        xs.foldl (fun acc c => acc + f c) a + xs.foldl (fun acc c => acc + g c) b =
        a + b + (xs.foldl (fun acc c => acc + f c) 0 + xs.foldl (fun acc c => acc + g c) 0) := by
      intro xs
      induction xs with
      | nil => intro a b; simp
      | cons c rest ih =>
        intro a b
        simp only [List.foldl_cons, Nat.zero_add]
        rw [ih (a + f c) (b + g c), ih (f c) (g c)]
        omega
    induction cs with
    | nil => simp
    | cons c rest ih =>
      simp only [List.foldl_cons, Nat.zero_add, List.length_cons]
      rw [hShift rest (f c) (g c)]
      have hc := hFG c (List.mem_cons_self ..)
      have hr := ih (fun x hx => hFG x (List.mem_cons_of_mem c hx))
      omega
  rw [hJobs, hCbs]
  have hNone : q.jobs.countP (fun j => isSourceJob j && (j.prepared.client == none)) +
      q.allItems.countP (fun it => isSourceCompleteCb it && (cbOwner it == none)) ≤ 50 := by
    rw [hJobEq none, hCbEq none]
    exact hOpenLe none
  have hRange := hFoldSum (List.range maxClients)
    (fun c => q.jobs.countP (fun j => isSourceJob j && (j.prepared.client == some c)))
    (fun c => q.allItems.countP (fun it => isSourceCompleteCb it && (cbOwner it == some c)))
    (fun c _ => by rw [hJobEq (some c), hCbEq (some c)]; exact hOpenLe (some c))
  rw [List.length_range] at hRange
  omega

theorem totalOpenSources_lt {q : QueueData} {maxClients : Nat} {k0 : Option Nat}
    (hOpenClients : ∀ cid, q.openSources (some cid) > 0 → cid < maxClients)
    (hOpenLe : ∀ k, q.openSources k ≤ 50)
    (hStrict : q.openSources k0 < 50)
    (hK0 : ∀ cid, k0 = some cid → cid < maxClients) :
    q.jobs.countP isSourceJob + q.allItems.countP isSourceCompleteCb < 50 * (maxClients + 1) := by
  have hJobs := countP_partition_opt q.jobs isSourceJob (fun j => j.prepared.client) maxClients (by
    intro j hj hS cid hCl
    apply hOpenClients cid
    exact (term_openSources_pos_iff q (some cid)).mpr (Or.inl ⟨j, hj, by
      unfold isSourceJob at hS
      unfold sourceJobFor
      cases hw : j.work with
      | shell _ _ => simp [hw] at hS
      | commands _ => simp [hw] at hS
      | source _ => simp [hw, hCl]⟩))
  let cbOwner : Item → Option Nat := fun it =>
    match it.body with
    | .callback (.sourceComplete o) => o
    | _ => none
  have hCbs := countP_partition_opt q.allItems isSourceCompleteCb cbOwner maxClients (by
    intro it hit hS cid hCl
    apply hOpenClients cid
    exact (term_openSources_pos_iff q (some cid)).mpr (Or.inr ⟨it, hit, by
      unfold isSourceCompleteCb at hS
      unfold cbOwner at hCl
      unfold sourceCallbackFor
      cases hb : it.body with
      | command _ => simp [hb] at hS
      | callback cb =>
        cases cb with
        | sourceComplete o => simp [hb] at hCl ⊢; exact hCl
        | _ => simp [hb] at hS⟩))
  have hJobEq : ∀ k, q.jobs.countP (fun j => isSourceJob j && (j.prepared.client == k)) =
      q.jobs.countP (sourceJobFor k) := by
    intro k
    apply List.countP_congr
    intro j _
    unfold isSourceJob sourceJobFor
    cases j.work <;> simp
  have hCbEq : ∀ k, q.allItems.countP (fun it => isSourceCompleteCb it && (cbOwner it == k)) =
      q.allItems.countP (sourceCallbackFor k) := by
    intro k
    apply List.countP_congr
    intro it _
    unfold isSourceCompleteCb cbOwner sourceCallbackFor
    cases it.body with
    | command _ => simp
    | callback cb => cases cb <;> simp
  have hShift : ∀ (f g : Nat → Nat) (xs : List Nat) (a b : Nat),
      xs.foldl (fun acc c => acc + f c) a + xs.foldl (fun acc c => acc + g c) b =
      a + b + (xs.foldl (fun acc c => acc + f c) 0 + xs.foldl (fun acc c => acc + g c) 0) := by
    intro f g xs
    induction xs with
    | nil => intro a b; simp
    | cons c rest ih =>
      intro a b
      simp only [List.foldl_cons, Nat.zero_add]
      rw [ih (a + f c) (b + g c), ih (f c) (g c)]
      omega
  have hFoldLe : ∀ (cs : List Nat) (f g : Nat → Nat),
      (∀ c ∈ cs, f c + g c ≤ 50) →
      cs.foldl (fun acc c => acc + f c) 0 + cs.foldl (fun acc c => acc + g c) 0 ≤ 50 * cs.length := by
    intro cs f g hFG
    induction cs with
    | nil => simp
    | cons c rest ih =>
      simp only [List.foldl_cons, Nat.zero_add, List.length_cons]
      rw [hShift f g rest (f c) (g c)]
      have hc := hFG c (List.mem_cons_self ..)
      have hr := ih (fun x hx => hFG x (List.mem_cons_of_mem c hx))
      omega
  have hFoldLt : ∀ (cs : List Nat) (f g : Nat → Nat) (c0 : Nat),
      c0 ∈ cs → (∀ c ∈ cs, f c + g c ≤ 50) → f c0 + g c0 < 50 →
      cs.foldl (fun acc c => acc + f c) 0 + cs.foldl (fun acc c => acc + g c) 0 < 50 * cs.length := by
    intro cs f g c0 hc0 hFG hLt0
    induction cs with
    | nil => cases hc0
    | cons c rest ih =>
      simp only [List.foldl_cons, Nat.zero_add, List.length_cons]
      rw [hShift f g rest (f c) (g c)]
      rcases List.mem_cons.mp hc0 with rfl | hIn
      · have hr := hFoldLe rest f g (fun x hx => hFG x (List.mem_cons_of_mem c0 hx))
        omega
      · have hc := hFG c (List.mem_cons_self ..)
        have hr := ih hIn (fun x hx => hFG x (List.mem_cons_of_mem c hx))
        omega
  rw [hJobs, hCbs]
  cases k0 with
  | none =>
    have hNone : q.jobs.countP (fun j => isSourceJob j && (j.prepared.client == none)) +
        q.allItems.countP (fun it => isSourceCompleteCb it && (cbOwner it == none)) < 50 := by
      rw [hJobEq none, hCbEq none]
      exact hStrict
    have hRange := hFoldLe (List.range maxClients)
      (fun c => q.jobs.countP (fun j => isSourceJob j && (j.prepared.client == some c)))
      (fun c => q.allItems.countP (fun it => isSourceCompleteCb it && (cbOwner it == some c)))
      (fun c _ => by rw [hJobEq (some c), hCbEq (some c)]; exact hOpenLe (some c))
    rw [List.length_range] at hRange
    omega
  | some cid =>
    have hNone : q.jobs.countP (fun j => isSourceJob j && (j.prepared.client == none)) +
        q.allItems.countP (fun it => isSourceCompleteCb it && (cbOwner it == none)) ≤ 50 := by
      rw [hJobEq none, hCbEq none]
      exact hOpenLe none
    have hRange := hFoldLt (List.range maxClients)
      (fun c => q.jobs.countP (fun j => isSourceJob j && (j.prepared.client == some c)))
      (fun c => q.allItems.countP (fun it => isSourceCompleteCb it && (cbOwner it == some c)))
      cid (List.mem_range.mpr (hK0 cid rfl))
      (fun c _ => by rw [hJobEq (some c), hCbEq (some c)]; exact hOpenLe (some c))
      (by rw [hJobEq (some cid), hCbEq (some cid)]; exact hStrict)
    rw [List.length_range] at hRange
    omega

theorem dropWhile_sublist {α : Type} (p : α → Bool) (xs : List α) :
    (xs.dropWhile p).Sublist xs := by
  induction xs with
  | nil => exact List.Sublist.slnil
  | cons a as ih =>
    simp only [List.dropWhile_cons]
    split
    · exact List.Sublist.cons a ih
    · exact List.Sublist.refl _

theorem sublist_flatMap_of_mem {α β : Type} (f : α → List β) {xs : List α} {x : α} (h : x ∈ xs) :
    (f x).Sublist (xs.flatMap f) := by
  induction xs with
  | nil => cases h
  | cons a as ih =>
    rw [List.flatMap_cons]
    rcases List.mem_cons.mp h with rfl | hm
    · exact List.sublist_append_left (f x) _
    · exact (ih hm).trans (List.sublist_append_right _ _)

theorem suffixAfterItem_sublist_allItems (q : QueueData) (targetId : Nat) :
    (suffixAfterItem q.queues targetId).Sublist q.allItems := by
  unfold suffixAfterItem QueueData.allItems
  cases hF : q.queues.find? (fun e => e.2.any (·.id == targetId)) with
  | none => exact List.nil_sublist _
  | some entry =>
    have hMem : entry ∈ q.queues := List.mem_of_find?_eq_some hF
    have hDrop : ((entry.2.dropWhile (·.id != targetId)).drop 1).Sublist entry.2 :=
      (List.drop_sublist 1 _).trans (dropWhile_sublist _ entry.2)
    exact hDrop.trans (sublist_flatMap_of_mem Prod.snd hMem)

theorem sourceJobDepth_lt_M {q : QueueData} {maxClients : Nat} {j : Job} {batch : SourceBatch}
    (hOpenClients : ∀ cid, q.openSources (some cid) > 0 → cid < maxClients)
    (hOpenLe : ∀ k, q.openSources k ≤ 50)
    (hJ : j ∈ q.jobs) (hW : j.work = .source batch) :
    sourceJobDepth q batch < 50 * (maxClients + 1) := by
  have hTot := totalOpenSources_le hOpenClients hOpenLe
  have hSub := (suffixAfterItem_sublist_allItems q batch.tail).countP_le (p := isSourceCompleteCb)
  have hJPos : 0 < q.jobs.countP isSourceJob :=
    List.countP_pos_iff.mpr ⟨j, hJ, by simp [isSourceJob, hW]⟩
  unfold sourceJobDepth sourceCbsBehind
  omega

theorem no_sourceJob_in_ready_queue {q : QueueData} (wf : q.WellFormed surplus)
    {key : Option Nat} {item : Item} (hHead : (items q key).head? = some item)
    (hReady : item.phase ≠ .waiting) :
    ∀ j ∈ q.jobs, ∀ batch, j.work = .source batch → ∀ it ∈ items q key, it.id ≠ batch.tail := by
  intro j hJ batch hW it hIt hEq
  obtain ⟨hBg, entry, hE, ⟨itP, hItP, hIdP⟩, ⟨itT, hItT, hIdT⟩⟩ := wf.sourceJobs j hJ batch hW
  have hKeyMem : (key, items q key) ∈ q.queues := by
    unfold items at hHead ⊢
    cases hG : get q.queues key with
    | none => simp [hG] at hHead
    | some xs =>
      simp only [hG, Option.getD_some]
      exact (get_eq_some_iff_mem q.queues wf.queueKeys key xs).mp hG
  have hSameEntry : entry = (key, items q key) := by
    by_cases hEqE : entry = (key, items q key)
    · exact hEqE
    · exact (flatMap_nodup_disjoint wf.queueKeys wf.distinct hE hKeyMem hEqE hItT hIt (hIdT.trans hEq.symm)).elim
  subst hSameEntry
  obtain ⟨itW, hAtW, hPhW⟩ := wf.foreground j hJ hBg
  have hAtP : itemAt q j.prepared.parent.id = some itP :=
    hIdP ▸ itemAt_eq_some_of_mem q wf.distinct (List.mem_flatMap.mpr ⟨(key, items q key), hKeyMem, hItP⟩)
  rw [hAtP, Option.some.injEq] at hAtW
  subst hAtW
  cases hXs : items q key with
  | nil => simp [hXs] at hHead
  | cons hd tl =>
    rw [hXs] at hHead hItP
    simp only [List.head?_cons, Option.some.injEq] at hHead
    subst hHead
    rcases List.mem_cons.mp hItP with rfl | hInTl
    · exact hReady hPhW
    · have hFr := wf.tailFresh (key, hd :: tl) (hXs ▸ hKeyMem) itP hInTl
      rw [hPhW] at hFr; cases hFr

theorem unique_fg_job_in_queue {q : QueueData} (wf : q.WellFormed surplus)
    {j1 j2 : Job} (h1 : j1 ∈ q.jobs) (h2 : j2 ∈ q.jobs)
    (hBg1 : j1.background = false) (hBg2 : j2.background = false)
    {e : Option Nat × List Item} (hE : e ∈ q.queues)
    {p1 p2 : Item} (hp1 : p1 ∈ e.2) (hp2 : p2 ∈ e.2)
    (hid1 : p1.id = j1.prepared.parent.id) (hid2 : p2.id = j2.prepared.parent.id) :
    j1 = j2 := by
  obtain ⟨w1, hAt1, hPh1⟩ := wf.foreground j1 h1 hBg1
  obtain ⟨w2, hAt2, hPh2⟩ := wf.foreground j2 h2 hBg2
  have hA1 := hid1 ▸ itemAt_eq_some_of_mem q wf.distinct (List.mem_flatMap.mpr ⟨e, hE, hp1⟩)
  have hA2 := hid2 ▸ itemAt_eq_some_of_mem q wf.distinct (List.mem_flatMap.mpr ⟨e, hE, hp2⟩)
  rw [hA1, Option.some.injEq] at hAt1; subst hAt1
  rw [hA2, Option.some.injEq] at hAt2; subst hAt2
  have hSameP : p1 = p2 := by
    cases hList : e.2 with
    | nil => rw [hList] at hp1; cases hp1
    | cons hd tl =>
      rw [hList] at hp1 hp2
      rcases List.mem_cons.mp hp1 with rfl | hT1
      · rcases List.mem_cons.mp hp2 with rfl | hT2
        · rfl
        · have hF := wf.tailFresh e hE p2 (by rw [hList]; exact hT2)
          rw [hPh2] at hF; cases hF
      · have hF := wf.tailFresh e hE p1 (by rw [hList]; exact hT1)
        rw [hPh1] at hF; cases hF
  subst hSameP
  have hEqPar : j1.prepared.parent.id = j2.prepared.parent.id := hid1.symm.trans hid2
  have hNdFg : ((q.jobs.filter (fun j => !j.background)).map (fun j => j.prepared.parent.id)).Nodup := by
    have hU := wf.uniqueWaits
    unfold QueueData.waitRefs at hU
    exact (List.nodup_append.mp (List.nodup_append.mp hU).1).2.1
  have hF1 : j1 ∈ q.jobs.filter (fun j => !j.background) := List.mem_filter.mpr ⟨h1, by simp [hBg1]⟩
  have hF2 : j2 ∈ q.jobs.filter (fun j => !j.background) := List.mem_filter.mpr ⟨h2, by simp [hBg2]⟩
  have aux : ∀ (js : List Job), (js.map (fun j => j.prepared.parent.id)).Nodup →
      ∀ a ∈ js, ∀ b ∈ js, a.prepared.parent.id = b.prepared.parent.id → a = b := by
    intro js
    induction js with
    | nil => intro _ _ ha; cases ha
    | cons x xs ih =>
      intro hNd a ha b hb hEq
      obtain ⟨hNot, hRest⟩ := List.nodup_cons.mp hNd
      rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
      · rfl
      · exact (hNot (List.mem_map.mpr ⟨b, hb', hEq.symm⟩)).elim
      · exact (hNot (List.mem_map.mpr ⟨a, ha', hEq⟩)).elim
      · exact ih hRest a ha' b hb' hEq
  exact aux _ hNdFg j1 hF1 j2 hF2 hEqPar

theorem other_sourceJob_not_in_fg_queue {q : QueueData} (wf : q.WellFormed surplus)
    {j : Job} (hJ : j ∈ q.jobs) (hBg : j.background = false)
    {e : Option Nat × List Item} (hE : e ∈ q.queues)
    {p : Item} (hP : p ∈ e.2) (hPid : p.id = j.prepared.parent.id) :
    ∀ j2 ∈ q.jobs, j2.id ≠ j.id → ∀ b2, j2.work = .source b2 → ∀ it ∈ e.2, it.id ≠ b2.tail := by
  intro j2 hJ2 hNe b2 hW2 it hIt hEq
  obtain ⟨hBg2, e2, hE2, ⟨p2, hP2, hPid2⟩, ⟨t2, hT2, hTid2⟩⟩ := wf.sourceJobs j2 hJ2 b2 hW2
  have hEqE : e2 = e := by
    by_cases h : e2 = e
    · exact h
    · exact (flatMap_nodup_disjoint wf.queueKeys wf.distinct hE2 hE h hT2 hIt (hTid2.trans hEq.symm)).elim
  subst hEqE
  have hSame := unique_fg_job_in_queue wf hJ hJ2 hBg hBg2 hE hP hP2 hPid hPid2
  exact hNe (congrArg Job.id hSame.symm)

theorem foldlM_ok_of_total {α β ε : Type} (f : β → α → Except ε β) :
    ∀ (xs : List α) (init : β),
      (∀ acc x, x ∈ xs → ∃ next, f acc x = .ok next) →
      ∃ out, xs.foldlM f init = .ok out
  | [], init, _ => ⟨init, rfl⟩
  | x :: rest, init, hStep => by
    rw [List.foldlM_cons]
    obtain ⟨next, hNext⟩ := hStep init x (List.mem_cons_self ..)
    simp only [Bind.bind, Except.bind, hNext]
    exact foldlM_ok_of_total f rest next (fun acc y hy => hStep acc y (List.mem_cons_of_mem _ hy))

theorem except_bind_ok_of_exists {α β ε : Type} {e : Except ε α} {f : α → Except ε β}
    (h1 : ∃ a, e = .ok a) (h2 : ∀ a, e = .ok a → ∃ b, f a = .ok b) :
    ∃ b, (e >>= f) = .ok b := by
  obtain ⟨a, ha⟩ := h1
  simp only [Bind.bind, Except.bind, ha]
  exact h2 a ha

theorem sourceTree_glob_ok_of_total {tree : SourceTree}
    (hGlob : tree.classify.isSome = true ∨
      (tree.directories.all (·.all (· < 128)) && tree.files.all (fun f => f.1.all (· < 128))) = true)
    (cwd path : Bytes) : ∃ matches_, tree.glob cwd path = .ok matches_ := by
  have hMatch : ∀ pat name, (tree.classify.isSome = true ∨ ∀ b ∈ name, b < 128) →
      ∃ ok, matchPathPart tree pat name = .ok ok := by
    intro pat name hOk
    unfold matchPathPart
    split
    · exact ⟨false, rfl⟩
    · cases hCl : tree.classify with
      | some f => exact ⟨_, rfl⟩
      | none =>
        rcases hOk with hS | hAscii
        · simp [hCl] at hS
        · have hNoHigh : name.any (128 ≤ ·) = false := by
            apply List.any_eq_false.mpr
            intro b hb
            have hlt : b.toNat < 128 := hAscii b hb
            simp only [decide_eq_true_eq]
            intro hge
            have hgeN : 128 ≤ b.toNat := hge
            omega
          simp [hNoHigh]
  have hChildAscii : ∀ (p : List Bytes) (name : Bytes),
      (tree.directories.all (·.all (· < 128)) && tree.files.all (fun f => f.1.all (· < 128))) = true →
      name ∈ tree.children p → ∀ b ∈ name, b < 128 := by
    intro p name hA hMem b hb
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hA
    have hPathParts : ∀ (s : Bytes), (∀ c ∈ s, c < 128) → ∀ seg ∈ pathParts s, ∀ c ∈ seg, c < 128 := by
      intro s hs seg hSeg c hc
      unfold pathParts at hSeg
      have hInSplit := (List.mem_filter.mp hSeg).1
      have hMemSplit : ∀ (l : List UInt8) (t : List UInt8), t ∈ l.splitOn 47 → ∀ x ∈ t, x ∈ l := by
        intro l
        unfold List.splitOn List.splitOnP
        have hAux : ∀ (xs acc : List UInt8) (t : List UInt8),
            t ∈ List.splitOnPPrepend (· == 47) xs acc →
            ∀ x ∈ t, x ∈ xs ∨ x ∈ acc := by
          intro xs
          induction xs with
          | nil =>
            intro acc t ht x hx
            simp only [List.splitOnPPrepend, List.mem_singleton] at ht
            rw [ht] at hx
            exact Or.inr (List.mem_reverse.mp hx)
          | cons d ds ih =>
            intro acc t ht x hx
            simp only [List.splitOnPPrepend] at ht
            split at ht
            · rcases List.mem_cons.mp ht with rfl | ht'
              · exact Or.inr (List.mem_reverse.mp hx)
              · rcases ih [] t ht' x hx with h1 | h2
                · exact Or.inl (List.mem_cons_of_mem d h1)
                · cases h2
            · rcases ih (d :: acc) t ht x hx with h1 | h2
              · exact Or.inl (List.mem_cons_of_mem d h1)
              · rcases List.mem_cons.mp h2 with rfl | h3
                · exact Or.inl (List.mem_cons_self ..)
                · exact Or.inr h3
        intro t ht x hx
        rcases hAux l [] t ht x hx with h1 | h2
        · exact h1
        · cases h2
      exact hs c (hMemSplit s seg hInSplit c hc)
    have hPathKey : ∀ (s : Bytes), (∀ c ∈ s, c < 128) → ∀ seg ∈ pathKey s, ∀ c ∈ seg, c < 128 := by
      intro s hs
      unfold pathKey
      have hFold : ∀ (segs base : List Bytes),
          (∀ seg ∈ base, ∀ c ∈ seg, c < 128) →
          (∀ seg ∈ segs, ∀ c ∈ seg, c < 128) →
          ∀ seg ∈ segs.foldl pathPush base, ∀ c ∈ seg, c < 128 := by
        intro segs
        induction segs with
        | nil => intro base hb _; exact hb
        | cons u us ih =>
          intro base hb hus
          apply ih (pathPush base u) _ (fun seg h => hus seg (List.mem_cons_of_mem u h))
          intro seg hSeg c hc
          unfold pathPush at hSeg
          split at hSeg
          · exact hb seg hSeg c hc
          · split at hSeg
            · exact hb seg (List.dropLast_sublist base |>.subset hSeg) c hc
            · rcases List.mem_append.mp hSeg with h1 | h2
              · exact hb seg h1 c hc
              · simp only [List.mem_singleton] at h2; subst h2
                exact hus seg (List.mem_cons_self ..) c hc
      exact hFold (pathParts s) [] (fun _ h => by cases h) (hPathParts s hs)
    unfold SourceTree.children at hMem
    have hMemED : ∀ {xs : List Bytes} {x : Bytes}, x ∈ xs.eraseDups → x ∈ xs := by
      intro xs x hx
      unfold List.eraseDups List.eraseDupsBy at hx
      have hLoop : ∀ (l acc : List Bytes), x ∈ List.eraseDupsBy.loop (· == ·) l acc → x ∈ l ∨ x ∈ acc := by
        intro l
        induction l with
        | nil => intro acc h; exact Or.inr (List.mem_reverse.mp h)
        | cons a as iha =>
          intro acc h
          simp only [List.eraseDupsBy.loop] at h
          split at h
          · rcases iha acc h with h1 | h2
            · exact Or.inl (List.mem_cons_of_mem a h1)
            · exact Or.inr h2
          · rcases iha (a :: acc) h with h1 | h2
            · exact Or.inl (List.mem_cons_of_mem a h1)
            · rcases List.mem_cons.mp h2 with rfl | h3
              · exact Or.inl (List.mem_cons_self ..)
              · exact Or.inr h3
      rcases hLoop _ [] hx with h1 | h2
      · exact h1
      · cases h2
    have hInFM : name ∈ (tree.directories ++ (tree.files.map Prod.fst).filter (· != bytes "-")).filterMap
        (fun s => let key := pathKey s; if p.isPrefixOf key then key[p.length]? else none) :=
      hMemED hMem
    obtain ⟨s, hS, hEq⟩ := List.mem_filterMap.mp hInFM
    dsimp only at hEq
    split at hEq
    · have hInKey : name ∈ pathKey s := List.mem_of_getElem? hEq
      have hSAscii : ∀ c ∈ s, c < 128 := by
        rcases List.mem_append.mp hS with hD | hF
        · exact hA.1 s hD
        · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hF).1
          exact hA.2 f hf
      exact hPathKey s hSAscii name hInKey b hb
    · cases hEq
  have hGlobParts : ∀ (trS dirO : Bool) (parts : List (Bytes × Bytes)) (actual : List Bytes) (printed : Bytes),
      ∃ out, globPaths tree trS dirO parts actual printed = .ok out := by
    intro trS dirO parts
    induction parts with
    | nil =>
      intro actual printed
      unfold globPaths; dsimp only; split <;> exact ⟨_, rfl⟩
    | cons pair rest ih =>
      obtain ⟨seps, pat⟩ := pair
      intro actual printed
      unfold globPaths; dsimp only
      split
      · exact ⟨[], rfl⟩
      · have hFilterAux : ∀ (xs acc : List Bytes),
            (∀ nm ∈ xs, tree.classify.isSome = true ∨ ∀ b ∈ nm, b < 128) →
            ∃ ys, List.filterAuxM (matchPathPart tree pat) xs acc = .ok ys := by
          intro xs
          induction xs with
          | nil => intro acc _; exact ⟨acc, rfl⟩
          | cons u us ihu =>
            intro acc hAll
            obtain ⟨ok, hOk⟩ := hMatch pat u (hAll u (List.mem_cons_self ..))
            unfold List.filterAuxM
            simp only [Bind.bind, Except.bind, hOk]
            cases ok with
            | false => exact ihu acc (fun v hv => hAll v (List.mem_cons_of_mem u hv))
            | true => exact ihu (u :: acc) (fun v hv => hAll v (List.mem_cons_of_mem u hv))
        have hFilterM : ∀ (xs : List Bytes),
            (∀ nm ∈ xs, tree.classify.isSome = true ∨ ∀ b ∈ nm, b < 128) →
            ∃ ys, xs.filterM (matchPathPart tree pat) = .ok ys := by
          intro xs hAll
          obtain ⟨ys, hYs⟩ := hFilterAux xs [] hAll
          unfold List.filterM
          simp only [Functor.map, Except.map, hYs]
          exact ⟨ys.reverse, rfl⟩
        have hDot : ∀ b ∈ bytes ".", b < 128 := by decide +kernel
        have hDotDot : ∀ b ∈ bytes "..", b < 128 := by decide +kernel
        have hCandOk : ∀ nm ∈ (if startsDot pat then bytes "." :: bytes ".." :: tree.children actual else tree.children actual),
            tree.classify.isSome = true ∨ ∀ b ∈ nm, b < 128 := by
          intro nm hnm
          rcases hGlob with hCl | hAsc
          · exact Or.inl hCl
          · right
            split at hnm
            · rcases List.mem_cons.mp hnm with rfl | h1
              · exact hDot
              · rcases List.mem_cons.mp h1 with rfl | h2
                · exact hDotDot
                · exact hChildAscii actual nm hAsc h2
            · exact hChildAscii actual nm hAsc hnm
        obtain ⟨cands, hCands⟩ := hFilterM _ hCandOk
        have hMapM : ∀ (xs : List Bytes),
            ∃ ys, xs.mapM (fun name => globPaths tree trS dirO rest (pathPush actual name) (printed ++ seps ++ name)) = .ok ys := by
          intro xs
          induction xs with
          | nil => exact ⟨[], rfl⟩
          | cons u us ihu =>
            obtain ⟨y, hy⟩ := ih (pathPush actual u) (printed ++ seps ++ u)
            obtain ⟨ys, hys⟩ := ihu
            simp only [List.mapM_cons, Bind.bind, Except.bind, hy, hys, Pure.pure, Except.pure]
            exact ⟨_, rfl⟩
        obtain ⟨ys, hYs⟩ := hMapM cands
        simp only [Bind.bind, Except.bind, hCands, hYs, Pure.pure, Except.pure]
        exact ⟨_, rfl⟩
  unfold SourceTree.glob
  dsimp only
  split
  · split <;> exact ⟨_, rfl⟩
  · split
    · split
      · exact ⟨_, rfl⟩
      · exact except_bind_ok_of_exists (hGlobParts _ _ _ _ _) (fun _ _ => ⟨_, rfl⟩)
    · split
      · exact ⟨_, rfl⟩
      · exact except_bind_ok_of_exists (hGlobParts _ _ _ _ _) (fun _ _ => ⟨_, rfl⟩)

theorem readSource_ok_of_total {p : Params} {tree : SourceTree}
    (hTree : p.sourceTree = some tree)
    (hStdin : (get tree.files (bytes "-")).isSome = true ∨ (p.file (bytes "-")).isSome = true)
    (st : State) (client : Option Nat) (path : Bytes) :
    ∃ res, readSource p st client path = some res ∧
      ∀ text, res = .ok text → ((∃ p0, (p0, .ok text) ∈ tree.files) ∨ p.file (bytes "-") = some text) := by
  unfold readSource
  rw [hTree]
  dsimp only
  by_cases hDash : path = bytes "-"
  · subst hDash
    simp only [beq_self_eq_true, ↓reduceIte]
    cases hG : get tree.files (bytes "-") with
    | some val =>
      refine ⟨val, rfl, fun text hEq => ?_⟩
      subst hEq
      left
      unfold get at hG
      obtain ⟨pair, hFind, hSnd⟩ := Option.map_eq_some_iff.mp hG
      have hMem := List.mem_of_find?_eq_some hFind
      exact ⟨pair.1, hSnd ▸ hMem⟩
    | none =>
      rcases hStdin with h1 | h2
      · simp [hG] at h1
      · cases hF : p.file (bytes "-") with
        | none => simp [hF] at h2
        | some txt =>
          refine ⟨.ok txt, by simp [Option.orElse, hF], fun text hEq => ?_⟩
          cases hEq; exact Or.inr rfl
  · have hNeB : (path == bytes "-") = false := beq_false_of_ne hDash
    simp only [hNeB, Bool.false_eq_true, ↓reduceIte]
    refine ⟨_, rfl, fun text hEq => ?_⟩
    cases hR : tree.read path with
    | error e => simp [hR, Except.mapError] at hEq
    | ok txt =>
      simp only [hR, Except.mapError, Except.ok.injEq] at hEq
      subst hEq
      unfold SourceTree.read at hR
      simp only [hNeB, Bool.false_eq_true, ↓reduceIte] at hR
      cases hFind : tree.files.find? (fun p0 => p0.1 != bytes "-" && pathKey p0.1 == pathKey path) with
      | none => simp [hFind] at hR
      | some pair =>
        simp only [hFind] at hR
        have hMem := List.mem_of_find?_eq_some hFind
        exact Or.inl ⟨pair.1, hR ▸ hMem⟩

theorem expand_ok_of_total {p : Params}
    (hExp : ∀ st q inv target locals text, (p.expand p.given st q inv target locals text).isSome = true)
    (st : State) (q : QueueData) (prep : Prepared) (text : Bytes) (extra : Format.Locals := []) :
    ∃ out, expand p st q prep text extra = .ok out := by
  unfold expand
  dsimp only
  have h := hExp st q { client := prep.targetClient, current := resolvedCurrent st (contextAt q prep.parent.context) }
    prep.target (commandFormats q prep.parent prep.command.name ++ extra) text
  cases hE : p.expand p.given st q
      { client := prep.targetClient, current := resolvedCurrent st (contextAt q prep.parent.context) }
      prep.target (commandFormats q prep.parent prep.command.name ++ extra) text with
  | none => simp [hE] at h
  | some val => exact ⟨Parse.Lex.cString val, rfl⟩

theorem targetFor_ok_of_total {p : Params} {st : State}
    (hRes : ∀ ctx text kind flags, Find.resolve p.given.find (toFind p.given st) ctx text kind flags ≠ .fatal)
    (inv : Invocation) (tc : Option Nat) (cmd : Command) (spec : Option TargetSpec) :
    ∃ res, targetFor p (toFind p.given st) inv tc cmd spec = .ok res := by
  unfold targetFor
  cases spec with
  | none => exact ⟨_, rfl⟩
  | some sp =>
    dsimp only
    cases h : Find.resolve p.given.find (toFind p.given st) ⟨inv.client, inv.current⟩ (cmd.flag sp.flag) sp.kind sp.flags with
    | found _ => exact ⟨_, rfl⟩
    | failed _ _ _ => exact ⟨_, rfl⟩
    | fatal => exact (hRes ⟨inv.client, inv.current⟩ (cmd.flag sp.flag) sp.kind sp.flags h).elim

theorem prepare_ok_of_total {p : Params} {st : State}
    (hRes : ∀ ctx text kind flags, Find.resolve p.given.find (toFind p.given st) ctx text kind flags ≠ .fatal)
    (q : QueueData) (item : Item) (cmd : Command) (metadata : Metadata) :
    ∃ res, prepare p st q item cmd metadata = .ok res := by
  unfold prepare
  dsimp only
  split
  · exact ⟨_, rfl⟩
  · obtain ⟨r1, h1⟩ := targetFor_ok_of_total hRes (invocationFor p st q item)
      (Find.findClient (toFind p.given st) ⟨(invocationFor p st q item).client, (invocationFor p st q item).current⟩
        (metadata.targetClient.bind cmd.flag)) cmd metadata.source
    simp only [Bind.bind, Except.bind, h1]
    split
    · exact ⟨_, rfl⟩
    · obtain ⟨r2, h2⟩ := targetFor_ok_of_total hRes (invocationFor p st q item)
        (Find.findClient (toFind p.given st) ⟨(invocationFor p st q item).client, (invocationFor p st q item).current⟩
          (metadata.targetClient.bind cmd.flag)) cmd metadata.target
      simp only [h2, Pure.pure, Except.pure]
      exact ⟨_, rfl⟩

theorem shellResult_ok_of_total {p : Params}
    (hSh : ∀ cmd, (p.shellSignal cmd).isSome ≠ (p.shell cmd).isSome) (cmd : Bytes) :
    ∃ res, shellResult p cmd = .ok res := by
  unfold shellResult
  have h := hSh cmd
  cases h1 : p.shellSignal cmd <;> cases h2 : p.shell cmd
  · simp [h1, h2] at h
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · simp [h1, h2] at h

theorem notifyEventWaiters_ok_of_total {p : Params}
    (hExp : ∀ st q inv target locals text, (p.expand p.given st q inv target locals text).isSome = true)
    (hFilt : ∀ f, p.eventFilter = some f → ∀ st q c locals tmpl, (f st q c locals tmpl).isSome = true)
    (st : State) (q : QueueData) (payload : Hooks.Payload) :
    ∃ out, notifyEventWaiters p st q payload = .ok out := by
  unfold notifyEventWaiters
  refine except_bind_ok_of_exists (foldlM_ok_of_total _ _ _ ?_) (fun _ _ => ⟨_, rfl⟩)
  intro ⟨qd, kept⟩ w _
  dsimp only
  split
  · simp only [Pure.pure, Except.pure]; exact ⟨_, rfl⟩
  · cases hWf : w.filter with
    | none =>
      simp only [Pure.pure, Except.pure, Bind.bind, Except.bind, ↓reduceIte]
      exact ⟨_, rfl⟩
    | some tmpl =>
      cases hEF : p.eventFilter with
      | some f =>
        dsimp only
        split
        · rename_i heq
          have hS := (congrArg Option.isSome heq).symm.trans (hFilt f hEF st _ _ _ tmpl)
          cases hS
        · simp only [Pure.pure, Except.pure, Bind.bind, Except.bind]
          split <;> exact ⟨_, rfl⟩
      | none =>
        dsimp only
        split
        · rename_i heq
          have hS := (congrArg Option.isSome heq).symm.trans (hExp st _ {} {} _ tmpl)
          cases hS
        · simp only [Pure.pure, Except.pure, Bind.bind, Except.bind]
          split <;> exact ⟨_, rfl⟩

theorem hooks_occurrence_snapshot (g : Given) (st : State) (ev : Events.Event) (payload : Hooks.Payload)
    (h : Hooks.occurrence g st ev = some payload) : payload.snapshot = some st := by
  unfold Hooks.occurrence at h
  cases ev <;> dsimp only [Hooks.forSession, Hooks.forWindow, Hooks.forPane, Hooks.forLink,
    Hooks.onClientSession, Hooks.forClient, Bind.bind, Option.bind] at h
  all_goals try (cases Option.some.inj h; rfl)
  all_goals try cases h
  · split at h
    · cases h
    · dsimp only at h
      split at h
      · cases h
      · dsimp only at h; cases Option.some.inj h; rfl

theorem hooks_occurrence_name (g : Given) (st : State) (ev : Events.Event) (payload : Hooks.Payload)
    (h : Hooks.occurrence g st ev = some payload) :
    BuiltinEventName payload.name := by
  have hEq : (match ev with | .afterCommand .. | .commandError .. => False | _ => True) ∧
      payload.name = Events.eventName ev := by
    unfold Hooks.occurrence at h
    cases ev <;> dsimp only [Hooks.forSession, Hooks.forWindow, Hooks.forPane, Hooks.forLink,
      Hooks.onClientSession, Hooks.forClient, Bind.bind, Option.bind] at h
    all_goals try (cases Option.some.inj h; exact ⟨trivial, rfl⟩)
    all_goals try cases h
    · split at h
      · cases h
      · dsimp only at h
        split at h
        · cases h
        · dsimp only at h; cases Option.some.inj h; exact ⟨trivial, rfl⟩
  refine Or.inr (Or.inl ⟨ev, ?_, hEq.2⟩)
  cases ev <;> first | exact trivial | exact hEq.1

theorem hooks_observed_snapshot (g : Given) (before snap : State) (ev : Events.Event) (payload : Hooks.Payload)
    (h : Hooks.observed g before snap ev = some payload) : payload.snapshot = some snap := by
  unfold Hooks.observed at h
  cases hOcc : Hooks.occurrence g snap ev with
  | none => simp [hOcc, Bind.bind, Option.bind] at h
  | some p0 =>
    simp only [hOcc, Bind.bind, Option.bind, Option.some.injEq] at h
    rw [← h]
    exact hooks_occurrence_snapshot g snap ev p0 hOcc

theorem hooks_observed_name (g : Given) (before snap : State) (ev : Events.Event) (payload : Hooks.Payload)
    (h : Hooks.observed g before snap ev = some payload) : BuiltinEventName payload.name := by
  unfold Hooks.observed at h
  cases hOcc : Hooks.occurrence g snap ev with
  | none => simp [hOcc, Bind.bind, Option.bind] at h
  | some p0 =>
    simp only [hOcc, Bind.bind, Option.bind, Option.some.injEq] at h
    rw [← h]
    exact hooks_occurrence_name g snap ev p0 hOcc

theorem hooks_clientEvents_snapshot (g : Given) (before after : State) (name : Bytes)
    (events : List Bytes) (issuer : Option Nat) (payload : Hooks.Payload)
    (h : payload ∈ Hooks.clientEvents g before after name events issuer) :
    BuiltinEventName payload.name ∧ (payload.snapshot = some before ∨ payload.snapshot = some after) := by
  unfold Hooks.clientEvents at h
  obtain ⟨ev, _, hIn⟩ := List.mem_flatMap.mp h
  by_cases h1 : ev == bytes "client-session-changed"
  · simp only [h1, ↓reduceIte] at hIn
    obtain ⟨_, _, hSome⟩ := List.mem_filterMap.mp hIn
    split at hSome
    · cases Option.some.inj hSome
      exact ⟨Or.inr (Or.inl ⟨.clientSessionChanged 0 0 none, trivial, rfl⟩), Or.inr rfl⟩
    · cases hSome
  · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hIn
    by_cases h2 : ev == bytes "client-attached"
    · simp only [h2, ↓reduceIte] at hIn
      obtain ⟨_, _, hSome⟩ := List.mem_filterMap.mp hIn
      split at hSome
      · cases Option.some.inj hSome
        exact ⟨Or.inr (Or.inr (Or.inl (beq_iff_eq.mp h2))), Or.inr rfl⟩
      · cases hSome
    · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hIn
      by_cases h3 : (ev == bytes "client-detached" || ev == bytes "client-closed") = true
      · simp only [h3, ↓reduceIte] at hIn
        obtain ⟨_, _, hEq⟩ := List.mem_map.mp hIn
        rw [← hEq]
        refine ⟨?_, Or.inl rfl⟩
        rcases Bool.or_eq_true_iff.mp h3 with hDet | hCls
        · exact Or.inr (Or.inl ⟨.clientDetached [], trivial, beq_iff_eq.mp hDet⟩)
        · exact Or.inr (Or.inr (Or.inr (beq_iff_eq.mp hCls)))
      · simp [h3] at hIn

theorem delegatedEvents_list_stateOk {StateOk : State → Prop} {p : Params}
    {st : State} {q : QueueData} {prep : Prepared} {step : Step}
    (hSt : StateOk st) (hStepSt : StateOk step.state)
    (hPend : PendingHooksOk StateOk q)
    (hLife : q.pendingHooks = none → ∀ inv0, ∀ cmd ∈ prep.command.parsed.toList,
      ∀ occ ∈ (Events.lifecycleEvents p.given st inv0 cmd step).getD [], StateOk occ.1) :
    let lifecycle := prep.command.parsed.toList.flatMap fun cmd =>
      let inv : Invocation := { client := prep.client, current := resolvedCurrent st (contextAt q prep.parent.context) }
      eventsFromOccurrences p st ((Events.lifecycleEvents p.given st inv cmd step).getD [])
    ∀ ev ∈ q.pendingHooks.getD (lifecycle ++
      Hooks.clientEvents p.given st step.state prep.command.name step.events prep.targetClient),
      BuiltinEventName ev.name ∧ StateOk (ev.snapshot.getD step.state) := by
  intro lifecycle ev hEv
  cases hPH : q.pendingHooks with
  | some evs =>
    rw [hPH, Option.getD_some] at hEv
    have hP := hPend ev (by rw [hPH]; exact hEv)
    refine ⟨hP.1, ?_⟩
    cases hSn : ev.snapshot with
    | none => exact hStepSt
    | some s => exact hP.2 s hSn
  | none =>
    rw [hPH, Option.getD_none] at hEv
    rcases List.mem_append.mp hEv with hL | hC
    · obtain ⟨cmd, hCmdMem, hObs⟩ := List.mem_flatMap.mp hL
      unfold eventsFromOccurrences at hObs
      obtain ⟨⟨snap, e⟩, hOccMem, hObsEq⟩ := List.mem_filterMap.mp hObs
      have hSn := hooks_observed_snapshot p.given st snap e ev hObsEq
      refine ⟨hooks_observed_name p.given st snap e ev hObsEq, ?_⟩
      rw [hSn, Option.getD_some]
      exact hLife hPH _ cmd hCmdMem (snap, e) hOccMem
    · obtain ⟨hNm, hSn⟩ := hooks_clientEvents_snapshot p.given st step.state prep.command.name step.events prep.targetClient ev hC
      refine ⟨hNm, ?_⟩
      rcases hSn with hB | hA
      · rw [hB, Option.getD_some]; exact hSt
      · rw [hA, Option.getD_some]; exact hStepSt

theorem insertHook_ok_of_total {StateOk : State → Prop} {p : Params} {hooks : List Bytes}
    (hWT : HooksWellTyped StateOk p hooks)
    {st : State} (hSt : StateOk st) (q : QueueData) (prep : Prepared) (name : Bytes)
    (target : Option Find.FindState) (client : Option Nat) :
    ∃ out, insertHook p st q prep name target client = .ok out := by
  unfold insertHook
  dsimp only
  split
  · simp only [Pure.pure, Except.pure]; exact ⟨q, rfl⟩
  · cases hOpt : hookOption st ((target.orElse (fun _ => Find.Resolution.fromNothing (toFind p.given st) {})).getD {}) name with
    | none => simp only [Pure.pure, Except.pure]; exact ⟨q, rfl⟩
    | some loc =>
      obtain ⟨owner, entry⟩ := loc
      have hArr := (hWT st hSt _ name owner entry hOpt).1
      dsimp only
      refine except_bind_ok_of_exists (foldlM_ok_of_total _ _ _ ?_) (fun _ _ => ⟨_, rfl⟩)
      intro ⟨qd, tail⟩ pair hMem
      obtain ⟨idx, text, rfl, hOk⟩ := hArr pair ((List.mergeSort_perm _ _).mem_iff.mp hMem)
      dsimp only
      cases hHC : p.hookCommands st owner name idx text with
      | some cmds => simp only [Pure.pure, Except.pure]; exact ⟨_, rfl⟩
      | none =>
        rcases hOk with hS | hP
        · simp [hHC] at hS
        · have hIsOk := hP { client := client, current := (target.orElse (fun _ => Find.Resolution.fromNothing (toFind p.given st) {})).getD {} }
            ((target.orElse (fun _ => Find.Resolution.fromNothing (toFind p.given st) {})).getD {}) qd
          cases hEq : parseInto p { p.parseContext st { client := client, current := (target.orElse (fun _ => Find.Resolution.fromNothing (toFind p.given st) {})).getD {} }
              ((target.orElse (fun _ => Find.Resolution.fromNothing (toFind p.given st) {})).getD {}) with
              flags := { oneGroup := true, noAlias := true, parseOnly := true } } qd false text with
          | mk d1 rest =>
            cases rest with
            | mk res v =>
              cases res with
              | error e => rw [hEq] at hIsOk; cases hIsOk
              | ok cmds => exact ⟨insertAfter d1 tail client _ (commandBodies cmds), rfl⟩

theorem enqueueHook_ok_of_total {StateOk : State → Prop} {p : Params} {hooks : List Bytes}
    (hWT : HooksWellTyped StateOk p hooks)
    {st : State} (hSt : StateOk st) (q : QueueData) (name : Bytes) (target : Find.FindState)
    (formats : Hooks.Fields) (anchor : Option Item)
    (hName : (hookOption st (validCurrent (toFind p.given st) (Hooks.recover p.given st target)) name).isSome = true →
      name ∈ hooks ∨ BuiltinEventName name) :
    ∃ out, enqueueHook p st q name target formats anchor none false = .ok out := by
  unfold enqueueHook
  dsimp only
  cases hOpt : hookOption st (validCurrent (toFind p.given st) (Hooks.recover p.given st target)) name with
  | none => simp only [Pure.pure, Except.pure]; exact ⟨q, rfl⟩
  | some loc =>
    obtain ⟨owner, entry⟩ := loc
    have hVals := (hWT st hSt _ name owner entry hOpt).2 (hName (by rw [hOpt]; rfl))
    dsimp only
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine except_bind_ok_of_exists (foldlM_ok_of_total _ _ _ ?_) (fun _ _ => ⟨_, rfl⟩)
    intro ⟨qd, tail⟩ ⟨idx, text⟩ hMem
    simp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
    cases hHC : p.hookCommands st owner name idx text with
    | some cmds =>
      cases tail <;> exact ⟨_, rfl⟩
    | none =>
      rcases hVals (idx, text) hMem with hUser | hS | hP
      · split
        · simp only [hUser, ↓reduceIte]; exact ⟨_, rfl⟩
        · cases tail <;> exact ⟨_, rfl⟩
      · simp [hHC] at hS
      · split
        · rename_i msg heq
          dsimp only at heq
          by_cases hUser : Options.isUser name = true
          · simp only [hUser, ↓reduceIte]; exact ⟨_, rfl⟩
          · have hUF : Options.isUser name = false := by cases h : Options.isUser name <;> simp_all
            simp only [hUF, Bool.false_eq_true, ↓reduceIte] at heq
            have hIsOk := hP { client := anchor.bind Item.client, current := validCurrent (toFind p.given st) (Hooks.recover p.given st target) }
              (validCurrent (toFind p.given st) (Hooks.recover p.given st target)) qd
            rw [heq] at hIsOk
            cases hIsOk
        · cases tail <;> exact ⟨_, rfl⟩

theorem enqueueEvent_ok_of_total {StateOk : State → Prop} {p : Params} {hooks : List Bytes}
    (hWT : HooksWellTyped StateOk p hooks)
    (hExp : ∀ st q inv target locals text, (p.expand p.given st q inv target locals text).isSome = true)
    (hFilt : ∀ f, p.eventFilter = some f → ∀ st q c locals tmpl, (f st q c locals tmpl).isSome = true)
    (st : State) (q : QueueData) (payload : Hooks.Payload) (hooksFlag : Bool)
    (hName : BuiltinEventName payload.name)
    (hSnap : StateOk (payload.snapshot.getD st)) :
    ∃ out, enqueueEvent p st q payload hooksFlag = .ok out := by
  unfold enqueueEvent
  dsimp only
  split
  · obtain ⟨mid, hMid⟩ := enqueueHook_ok_of_total hWT hSnap q payload.name payload.target (Hooks.formats payload) none
      (fun _ => Or.inr hName)
    obtain ⟨out, hOut⟩ := notifyEventWaiters_ok_of_total hExp hFilt st mid payload
    simp only [Bind.bind, Except.bind, hMid, hOut]
    exact ⟨out, rfl⟩
  · exact notifyEventWaiters_ok_of_total hExp hFilt st q payload

theorem fireCommandHook_ok_of_total {StateOk : State → Prop} {p : Params} {hooks : List Bytes}
    (hWT : HooksWellTyped StateOk p hooks)
    (hExp : ∀ st q inv target locals text, (p.expand p.given st q inv target locals text).isSome = true)
    (hFilt : ∀ f, p.eventFilter = some f → ∀ st q c locals tmpl, (f st q c locals tmpl).isSome = true)
    {st : State} (hSt : StateOk st) (q : QueueData) (prep : Prepared) (name : Bytes)
    (target : Option Find.FindState) (client : Option Nat) :
    ∃ out, fireCommandHook p st q prep name target client = .ok out := by
  unfold fireCommandHook
  obtain ⟨mid, hMid⟩ := insertHook_ok_of_total hWT hSt q prep name target client
  simp only [Bind.bind, Except.bind, hMid]
  split
  · exact ⟨mid, rfl⟩
  · exact notifyEventWaiters_ok_of_total hExp hFilt st mid (commandEvent name prep.command)

theorem applyHooks_ok_of_total {StateOk : State → Prop} {p : Params} {hooks : List Bytes}
    (hWT : HooksWellTyped StateOk p hooks)
    (hExp : ∀ st q inv target locals text, (p.expand p.given st q inv target locals text).isSome = true)
    (hFilt : ∀ f, p.eventFilter = some f → ∀ st q c locals tmpl, (f st q c locals tmpl).isSome = true)
    {st : State} (hSt : StateOk st) (q : QueueData) (prep : Prepared) (metadata : Metadata) (disp : Disposition) :
    ∃ out, applyHooks p st q prep metadata disp = .ok out := by
  unfold applyHooks
  dsimp only
  split
  · exact fireCommandHook_ok_of_total hWT hExp hFilt hSt q prep (bytes "command-error") _ _
  · split
    · exact fireCommandHook_ok_of_total hWT hExp hFilt hSt q prep (bytes "after-" ++ prep.command.name) _ _
    · exact ⟨q, rfl⟩

theorem finish_ok_of_total {StateOk : State → Prop} {p : Params} {hooks : List Bytes}
    (hWT : HooksWellTyped StateOk p hooks)
    (hExp : ∀ st q inv target locals text, (p.expand p.given st q inv target locals text).isSome = true)
    (hFilt : ∀ f, p.eventFilter = some f → ∀ st q c locals tmpl, (f st q c locals tmpl).isSome = true)
    {st : State} (hSt : StateOk st) (q : QueueData) (key : Option Nat) (prep : Prepared)
    (metadata : Metadata) (disp : Disposition) :
    ∃ out, finish p st q key prep metadata disp = .ok out := by
  unfold finish
  obtain ⟨q1, h1⟩ := applyHooks_ok_of_total hWT hExp hFilt hSt q prep metadata disp
  simp only [Bind.bind, Except.bind, h1, Pure.pure, Except.pure]
  exact ⟨_, rfl⟩

theorem delegatedEvents_ok_of_total {StateOk : State → Prop} {p : Params} {hooks : List Bytes}
    (hWT : HooksWellTyped StateOk p hooks)
    (hExp : ∀ st q inv target locals text, (p.expand p.given st q inv target locals text).isSome = true)
    (hFilt : ∀ f, p.eventFilter = some f → ∀ st q c locals tmpl, (f st q c locals tmpl).isSome = true)
    {st : State} (hSt : StateOk st) (q : QueueData) (prep : Prepared) (step : Step)
    (hStepSt : StateOk step.state) (hPend : PendingHooksOk StateOk q)
    (hLife : p.literalCaller = true → q.pendingHooks = none → ∀ inv0, ∀ cmd ∈ prep.command.parsed.toList,
      ∀ occ ∈ (Events.lifecycleEvents p.given st inv0 cmd step).getD [], StateOk occ.1) :
    ∃ out, delegatedEvents p st q prep step = .ok out := by
  unfold delegatedEvents
  dsimp only
  cases hLit : p.literalCaller with
  | false => simp only [Bool.not_false, ↓reduceIte]; exact ⟨q, rfl⟩
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hFold : ∀ (evs : List Hooks.Payload) (d : QueueData) (hk : Bool),
        (∀ ev ∈ evs, BuiltinEventName ev.name ∧ StateOk (ev.snapshot.getD step.state)) →
        ∃ out, evs.foldlM (fun data event => enqueueEvent p step.state data event hk) d = .ok out := by
      intro evs
      induction evs with
      | nil => intro d _ _; exact ⟨d, rfl⟩
      | cons ev rest ih =>
        intro d hk hAll
        rw [List.foldlM_cons]
        have hEv0 := hAll ev (List.mem_cons_self ..)
        obtain ⟨m, hm⟩ := enqueueEvent_ok_of_total hWT hExp hFilt step.state d ev hk hEv0.1 hEv0.2
        simp only [Bind.bind, Except.bind, hm]
        exact ih m hk (fun x hx => hAll x (List.mem_cons_of_mem ev hx))
    exact hFold _ _ _ (delegatedEvents_list_stateOk hSt hStepSt hPend (hLife hLit))

theorem foldlM_fst_pendingHooks {α β : Type} (xs : List β) (d : QueueData) (t : α) (res : QueueData × α)
    (f : QueueData × α → β → Except Bytes (QueueData × α))
    (hStep : ∀ a b c, f a b = .ok c → c.1.pendingHooks = a.1.pendingHooks)
    (hf : xs.foldlM f (d, t) = .ok res) : res.1.pendingHooks = d.pendingHooks := by
  induction xs generalizing d t with
  | nil => simp only [List.foldlM_nil, Pure.pure, Except.pure, Except.ok.injEq] at hf; rw [← hf]
  | cons x xs' ih =>
    simp only [List.foldlM_cons, Bind.bind, Except.bind] at hf
    cases h1 : f (d, t) x with
    | error _ => rw [h1] at hf; simp at hf
    | ok m => rw [h1] at hf; exact (ih m.1 m.2 hf).trans (hStep (d, t) x m h1)

theorem guard_pendingHooks (p : Params) (st : State) (d : QueueData) (c : Option Nat) (k : String) (b : Bool) :
    (guard p st d c k b).pendingHooks = d.pendingHooks := by
  unfold guard
  cases c with
  | none => rfl
  | some id =>
    dsimp only
    split
    · split <;> rfl
    · rfl

theorem print_pendingHooks (st : State) (d : QueueData) (c : Option Nat) (line : Bytes) :
    (print st d c line).pendingHooks = d.pendingHooks := by
  have hR : (reply d c (.ok line)).pendingHooks = d.pendingHooks := by
    unfold reply
    split
    · rfl
    · cases c with
      | none => rfl
      | some id => dsimp only; split <;> rfl
  unfold print
  cases (clientAt st c).bind (printStream st) <;> exact hR

theorem insertAfter_pendingHooks (q : QueueData) (anchor : Nat) (client : Option Nat) (ctx : Nat) (bodies : List Body) :
    (insertAfter q anchor client ctx bodies).1.pendingHooks = q.pendingHooks := by
  unfold insertAfter
  split <;> rfl

theorem insertHook_pendingHooks {p : Params} {st : State} {q out : QueueData} {prep : Prepared}
    {name : Bytes} {target : Option Find.FindState} {client : Option Nat}
    (h : insertHook p st q prep name target client = .ok out) : out.pendingHooks = q.pendingHooks := by
  unfold insertHook at h
  dsimp only at h
  split at h
  · simp only [Pure.pure, Except.pure, Except.ok.injEq] at h; rw [← h]
  · cases hOpt : hookOption st ((target.orElse (fun _ => Find.Resolution.fromNothing (toFind p.given st) {})).getD {}) name with
    | none => rw [hOpt] at h; simp only [Pure.pure, Except.pure, Except.ok.injEq] at h; rw [← h]
    | some loc =>
      rw [hOpt] at h
      obtain ⟨owner, entry⟩ := loc
      dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at h
      split at h
      · cases h
      · rename_i res hF
        cases Option.some.inj (congrArg Except.toOption h)
        have hP := foldlM_fst_pendingHooks _ _ _ res _ (fun a b c hB => by
          rcases b with ⟨k, v⟩
          cases k <;> cases v <;> dsimp only at hB
          all_goals try cases hB
          split at hB
          · cases Option.some.inj (congrArg Except.toOption hB); exact insertAfter_pendingHooks ..
          · split at hB
            · cases hB
            · cases Option.some.inj (congrArg Except.toOption hB); exact insertAfter_pendingHooks ..) hF
        exact hP.trans (by unfold freshContext trackHook countHook; split <;> rfl)

theorem enqueueHook_pendingHooks {p : Params} {st : State} {q out : QueueData}
    {name : Bytes} {target : Find.FindState} {formats : Hooks.Fields} {anchor : Option Item}
    (h : enqueueHook p st q name target formats anchor none false = .ok out) :
    out.pendingHooks = q.pendingHooks := by
  unfold enqueueHook at h
  dsimp only at h
  cases hOpt : hookOption st (validCurrent (toFind p.given st) (Hooks.recover p.given st target)) name with
  | none => rw [hOpt] at h; simp only [Pure.pure, Except.pure, Except.ok.injEq] at h; rw [← h]
  | some loc =>
    rw [hOpt] at h
    obtain ⟨owner, entry⟩ := loc
    dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at h
    split at h
    · cases h
    · rename_i res hF
      cases Option.some.inj (congrArg Except.toOption h)
      have hP := foldlM_fst_pendingHooks _ _ _ res _ (fun a b c hB => by
        rcases a with ⟨aq, atail⟩
        simp only [Bool.false_eq_true, ↓reduceIte] at hB
        cases hHC : p.hookCommands st owner name b.1 b.2 with
        | some cmds =>
          simp only [hHC] at hB
          cases atail with
          | none => simp only [Except.ok.injEq] at hB; rw [← hB]; rfl
          | some _ => simp only [Except.ok.injEq] at hB; rw [← hB]; exact insertAfter_pendingHooks ..
        | none =>
          simp only [hHC] at hB
          split at hB
          · split at hB
            · simp only [Except.ok.injEq] at hB; rw [← hB]; rfl
            · cases hB
          · cases atail with
            | none => simp only [Except.ok.injEq] at hB; rw [← hB]; rfl
            | some _ => simp only [Except.ok.injEq] at hB; rw [← hB]; exact insertAfter_pendingHooks ..) hF
      exact hP

theorem notifyEventWaiters_pendingHooks {p : Params} {st : State} {q out : QueueData}
    {payload : Hooks.Payload}
    (h : notifyEventWaiters p st q payload = .ok out) : out.pendingHooks = q.pendingHooks := by
  unfold notifyEventWaiters at h
  dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at h
  split at h
  · cases h
  · rename_i res hF
    cases Option.some.inj (congrArg Except.toOption h)
    have hPrintFold : ∀ (fs : List (Bytes × Bytes)) (c : Option Nat) (x : QueueData),
        (fs.foldl (fun q (kv : Bytes × Bytes) => print st q c (kv.1 ++ [61] ++ kv.2)) x).pendingHooks = x.pendingHooks := by
      intro fs c
      induction fs with
      | nil => intro x; rfl
      | cons _ tl ih => intro x; simp only [List.foldl_cons, ih, print_pendingHooks]
    exact foldlM_fst_pendingHooks _ _ _ res _ (fun a w c hB => by
      split at hB
      · cases Option.some.inj (congrArg Except.toOption hB); rfl
      · have hQP : (if w.verbose = true then (eventPrintFields payload).foldl (fun q kv => print st q ((itemAt a.1 w.item).bind Item.client) (kv.1 ++ [61] ++ kv.2)) a.1 else a.1).pendingHooks = a.1.pendingHooks := by
          split
          · exact hPrintFold _ _ a.1
          · rfl
        split at hB
        · cases Option.some.inj (congrArg Except.toOption hB); exact hQP
        · split at hB
          · cases hB
          · split at hB <;> (cases Option.some.inj (congrArg Except.toOption hB); exact hQP)) hF

theorem enqueueEvent_pendingHooks {p : Params} {st : State} {q out : QueueData}
    {payload : Hooks.Payload} {doHooks : Bool}
    (h : enqueueEvent p st q payload doHooks = .ok out) : out.pendingHooks = q.pendingHooks := by
  unfold enqueueEvent at h
  dsimp only at h
  split at h
  · cases hE : enqueueHook p (payload.snapshot.getD st) q payload.name payload.target (Hooks.formats payload) with
    | error _ => simp [hE, Bind.bind, Except.bind] at h
    | ok mid =>
      simp only [hE, Bind.bind, Except.bind] at h
      exact (notifyEventWaiters_pendingHooks h).trans (enqueueHook_pendingHooks hE)
  · simp only [Bind.bind, Except.bind] at h
    exact notifyEventWaiters_pendingHooks h

theorem fireCommandHook_pendingHooks {p : Params} {st : State} {q out : QueueData}
    {prep : Prepared} {name : Bytes} {target : Option Find.FindState} {client : Option Nat}
    (h : fireCommandHook p st q prep name target client = .ok out) : out.pendingHooks = q.pendingHooks := by
  unfold fireCommandHook at h
  cases hI : insertHook p st q prep name target client with
  | error _ => simp [hI, Bind.bind, Except.bind] at h
  | ok mid =>
    simp only [hI, Bind.bind, Except.bind] at h
    split at h
    · simp only [Pure.pure, Except.pure, Except.ok.injEq] at h; rw [← h]; exact insertHook_pendingHooks hI
    · exact (notifyEventWaiters_pendingHooks h).trans (insertHook_pendingHooks hI)

theorem applyHooks_pendingHooks {p : Params} {st : State} {q out : QueueData}
    {prep : Prepared} {md : Metadata} {disp : Disposition}
    (h : applyHooks p st q prep md disp = .ok out) : out.pendingHooks = q.pendingHooks := by
  unfold applyHooks at h; dsimp only at h
  split at h
  · exact fireCommandHook_pendingHooks h
  · split at h
    · exact fireCommandHook_pendingHooks h
    · simp only [Except.ok.injEq] at h; rw [← h]

theorem finish_pendingHooks {p : Params} {st : State} {q out : QueueData}
    {key : Option Nat} {prep : Prepared} {md : Metadata} {disp : Disposition}
    (h : finish p st q key prep md disp = .ok out) : out.pendingHooks = q.pendingHooks := by
  unfold finish at h
  cases hA : applyHooks p st q prep md disp with
  | error _ => simp [hA, Bind.bind, Except.bind] at h
  | ok mid =>
    simp only [hA, Bind.bind, Except.bind, Pure.pure, Except.pure, Except.ok.injEq] at h
    rw [← h]
    cases disp <;> exact (guard_pendingHooks p st mid _ _ _).trans (applyHooks_pendingHooks hA)

theorem foldlM_fst_jobs {α β : Type} (xs : List β) (d : QueueData) (t : α) (res : QueueData × α)
    (f : QueueData × α → β → Except Bytes (QueueData × α))
    (hStep : ∀ a b c, f a b = .ok c → c.1.jobs = a.1.jobs)
    (hf : xs.foldlM f (d, t) = .ok res) : res.1.jobs = d.jobs := by
  induction xs generalizing d t with
  | nil => simp only [List.foldlM_nil, Pure.pure, Except.pure, Except.ok.injEq] at hf; rw [← hf]
  | cons x xs' ih =>
    simp only [List.foldlM_cons, Bind.bind, Except.bind] at hf
    cases h1 : f (d, t) x with
    | error _ => rw [h1] at hf; simp at hf
    | ok m => rw [h1] at hf; exact (ih m.1 m.2 hf).trans (hStep (d, t) x m h1)

theorem guard_jobs (p : Params) (st : State) (d : QueueData) (c : Option Nat) (k : String) (b : Bool) :
    (guard p st d c k b).jobs = d.jobs := by
  unfold guard
  cases c with
  | none => rfl
  | some id =>
    dsimp only
    split
    · split <;> rfl
    · rfl

theorem print_jobs (st : State) (d : QueueData) (c : Option Nat) (line : Bytes) :
    (print st d c line).jobs = d.jobs := by
  have hR : (reply d c (.ok line)).jobs = d.jobs := by
    unfold reply
    split
    · rfl
    · cases c with
      | none => rfl
      | some id => dsimp only; split <;> rfl
  unfold print
  cases (clientAt st c).bind (printStream st) <;> exact hR

theorem insertAfter_jobs (q : QueueData) (anchor : Nat) (client : Option Nat) (ctx : Nat) (bodies : List Body) :
    (insertAfter q anchor client ctx bodies).1.jobs = q.jobs := by
  unfold insertAfter
  split <;> rfl

theorem insertHook_jobs {p : Params} {st : State} {q out : QueueData} {prep : Prepared}
    {name : Bytes} {target : Option Find.FindState} {client : Option Nat}
    (h : insertHook p st q prep name target client = .ok out) : out.jobs = q.jobs := by
  unfold insertHook at h
  dsimp only at h
  split at h
  · simp only [Pure.pure, Except.pure, Except.ok.injEq] at h; rw [← h]
  · cases hOpt : hookOption st ((target.orElse (fun _ => Find.Resolution.fromNothing (toFind p.given st) {})).getD {}) name with
    | none => rw [hOpt] at h; simp only [Pure.pure, Except.pure, Except.ok.injEq] at h; rw [← h]
    | some loc =>
      rw [hOpt] at h
      obtain ⟨owner, entry⟩ := loc
      dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at h
      split at h
      · cases h
      · rename_i res hF
        cases Option.some.inj (congrArg Except.toOption h)
        have hP := foldlM_fst_jobs _ _ _ res _ (fun a b c hB => by
          rcases b with ⟨k, v⟩
          cases k <;> cases v <;> dsimp only at hB
          all_goals try cases hB
          split at hB
          · cases Option.some.inj (congrArg Except.toOption hB); exact insertAfter_jobs ..
          · split at hB
            · cases hB
            · cases Option.some.inj (congrArg Except.toOption hB); exact insertAfter_jobs ..) hF
        exact hP.trans (by unfold freshContext trackHook countHook; split <;> rfl)

theorem enqueueHook_jobs {p : Params} {st : State} {q out : QueueData}
    {name : Bytes} {target : Find.FindState} {formats : Hooks.Fields} {anchor : Option Item}
    (h : enqueueHook p st q name target formats anchor none false = .ok out) :
    out.jobs = q.jobs := by
  unfold enqueueHook at h
  dsimp only at h
  cases hOpt : hookOption st (validCurrent (toFind p.given st) (Hooks.recover p.given st target)) name with
  | none => rw [hOpt] at h; simp only [Pure.pure, Except.pure, Except.ok.injEq] at h; rw [← h]
  | some loc =>
    rw [hOpt] at h
    obtain ⟨owner, entry⟩ := loc
    dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at h
    split at h
    · cases h
    · rename_i res hF
      cases Option.some.inj (congrArg Except.toOption h)
      have hP := foldlM_fst_jobs _ _ _ res _ (fun a b c hB => by
        rcases a with ⟨aq, atail⟩
        simp only [Bool.false_eq_true, ↓reduceIte] at hB
        cases hHC : p.hookCommands st owner name b.1 b.2 with
        | some cmds =>
          simp only [hHC] at hB
          cases atail with
          | none => simp only [Except.ok.injEq] at hB; rw [← hB]; rfl
          | some _ => simp only [Except.ok.injEq] at hB; rw [← hB]; exact insertAfter_jobs ..
        | none =>
          simp only [hHC] at hB
          split at hB
          · split at hB
            · simp only [Except.ok.injEq] at hB; rw [← hB]; rfl
            · cases hB
          · cases atail with
            | none => simp only [Except.ok.injEq] at hB; rw [← hB]; rfl
            | some _ => simp only [Except.ok.injEq] at hB; rw [← hB]; exact insertAfter_jobs ..) hF
      exact hP

theorem notifyEventWaiters_jobs {p : Params} {st : State} {q out : QueueData}
    {payload : Hooks.Payload}
    (h : notifyEventWaiters p st q payload = .ok out) : out.jobs = q.jobs := by
  unfold notifyEventWaiters at h
  dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at h
  split at h
  · cases h
  · rename_i res hF
    cases Option.some.inj (congrArg Except.toOption h)
    have hPrintFold : ∀ (fs : List (Bytes × Bytes)) (c : Option Nat) (x : QueueData),
        (fs.foldl (fun q (kv : Bytes × Bytes) => print st q c (kv.1 ++ [61] ++ kv.2)) x).jobs = x.jobs := by
      intro fs c
      induction fs with
      | nil => intro x; rfl
      | cons _ tl ih => intro x; simp only [List.foldl_cons, ih, print_jobs]
    exact foldlM_fst_jobs _ _ _ res _ (fun a w c hB => by
      split at hB
      · cases Option.some.inj (congrArg Except.toOption hB); rfl
      · have hQP : (if w.verbose = true then (eventPrintFields payload).foldl (fun q kv => print st q ((itemAt a.1 w.item).bind Item.client) (kv.1 ++ [61] ++ kv.2)) a.1 else a.1).jobs = a.1.jobs := by
          split
          · exact hPrintFold _ _ a.1
          · rfl
        split at hB
        · cases Option.some.inj (congrArg Except.toOption hB); exact hQP
        · split at hB
          · cases hB
          · split at hB <;> (cases Option.some.inj (congrArg Except.toOption hB); exact hQP)) hF

theorem enqueueEvent_jobs {p : Params} {st : State} {q out : QueueData}
    {payload : Hooks.Payload} {doHooks : Bool}
    (h : enqueueEvent p st q payload doHooks = .ok out) : out.jobs = q.jobs := by
  unfold enqueueEvent at h
  dsimp only at h
  split at h
  · cases hE : enqueueHook p (payload.snapshot.getD st) q payload.name payload.target (Hooks.formats payload) with
    | error _ => simp [hE, Bind.bind, Except.bind] at h
    | ok mid =>
      simp only [hE, Bind.bind, Except.bind] at h
      exact (notifyEventWaiters_jobs h).trans (enqueueHook_jobs hE)
  · simp only [Bind.bind, Except.bind] at h
    exact notifyEventWaiters_jobs h

theorem fireCommandHook_jobs {p : Params} {st : State} {q out : QueueData}
    {prep : Prepared} {name : Bytes} {target : Option Find.FindState} {client : Option Nat}
    (h : fireCommandHook p st q prep name target client = .ok out) : out.jobs = q.jobs := by
  unfold fireCommandHook at h
  cases hI : insertHook p st q prep name target client with
  | error _ => simp [hI, Bind.bind, Except.bind] at h
  | ok mid =>
    simp only [hI, Bind.bind, Except.bind] at h
    split at h
    · simp only [Pure.pure, Except.pure, Except.ok.injEq] at h; rw [← h]; exact insertHook_jobs hI
    · exact (notifyEventWaiters_jobs h).trans (insertHook_jobs hI)

theorem applyHooks_jobs {p : Params} {st : State} {q out : QueueData}
    {prep : Prepared} {md : Metadata} {disp : Disposition}
    (h : applyHooks p st q prep md disp = .ok out) : out.jobs = q.jobs := by
  unfold applyHooks at h; dsimp only at h
  split at h
  · exact fireCommandHook_jobs h
  · split at h
    · exact fireCommandHook_jobs h
    · simp only [Except.ok.injEq] at h; rw [← h]

theorem finish_jobs {p : Params} {st : State} {q out : QueueData}
    {key : Option Nat} {prep : Prepared} {md : Metadata} {disp : Disposition}
    (h : finish p st q key prep md disp = .ok out) : out.jobs = q.jobs := by
  unfold finish at h
  cases hA : applyHooks p st q prep md disp with
  | error _ => simp [hA, Bind.bind, Except.bind] at h
  | ok mid =>
    simp only [hA, Bind.bind, Except.bind, Pure.pure, Except.pure, Except.ok.injEq] at h
    rw [← h]
    cases disp <;> exact (guard_jobs p st mid _ _ _).trans (applyHooks_jobs hA)

theorem delegatedEvents_pendingHooks {p : Params} {st : State} {q out : QueueData}
    {prep : Prepared} {step : Step}
    (h : delegatedEvents p st q prep step = .ok out) :
    out.pendingHooks = q.pendingHooks ∨ out.pendingHooks = none := by
  unfold delegatedEvents at h; dsimp only at h
  split at h
  · simp only [Pure.pure, Except.pure, Except.ok.injEq] at h; rw [← h]; exact Or.inl rfl
  · right
    have hFold : ∀ (evs : List Hooks.Payload) (d res : QueueData) (hk : Bool),
        evs.foldlM (fun data event => enqueueEvent p step.state data event hk) d = .ok res →
        res.pendingHooks = d.pendingHooks := by
      intro evs
      induction evs with
      | nil => intro d res _ hf; simp only [List.foldlM_nil, Pure.pure, Except.pure, Except.ok.injEq] at hf; rw [← hf]
      | cons ev tl ih =>
        intro d res hk hf
        simp only [List.foldlM_cons, Bind.bind, Except.bind] at hf
        cases h1 : enqueueEvent p step.state d ev hk with
        | error _ => rw [h1] at hf; simp at hf
        | ok mid => rw [h1] at hf; exact (ih mid res hk hf).trans (enqueueEvent_pendingHooks h1)
    exact hFold _ _ out _ h

end Tmuxspec.Server.Queue
