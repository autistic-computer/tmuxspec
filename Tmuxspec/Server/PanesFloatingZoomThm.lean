import Tmuxspec.Server.PanesFloatingNewThm

namespace Tmuxspec.Server.Panes

open Tmuxspec.LayoutIds

theorem findWindow_of_mem {ws : List Window} {w : Window}
    (nd : (ws.map Window.id).Nodup) (mem : w ∈ ws) :
    ws.find? (·.id == w.id) = some w := by
  induction ws with
  | nil => cases mem
  | cons x xs ih =>
    simp only [List.map_cons, List.nodup_cons] at nd
    simp only [List.find?_cons]
    rcases List.mem_cons.mp mem with rfl | hrest
    · simp
    · have hne : x.id ≠ w.id := fun heq => nd.1 (heq ▸ List.mem_map.mpr ⟨w, hrest, rfl⟩)
      have hb : (x.id == w.id) = false := beq_eq_false_iff_ne.mpr hne
      simp [hb, ih nd.2 hrest]

theorem windowById_of_mem {st : State} {w : Window}
    (wf : WellFormed st) (mem : w ∈ st.windows) : windowById st w.id = some w :=
  findWindow_of_mem wf.windowIds mem

theorem killMixedStart_lookup (g : Given) {st : State} {w : Window} {l : Floating.Layout}
    (wf : WellFormed st) (live : w ∈ st.windows) (data : w.floating = some l) (cmd : Command) :
    ∃ plain layout, windowById (killMixedStart g st cmd w.id) w.id = some plain ∧
      plain.floating = some layout ∧ plain.panes = w.panes := by
  have found := windowById_of_mem wf live
  unfold killMixedStart
  split
  · simp only [unzoomMixedAt, found, data, Option.elim]
    split
    · next zoomed =>
      let fitted := fixWindowStatus g st (mixedUnzoom w l)
      have key : fitted.id = w.id := (fixWindowStatus_id ..).trans (mixedUnzoom_id w l)
      have valid : WellFormed (replaceWindow st fitted) := by
        have base := (unzoomMixedAt_preserves g wf w.id).wf wf
        simpa only [unzoomMixedAt, found, zoomed, ite_true, data, Option.elim, fitted] using base
      have member : fitted ∈ (replaceWindow st fitted).windows :=
        List.mem_map.mpr ⟨w, live, by simp [key]⟩
      have hit := windowById_of_mem valid member
      rw [key] at hit
      have layout : ∃ stored, fitted.floating = some stored := by
        unfold fitted fixWindowStatus mixedUnzoom
        split
        · simp [data]
        · exact ⟨_, rfl⟩
      obtain ⟨stored, layout⟩ := layout
      exact ⟨fitted, stored, hit, layout, (fixWindowStatus_panes ..).trans (mixedUnzoom_panes w l)⟩
    · exact ⟨w, l, found, data, rfl⟩
  · exact ⟨w, l, found, data, rfl⟩

theorem zoomTarget_mem {g : Given} {st : State} {inv : Invocation} {cmd : Command}
    {key : Char} {kind : Find.FindType} {flags : Find.Flags} {t : Find.FindState} {w : Window}
    (h : zoomTarget g st inv cmd key kind flags = some (t, w)) : w ∈ st.windows := by
  unfold zoomTarget targetWindow at h
  cases hres : resolveTarget g st inv (flag cmd key) kind flags with
  | failed _ _ _ => simp [hres] at h
  | fatal => simp [hres] at h
  | found s =>
    simp only [hres, Bind.bind, Option.bind_eq_some_iff, Pure.pure, Option.some.injEq,
      Prod.mk.injEq] at h
    obtain ⟨w', ⟨wid, _, hfind⟩, _, rfl⟩ := h
    exact List.mem_of_find?_eq_some hfind

theorem List.lookup_append_eq {α β : Type} [BEq α] (xs ys : List (α × β)) (k : α) :
    (xs ++ ys).lookup k = (xs.lookup k).or (ys.lookup k) := by
  induction xs with
  | nil => rfl
  | cons p rest ih =>
    simp only [List.cons_append, List.lookup]
    cases (k == p.1) <;> simp [ih]

theorem List.lookup_none_of_not_mem_fst {α β : Type} [BEq α] [LawfulBEq α]
    {xs : List (α × β)} {k : α} (h : k ∉ xs.map Prod.fst) : xs.lookup k = none := by
  induction xs with
  | nil => rfl
  | cons p rest ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at h
    have hne : (k == p.1) = false := beq_eq_false_iff_ne.mpr h.1
    simp only [List.lookup, hne, ih h.2]

theorem List.lookup_eq_of_mem_nodup {α β : Type} [BEq α] [LawfulBEq α]
    {xs : List (α × β)} {k : α} {v : β} (nd : (xs.map Prod.fst).Nodup) (hmem : (k, v) ∈ xs) :
    xs.lookup k = some v := by
  induction xs with
  | nil => cases hmem
  | cons p rest ih =>
    simp only [List.map_cons, List.nodup_cons] at nd
    simp only [List.mem_cons] at hmem
    rcases hmem with rfl | hrest
    · simp [List.lookup]
    · have hne : k ≠ p.1 := by
        intro heq
        apply nd.1
        rw [← heq]
        exact List.mem_map.mpr ⟨(k, v), hrest, rfl⟩
      have hbf : (k == p.1) = false := beq_eq_false_iff_ne.mpr hne
      simp only [List.lookup, hbf, ih nd.2 hrest]

theorem List.mem_of_lookup_eq_some {α β : Type} [BEq α] [LawfulBEq α]
    {xs : List (α × β)} {k : α} {v : β} (h : xs.lookup k = some v) :
    (k, v) ∈ xs := by
  induction xs with
  | nil => simp [List.lookup] at h
  | cons p rest ih =>
    simp only [List.lookup] at h
    cases hb : (k == p.1) with
    | true =>
      rw [hb] at h
      simp only [Option.some.injEq] at h
      have heq := beq_iff_eq.mp hb
      subst heq; subst h
      exact List.mem_cons_self
    | false =>
      rw [hb] at h
      exact List.mem_cons_of_mem p (ih h)

theorem List.lookup_eq_of_perm_nodup {α β : Type} [BEq α] [LawfulBEq α]
    {xs ys : List (α × β)} (hp : xs.Perm ys) (nd : (xs.map Prod.fst).Nodup) (k : α) :
    xs.lookup k = ys.lookup k := by
  have ndY : (ys.map Prod.fst).Nodup := (hp.map Prod.fst).nodup_iff.mp nd
  cases hx : xs.lookup k with
  | some v =>
    have hm := List.mem_of_lookup_eq_some hx
    exact (List.lookup_eq_of_mem_nodup ndY (hp.mem_iff.mp hm)).symm
  | none =>
    cases hy : ys.lookup k with
    | none => rfl
    | some v =>
      have hm := List.mem_of_lookup_eq_some hy
      have hx' := List.lookup_eq_of_mem_nodup nd (hp.mem_iff.mpr hm)
      rw [hx] at hx'
      cases hx'

mutual
theorem editFloat_not_mem (t : Floating.Tree) (id : Nat) (f : Rect → Rect)
    (hmiss : id ∉ t.owned) : t.editFloat id f = t := by
  cases t with
  | pane key r fl =>
    simp only [Floating.Tree.owned, Floating.Tree.leaves, List.map_cons, List.map_nil,
      List.mem_singleton] at hmiss
    have hne : (key == id) = false := beq_eq_false_iff_ne.mpr (Ne.symm hmiss)
    simp [Floating.Tree.editFloat, hne]
  | node d r cs =>
    simp only [Floating.Tree.owned, Floating.Tree.leaves, Floating.Tree.owned_eq_leavesList_fst] at hmiss
    simp only [Floating.Tree.editFloat, editFloats_not_mem cs id f hmiss]
theorem editFloats_not_mem (cs : List Floating.Tree) (id : Nat) (f : Rect → Rect)
    (hmiss : id ∉ (cs.map Floating.Tree.owned).flatten) :
    Floating.Tree.editFloats cs id f = cs := by
  cases cs with
  | nil => rfl
  | cons c rest =>
    simp only [List.map_cons, List.flatten_cons, List.mem_append, not_or] at hmiss
    simp only [Floating.Tree.editFloats, editFloat_not_mem c id f hmiss.1,
      editFloats_not_mem rest id f hmiss.2]
end

mutual
theorem editFloat_same (t : Floating.Tree) (id : Nat) (r : Rect)
    (nd : t.owned.Nodup) (hlook : t.lookup id = some (r, true)) :
    t.editFloat id (fun _ => r) = t := by
  cases t with
  | pane key geom fl =>
    simp only [Floating.Tree.lookup, Floating.Tree.leaves, List.lookup] at hlook
    cases hb : (id == key) with
    | false => simp [hb] at hlook
    | true =>
      rw [hb] at hlook
      simp only [Option.some.injEq, Prod.mk.injEq] at hlook
      obtain ⟨rfl, rfl⟩ := hlook
      have hk := beq_iff_eq.mp hb
      subst hk
      simp [Floating.Tree.editFloat]
  | node d geom cs =>
    simp only [Floating.Tree.owned, Floating.Tree.leaves, Floating.Tree.owned_eq_leavesList_fst] at nd
    simp only [Floating.Tree.lookup, Floating.Tree.leaves] at hlook
    simp only [Floating.Tree.editFloat, editFloats_same cs id r nd hlook]
theorem editFloats_same (cs : List Floating.Tree) (id : Nat) (r : Rect)
    (nd : (cs.map Floating.Tree.owned).flatten.Nodup)
    (hlook : (Floating.Tree.leavesList cs).lookup id = some (r, true)) :
    Floating.Tree.editFloats cs id (fun _ => r) = cs := by
  cases cs with
  | nil => simp [Floating.Tree.leavesList, List.lookup] at hlook
  | cons c rest =>
    simp only [List.map_cons, List.flatten_cons] at nd
    have ⟨hnd1, hnd2, hdisj⟩ := List.nodup_append.mp nd
    simp only [Floating.Tree.leavesList, List.lookup_append_eq] at hlook
    cases hc : c.leaves.lookup id with
    | some p =>
      rw [hc] at hlook
      simp only [Option.some_or, Option.some.injEq] at hlook
      subst p
      have hinC : id ∈ c.owned := (Floating.Tree.mem_owned_iff_lookup_isSome c id).mpr (by simp [Floating.Tree.lookup, hc])
      have hmissR : id ∉ (rest.map Floating.Tree.owned).flatten := fun h => hdisj id hinC id h rfl
      simp only [Floating.Tree.editFloats, editFloat_same c id r hnd1 hc,
        editFloats_not_mem rest id _ hmissR]
    | none =>
      rw [hc, Option.none_or] at hlook
      have hmissC : id ∉ c.owned := by
        intro hinC
        have := (Floating.Tree.mem_owned_iff_lookup_isSome c id).mp hinC
        simp [Floating.Tree.lookup, hc] at this
      simp only [Floating.Tree.editFloats, editFloat_not_mem c id _ hmissC,
        editFloats_same rest id r hnd2 hlook]
end

mutual
theorem leaves_editFloat (t : Floating.Tree) (id : Nat) (f : Rect → Rect) :
    (t.editFloat id f).leaves =
      t.leaves.map (fun (k, r, fl) => if k == id && fl then (k, f r, true) else (k, r, fl)) := by
  cases t with
  | pane key r fl =>
    simp only [Floating.Tree.editFloat, Floating.Tree.leaves, List.map_cons, List.map_nil]
    cases (key == id) <;> cases fl <;> rfl
  | node d r cs =>
    simp only [Floating.Tree.editFloat, Floating.Tree.leaves, leavesList_editFloats cs id f]
theorem leavesList_editFloats (cs : List Floating.Tree) (id : Nat) (f : Rect → Rect) :
    Floating.Tree.leavesList (Floating.Tree.editFloats cs id f) =
      (Floating.Tree.leavesList cs).map (fun (k, r, fl) => if k == id && fl then (k, f r, true) else (k, r, fl)) := by
  cases cs with
  | nil => rfl
  | cons c rest =>
    simp only [Floating.Tree.editFloats, Floating.Tree.leavesList, List.map_append,
      leaves_editFloat c id f, leavesList_editFloats rest id f]
end

theorem lookup_editFloat (t : Floating.Tree) (id : Nat) (f : Rect → Rect) (k : Nat) :
    (t.editFloat id f).lookup k =
      (t.lookup k).map (fun (r, fl) => if k == id && fl then (f r, true) else (r, fl)) := by
  unfold Floating.Tree.lookup
  rw [leaves_editFloat]
  induction t.leaves with
  | nil => rfl
  | cons entry rest ih =>
    rcases entry with ⟨a, r, fl⟩
    simp only [List.map_cons]
    by_cases h1 : a = id ∧ fl = true
    · obtain ⟨rfl, rfl⟩ := h1
      simp only [beq_self_eq_true, Bool.and_self, ite_true, List.lookup]
      by_cases h2 : k = a
      · subst h2; simp
      · have hb : (k == a) = false := beq_eq_false_iff_ne.mpr h2
        simp only [hb] at ih ⊢
        exact ih
    · have hc : (a == id && fl) = false := by
        cases hEq : (a == id) <;> cases fl <;> simp_all
      simp only [hc, Bool.false_eq_true, ite_false, List.lookup]
      by_cases h2 : k = a
      · subst h2
        simp only [beq_self_eq_true, Option.map_some, Option.some.injEq]
        simp [hc]
      · have hb : (k == a) = false := beq_eq_false_iff_ne.mpr h2
        simp only [hb] at ih ⊢
        exact ih

theorem lookup_editFloat_other (t : Floating.Tree) {id k : Nat} (f : Rect → Rect) (hne : k ≠ id) :
    (t.editFloat id f).lookup k = t.lookup k := by
  rw [lookup_editFloat]
  have hb : (k == id) = false := beq_eq_false_iff_ne.mpr hne
  cases t.lookup k with
  | none => rfl
  | some p => simp [hb]

theorem lookup_editFloat_tiled (t : Floating.Tree) (id k : Nat) (f : Rect → Rect)
    (htiled : t.isFloat k = false) :
    (t.editFloat id f).lookup k = t.lookup k := by
  rw [lookup_editFloat]
  cases hl : t.lookup k with
  | none => rfl
  | some p =>
    cases p with
    | mk r fl =>
      cases fl with
      | false => simp
      | true => simp [Floating.Tree.isFloat, hl] at htiled

theorem lookup_editFloat_same (t : Floating.Tree) {id : Nat} {r : Rect} (f : Rect → Rect)
    (hl : t.lookup id = some (r, true)) :
    (t.editFloat id f).lookup id = some (f r, true) := by
  rw [lookup_editFloat, hl]
  simp

mutual
theorem insertAfter_isSome_of_mem (t : Floating.Tree) {id : Nat} (extra : Floating.Tree)
    (hmem : id ∈ t.owned) : (t.insertAfter id extra).isSome = true := by
  cases t with
  | pane key r fl =>
    simp only [Floating.Tree.owned, Floating.Tree.leaves, List.map_cons, List.map_nil,
      List.mem_singleton] at hmem
    subst hmem
    simp [Floating.Tree.insertAfter]
  | node d r cs =>
    simp only [Floating.Tree.owned, Floating.Tree.leaves, Floating.Tree.owned_eq_leavesList_fst] at hmem
    have hch := insertAfterChild_isSome_of_mem cs extra hmem
    obtain ⟨cs', hcs'⟩ := Option.isSome_iff_exists.mp hch
    simp [Floating.Tree.insertAfter, hcs']
theorem insertAfterChild_isSome_of_mem (cs : List Floating.Tree) {id : Nat} (extra : Floating.Tree)
    (hmem : id ∈ (cs.map Floating.Tree.owned).flatten) :
    (Floating.Tree.insertAfterChild cs id extra).isSome = true := by
  cases cs with
  | nil => simp at hmem
  | cons c rest =>
    simp only [List.map_cons, List.flatten_cons, List.mem_append] at hmem
    cases c with
    | pane key r fl =>
      simp only [Floating.Tree.insertAfterChild]
      by_cases hk : key = id
      · subst hk; simp
      · have hb : (key == id) = false := beq_eq_false_iff_ne.mpr hk
        simp only [hb, Bool.false_eq_true, ite_false]
        rcases hmem with hc | hrest
        · simp [Floating.Tree.owned, Floating.Tree.leaves] at hc
          exact absurd hc.symm hk
        · obtain ⟨cs', hcs'⟩ := Option.isSome_iff_exists.mp (insertAfterChild_isSome_of_mem rest extra hrest)
          simp [hcs']
    | node d r kids =>
      simp only [Floating.Tree.insertAfterChild, Floating.Tree.insertAfter]
      cases hbr : Floating.Tree.insertAfterChild kids id extra with
      | some kids' => simp
      | none =>
        rcases hmem with hc | hrest
        · simp only [Floating.Tree.owned, Floating.Tree.leaves, Floating.Tree.owned_eq_leavesList_fst] at hc
          have hsome := insertAfterChild_isSome_of_mem kids extra hc
          rw [hbr] at hsome; cases hsome
        · obtain ⟨cs', hcs'⟩ := Option.isSome_iff_exists.mp (insertAfterChild_isSome_of_mem rest extra hrest)
          simp [hcs']
end

theorem insertAfter_lookup_spec {t out : Floating.Tree} {id new : Nat} {r : Rect}
    (hins : t.insertAfter id (.pane new r true) = some out)
    (nd : t.owned.Nodup) (hfresh : new ∉ t.owned) :
    out.owned.Nodup ∧
      out.owned.Perm (new :: t.owned) ∧
      out.lookup new = some (r, true) ∧
      (∀ k, k ≠ new → out.lookup k = t.lookup k) := by
  have hleavesPerm : out.leaves.Perm ((new, r, true) :: t.leaves) := by
    have h1 := Floating.Tree.insertAfter_leaves hins
    exact h1.trans (List.perm_append_singleton (new, r, true) t.leaves)
  have hownPerm : out.owned.Perm (new :: t.owned) := by
    simpa [Floating.Tree.owned] using hleavesPerm.map Prod.fst
  have hownNd : out.owned.Nodup :=
    hownPerm.nodup_iff.mpr (List.nodup_cons.mpr ⟨hfresh, nd⟩)
  have hlookEq : ∀ k, out.lookup k = ((new, r, true) :: t.leaves).lookup k := by
    intro k
    exact List.lookup_eq_of_perm_nodup hleavesPerm hownNd k
  refine ⟨hownNd, hownPerm, ?_, ?_⟩
  · rw [hlookEq new]
    simp [List.lookup]
  · intro k hne
    rw [hlookEq k]
    have hb : (k == new) = false := beq_eq_false_iff_ne.mpr hne
    simp [List.lookup, hb, Floating.Tree.lookup]

theorem mixedZoom_overlays_spec (l : Floating.Layout) (id : Nat)
    (overlays : List Nat) (acc : Floating.Tree)
    (accNd : acc.owned.Nodup) (accHasId : id ∈ acc.owned)
    (ovNd : overlays.Nodup) (disj : ∀ p ∈ overlays, p ∉ acc.owned) :
    let live := overlays.foldl (fun tree p =>
      match l.root.lookup p with
      | some (r, true) => (tree.insertAfter id (.pane p r true)).getD tree
      | _ => tree) acc
    live.owned.Nodup ∧
      id ∈ live.owned ∧
      (∀ k, k ∉ overlays → live.lookup k = acc.lookup k) ∧
      (∀ p r, p ∈ overlays → l.root.lookup p = some (r, true) → live.lookup p = some (r, true)) ∧
      (∀ p, p ∈ overlays → l.root.isFloat p = false → live.lookup p = none) := by
  induction overlays generalizing acc with
  | nil =>
    exact ⟨accNd, accHasId, fun _ _ => rfl, (fun _ _ hp => by cases hp), (fun _ hp => by cases hp)⟩
  | cons p rest ih =>
    simp only [List.nodup_cons] at ovNd
    have hpNotAcc : p ∉ acc.owned := disj p (by simp)
    have hrestNotAcc : ∀ q ∈ rest, q ∉ acc.owned := fun q hq => disj q (List.mem_cons_of_mem _ hq)
    simp only [List.foldl_cons]
    cases hlp : l.root.lookup p with
    | none =>
      have ⟨h1, h2, h3, h4, h5⟩ := ih acc accNd accHasId ovNd.2 hrestNotAcc
      refine ⟨h1, h2, ?_, ?_, ?_⟩
      · intro k hk
        exact h3 k (fun h => hk (List.mem_cons_of_mem _ h))
      · intro q r hq hqL
        rcases List.mem_cons.mp hq with rfl | hq'
        · rw [hlp] at hqL; cases hqL
        · exact h4 q r hq' hqL
      · intro q hq hqF
        rcases List.mem_cons.mp hq with rfl | hq'
        · rw [h3 q ovNd.1]
          exact List.lookup_none_of_not_mem_fst hpNotAcc
        · exact h5 q hq' hqF
    | some pair =>
      obtain ⟨r, fl⟩ := pair
      cases fl with
      | false =>
        have ⟨h1, h2, h3, h4, h5⟩ := ih acc accNd accHasId ovNd.2 hrestNotAcc
        refine ⟨h1, h2, ?_, ?_, ?_⟩
        · intro k hk
          exact h3 k (fun h => hk (List.mem_cons_of_mem _ h))
        · intro q r' hq hqL
          rcases List.mem_cons.mp hq with rfl | hq'
          · rw [hlp] at hqL; cases hqL
          · exact h4 q r' hq' hqL
        · intro q hq hqF
          rcases List.mem_cons.mp hq with rfl | hq'
          · rw [h3 q ovNd.1]
            exact List.lookup_none_of_not_mem_fst hpNotAcc
          · exact h5 q hq' hqF
      | true =>
        obtain ⟨acc', hins⟩ := Option.isSome_iff_exists.mp (insertAfter_isSome_of_mem acc (.pane p r true) accHasId)
        simp only [hins, Option.getD_some]
        obtain ⟨hnd', hperm', hlookP, hlookOther⟩ := insertAfter_lookup_spec hins accNd hpNotAcc
        have hid' : id ∈ acc'.owned := hperm'.mem_iff.mpr (List.mem_cons_of_mem _ accHasId)
        have hdisj' : ∀ q ∈ rest, q ∉ acc'.owned := by
          intro q hq hmem
          rcases List.mem_cons.mp (hperm'.mem_iff.mp hmem) with rfl | hqAcc
          · exact ovNd.1 hq
          · exact hrestNotAcc q hq hqAcc
        have ⟨h1, h2, h3, h4, h5⟩ := ih acc' hnd' hid' ovNd.2 hdisj'
        refine ⟨h1, h2, ?_, ?_, ?_⟩
        · intro k hk
          simp only [List.mem_cons, not_or] at hk
          exact (h3 k hk.2).trans (hlookOther k hk.1)
        · intro q r' hq hqL
          rcases List.mem_cons.mp hq with rfl | hq'
          · rw [hlp, Option.some.injEq, Prod.mk.injEq] at hqL
            rw [h3 q ovNd.1, hlookP, hqL.1]
          · exact h4 q r' hq' hqL
        · intro q hq hqF
          rcases List.mem_cons.mp hq with rfl | hq'
          · simp [Floating.Tree.isFloat, hlp] at hqF
          · exact h5 q hq' hqF

theorem mixedZoom_overlays_visible (g : Given) (st : State) (w : Window)
    (l : Floating.Layout) (id : Nat) {kept : List (Nat × Rect)}
    (many : 1 < w.panes.length) (nd : (w.panes.map Pane.id).Nodup) :
    let z := mixedZoom g st w l id kept
    ∃ live, z.floating.bind (·.live) = some (id, live) ∧
      live.owned.Nodup ∧
      live.lookup id = some (⟨0, 0, l.width, l.height⟩, false) ∧
      (∀ p r, p ∈ w.panes.map Pane.id → p ≠ id → l.overZoom.contains p = true →
        l.root.lookup p = some (r, true) → live.lookup p = some (r, true)) ∧
      (∀ p r fl, live.lookup p = some (r, fl) →
        (p = id ∧ r = ⟨0, 0, l.width, l.height⟩ ∧ fl = false) ∨
        (fl = true ∧ p ∈ w.panes.map Pane.id ∧ p ≠ id ∧ l.overZoom.contains p = true ∧
          l.root.lookup p = some (r, true))) := by
  let full := Floating.Tree.pane id ⟨0, 0, l.width, l.height⟩ false
  let overlays := (w.panes.map Pane.id).filter (fun p => p != id && l.overZoom.contains p)
  have hovNd : overlays.Nodup := nd.filter _
  have hdisj : ∀ p ∈ overlays, p ∉ full.owned := by
    intro p hp hmem
    have hpf := (List.mem_filter.mp hp).2
    have hne : p ≠ id := by
      have := (Bool.and_eq_true _ _).mp hpf |>.1
      simpa using this
    simp [full, Floating.Tree.owned, Floating.Tree.leaves] at hmem
    exact hne hmem
  have hspec := mixedZoom_overlays_spec l id overlays full
    (by simp [full, Floating.Tree.owned, Floating.Tree.leaves])
    (by simp [full, Floating.Tree.owned, Floating.Tree.leaves])
    hovNd hdisj
  let live := overlays.foldl (fun tree p =>
    match l.root.lookup p with
    | some (r, true) => (tree.insertAfter id (.pane p r true)).getD tree
    | _ => tree) full
  refine ⟨live, by simp only [mixedZoom, Nat.not_le.mpr many, ite_false, Option.bind_some, live, overlays, full]; rfl, hspec.1, ?_, ?_, ?_⟩
  · have hidNot : id ∉ overlays := by
      intro hmem
      have := (Bool.and_eq_true _ _).mp (List.mem_filter.mp hmem).2 |>.1
      simp at this
    exact (hspec.2.2.1 id hidNot).trans (by simp [full, Floating.Tree.lookup, Floating.Tree.leaves])
  · intro p r hp hne hov hl
    have hpOv : p ∈ overlays := List.mem_filter.mpr ⟨hp, by
      simp only [Bool.and_eq_true, bne_iff_ne, hov, and_true]; exact hne⟩
    exact hspec.2.2.2.1 p r hpOv hl
  · intro p r fl hlp
    by_cases hpOv : p ∈ overlays
    · obtain ⟨hpMem, hpCond⟩ := List.mem_filter.mp hpOv
      obtain ⟨hne, hov⟩ := Bool.and_eq_true_iff.mp hpCond
      have hne' : p ≠ id := by simpa using hne
      cases hfl : l.root.isFloat p with
      | false =>
        rw [hspec.2.2.2.2 p hpOv hfl] at hlp
        cases hlp
      | true =>
        obtain ⟨r0, hr0⟩ := Floating.Tree.lookup_eq_some_true_iff.mp hfl
        have hlv := hspec.2.2.2.1 p r0 hpOv hr0
        rw [hlv, Option.some.injEq, Prod.mk.injEq] at hlp
        obtain ⟨rfl, rfl⟩ := hlp
        exact Or.inr ⟨rfl, hpMem, hne', hov, hr0⟩
    · rw [hspec.2.2.1 p hpOv] at hlp
      simp only [full, Floating.Tree.lookup, Floating.Tree.leaves, List.lookup] at hlp
      cases hb : (p == id) with
      | false => simp [hb] at hlp
      | true =>
        rw [hb] at hlp
        simp only [Option.some.injEq, Prod.mk.injEq] at hlp
        exact Or.inl ⟨beq_iff_eq.mp hb, hlp.1.symm, hlp.2.symm⟩

theorem foldl_editFloat_same (entries : List (Nat × Rect × Bool)) (root : Floating.Tree)
    (nd : root.owned.Nodup)
    (hmatch : ∀ p r, (p, r, true) ∈ entries → root.lookup p = some (r, true)) :
    entries.foldl (fun acc (id, rect, floating) =>
      if floating then acc.editFloat id (fun _ => rect) else acc) root = root := by
  induction entries with
  | nil => rfl
  | cons entry rest ih =>
    rcases entry with ⟨p, r, fl⟩
    simp only [List.foldl_cons]
    cases fl with
    | false =>
      exact ih (fun q r' hq => hmatch q r' (List.mem_cons_of_mem _ hq))
    | true =>
      simp only [ite_true]
      rw [editFloat_same root p r nd (hmatch p r (by simp))]
      exact ih (fun q r' hq => hmatch q r' (List.mem_cons_of_mem _ hq))

theorem mixedZoom_unzoom_roundtrip (g : Given) (st : State) (w : Window)
    (l : Floating.Layout) (id : Nat) {kept : List (Nat × Rect)}
    (data : w.floating = some l) (flOK : FloatingOK w)
    (many : 1 < w.panes.length) (nd : (w.panes.map Pane.id).Nodup) :
    let z := mixedZoom g st w l id kept
    let r := mixedUnzoom z (z.floating.getD l)
    r.zoom = none ∧
      r.layout = w.layout ∧
      r.panes = w.panes ∧
      r.focus = w.focus ∧
      r.floating.map (·.root) = some l.root ∧
      r.floating.map (·.live) = some none ∧
      r.floating.map (·.overZoom) = some l.overZoom ∧
      ((l.root.isFloat id = false ∨ (w.focus.active = id ∧ l.zOrder.head? = some id)) →
        r.floating.map (·.zOrder) = some l.zOrder) := by
  obtain ⟨live, hliveEq, hliveNd, _, _, hliveLookup⟩ :=
    mixedZoom_overlays_visible (kept := kept) g st w l id many nd
  have hrootNd : l.root.owned.Nodup := by
    rw [Floating.Tree.owned_eq_classes]
    exact flOK.unique l data
  have hfoldEq : live.leaves.foldl (fun acc (k, rect, floating) =>
      if floating then acc.editFloat k (fun _ => rect) else acc) l.root = l.root := by
    apply foldl_editFloat_same live.leaves l.root hrootNd
    intro p rect hmem
    have hlp : live.lookup p = some (rect, true) :=
      List.lookup_eq_of_mem_nodup hliveNd hmem
    rcases hliveLookup p rect true hlp with ⟨_, _, hfalse⟩ | ⟨_, _, _, _, hr⟩
    · cases hfalse
    · exact hr
  have hzZoom : (mixedZoom g st w l id kept).zoom = some (zoomRects g st w none (zoomBars (zoomContext g) st w) kept) := by
    simp [mixedZoom, Nat.not_le.mpr many]
  have hzFl : (mixedZoom g st w l id kept).floating =
      some { l with
        live := some (id, live), liveApplied := [],
        zOrder := if l.root.isFloat id then l.zOrder.erase id ++ [id] else l.zOrder } := by
    simp only [mixedZoom, Nat.not_le.mpr many, ite_false] at hliveEq ⊢
    simp only [Option.bind_some, Option.some.injEq, Prod.mk.injEq] at hliveEq
    rw [hliveEq.2]
  have htarget : mixedZoomTarget (mixedZoom g st w l id kept) = id := by
    unfold mixedZoomTarget
    rw [hzFl]
    rfl
  dsimp only
  simp only [mixedUnzoom, hzZoom, Option.isSome_some, Bool.not_true, Bool.false_eq_true, ite_false,
    hzFl, Option.getD_some, hfoldEq, htarget, Floating.Layout.fix, Option.map_some]
  refine ⟨trivial, ?_, ?_, ?_, trivial, trivial, trivial, ?_⟩
  · simp [mixedZoom, Nat.not_le.mpr many]
  · simp [mixedZoom, Nat.not_le.mpr many]
  · simp [mixedZoom, Nat.not_le.mpr many]
  · intro hcase
    rcases hcase with hnotFl | ⟨hact, hhead⟩
    · simp [hnotFl]
    · have hactZ : (mixedZoom g st w l id kept).focus.active = id := by
        simpa [mixedZoom, Nat.not_le.mpr many] using hact
      cases hfl : l.root.isFloat id with
      | false => simp
      | true =>
        simp only [ite_true, hactZ, beq_self_eq_true]
        cases hz : l.zOrder with
        | nil => simp [hz] at hhead
        | cons x xs =>
          simp only [hz, List.head?_cons, Option.some.injEq] at hhead
          subst x
          have hndZ : (id :: xs).Nodup := by
            have hperm := flOK.stack l data
            rw [hz] at hperm
            exact hperm.nodup_iff.mpr nd
          have hnotIn : id ∉ xs := (List.nodup_cons.mp hndZ).1
          have heraseApp : (xs ++ [id]).erase id = xs := by
            rw [List.erase_append_right _ hnotIn]
            simp
          simp [List.erase_cons_head, heraseApp]

theorem foldl_editFloat_lookup (entries : List (Nat × Rect × Bool)) (root : Floating.Tree)
    (k : Nat) (hnd : (entries.map Prod.fst).Nodup)
    (hmatch : ∀ p r, (p, r, true) ∈ entries → p ≠ k → root.lookup p = some (r, true))
    (hrootNd : root.owned.Nodup) :
    let out := entries.foldl (fun acc (id, rect, floating) =>
      if floating then acc.editFloat id (fun _ => rect) else acc) root
    (∀ r, (k, r, true) ∈ entries → root.isFloat k = true → out.lookup k = some (r, true)) ∧
      ((∀ r, (k, r, true) ∉ entries) → out.lookup k = root.lookup k) ∧
      (∀ q, q ≠ k → out.lookup q = root.lookup q) := by
  induction entries generalizing root with
  | nil =>
    exact ⟨(fun _ h => by cases h), (fun _ => rfl), (fun _ _ => rfl)⟩
  | cons entry rest ih =>
    rcases entry with ⟨p, r, fl⟩
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [List.foldl_cons]
    cases fl with
    | false =>
      have ⟨h1, h2, h3⟩ := ih root hnd.2
        (fun q r' hq hqne => hmatch q r' (List.mem_cons_of_mem _ hq) hqne) hrootNd
      refine ⟨?_, ?_, h3⟩
      · intro r' hm hfl
        rcases List.mem_cons.mp hm with heq | hrest
        · cases heq
        · exact h1 r' hrest hfl
      · intro hnone
        exact h2 (fun r' h => hnone r' (List.mem_cons_of_mem _ h))
    | true =>
      simp only [ite_true]
      by_cases hpk : p = k
      · subst hpk
        have hnotInRest : ∀ r', (p, r', true) ∉ rest := by
          intro r' hm
          exact hnd.1 (List.mem_map.mpr ⟨(p, r', true), hm, rfl⟩)
        have hroot'Nd : (root.editFloat p (fun _ => r)).owned.Nodup := by
          rw [Floating.Tree.owned_eq_classes, root.classes_editFloat, ← Floating.Tree.owned_eq_classes]
          exact hrootNd
        have hmatch' : ∀ q r', (q, r', true) ∈ rest → q ≠ p →
            (root.editFloat p (fun _ => r)).lookup q = some (r', true) := by
          intro q r' hq hqne
          rw [lookup_editFloat_other root _ hqne]
          exact hmatch q r' (List.mem_cons_of_mem _ hq) hqne
        have ⟨_, h2, h3⟩ := ih (root.editFloat p (fun _ => r)) hnd.2 hmatch' hroot'Nd
        refine ⟨?_, ?_, ?_⟩
        · intro r' hm hfl
          rcases List.mem_cons.mp hm with heq | hrest
          · cases heq
            rw [h2 hnotInRest]
            obtain ⟨r0, hr0⟩ := Floating.Tree.lookup_eq_some_true_iff.mp hfl
            exact lookup_editFloat_same root _ hr0
          · exact absurd hrest (hnotInRest r')
        · intro hnone
          exact absurd (List.mem_cons_self) (hnone r)
        · intro q hqne
          exact (h3 q hqne).trans (lookup_editFloat_other root _ hqne)
      · rw [editFloat_same root p r hrootNd (hmatch p r (by simp) hpk)]
        have ⟨h1, h2, h3⟩ := ih root hnd.2
          (fun q r' hq hqne => hmatch q r' (List.mem_cons_of_mem _ hq) hqne) hrootNd
        refine ⟨?_, ?_, h3⟩
        · intro r' hm hfl
          rcases List.mem_cons.mp hm with heq | hrest
          · cases heq; exact absurd rfl hpk
          · exact h1 r' hrest hfl
        · intro hnone
          exact h2 (fun r' h => hnone r' (List.mem_cons_of_mem _ h))

theorem mixedZoom_edit_unzoom_overlays (g : Given) (st : State) (w : Window)
    (l : Floating.Layout) (id p : Nat) (r0 r' : Rect)
    (data : w.floating = some l) (flOK : FloatingOK w)
    (many : 1 < w.panes.length) (nd : (w.panes.map Pane.id).Nodup)
    (hpMem : p ∈ w.panes.map Pane.id) (hne : p ≠ id)
    (hov : l.overZoom.contains p = true) (hlook : l.root.lookup p = some (r0, true)) :
    let z := mixedZoom g st w l id
    let lz := z.floating.getD l
    let edited := { lz with live := lz.live.map (fun (k, tree) => (k, tree.editFloat p (fun _ => r'))) }
    let restored := mixedUnzoom { z with floating := some edited } edited
    ∃ l', restored.floating = some l' ∧
      l'.root.lookup p = some (r', true) ∧
      ∀ q, q ≠ p → l'.root.lookup q = l.root.lookup q := by
  obtain ⟨live, hliveEq, hliveNd, _, hliveOv, hliveLookup⟩ :=
    mixedZoom_overlays_visible (kept := []) g st w l id many nd
  have hrootNd : l.root.owned.Nodup := by
    rw [Floating.Tree.owned_eq_classes]
    exact flOK.unique l data
  have hzZoom : (mixedZoom g st w l id).zoom = some (zoomRects g st w none (zoomBars (zoomContext g) st w)) := by
    simp [mixedZoom, Nat.not_le.mpr many]
  have hzFl : (mixedZoom g st w l id).floating =
      some { l with
        live := some (id, live), liveApplied := [],
        zOrder := if l.root.isFloat id then l.zOrder.erase id ++ [id] else l.zOrder } := by
    simp only [mixedZoom, Nat.not_le.mpr many, ite_false] at hliveEq ⊢
    simp only [Option.bind_some, Option.some.injEq, Prod.mk.injEq] at hliveEq
    rw [hliveEq.2]
  have hedNd : (live.editFloat p (fun _ => r')).owned.Nodup := by
    rw [Floating.Tree.owned_eq_classes, live.classes_editFloat, ← Floating.Tree.owned_eq_classes]
    exact hliveNd
  have hedMatch : ∀ q r'', (q, r'', true) ∈ (live.editFloat p (fun _ => r')).leaves →
      q ≠ p → l.root.lookup q = some (r'', true) := by
    intro q r'' hm hqne
    have hlq : (live.editFloat p (fun _ => r')).lookup q = some (r'', true) :=
      List.lookup_eq_of_mem_nodup hedNd hm
    rw [lookup_editFloat_other live _ hqne] at hlq
    rcases hliveLookup q r'' true hlq with ⟨_, _, hf⟩ | ⟨_, _, _, _, hr⟩
    · cases hf
    · exact hr
  have hpLive : live.lookup p = some (r0, true) := hliveOv p r0 hpMem hne hov hlook
  have hpInEd : (p, r', true) ∈ (live.editFloat p (fun _ => r')).leaves :=
    List.mem_of_lookup_eq_some (lookup_editFloat_same live _ hpLive)
  have hfold := foldl_editFloat_lookup (live.editFloat p (fun _ => r')).leaves l.root p
    hedNd hedMatch hrootNd
  dsimp only
  simp only [mixedUnzoom, hzZoom, Option.isSome_some, Bool.not_true, Bool.false_eq_true, ite_false,
    hzFl, Option.getD_some, Option.map_some, Floating.Layout.fix]
  refine ⟨_, rfl, ?_, ?_⟩
  · exact hfold.1 r' hpInEd (Floating.Tree.lookup_eq_some_true_iff.mpr ⟨r0, hlook⟩)
  · exact hfold.2.2

theorem selectId_invariants {g : Given} {st : State} {t : Find.FindState} {w : Window}
    {id : Nat} {hook : Bool}
    (wf : WellFormed st) (live : w ∈ st.windows) (member : id ∈ w.panes.map Pane.id)
    (unzoomed : w.zoom = none)
    (beforeFl : FloatingOKState st) (beforeZoom : ZoomOKState g st) (beforeTiled : AllTiled st) :
    Preserves st (selectId st t w id hook).state ∧
      FloatingOKState (selectId st t w id hook).state ∧
      ZoomOKState g (selectId st t w id hook).state ∧
      AllTiled (selectId st t w id hook).state := by
  have hpres := selectId_preserves (t := t) (hook := hook) (clearZoom := false) wf live member
  refine ⟨hpres, ?_, ?_, hpres.geometry.allTiled beforeTiled⟩
  · by_cases hsame : id = w.focus.active
    · simpa [selectId, hsame, success] using beforeFl
    · have hbf : (id == w.focus.active) = false := beq_eq_false_iff_ne.mpr hsame
      intro out mem
      simp only [selectId, hbf, Bool.false_eq_true, ite_false, activate, success, replaceWindow,
        freshActivePoint] at mem
      obtain ⟨old, oldMem, eq⟩ := List.mem_map.mp mem
      split at eq
      · subst out
        exact (beforeFl w live).sameData (modifyPane_ids w id _ (fun _ => rfl)) rfl
      · subst out
        exact beforeFl old oldMem
  · by_cases hsame : id = w.focus.active
    · simpa [selectId, hsame, success] using beforeZoom
    · have hbf : (id == w.focus.active) = false := beq_eq_false_iff_ne.mpr hsame
      intro out mem
      have hopts : (selectId st t w id hook).state.options = st.options := selectId_options
      simp only [selectId, hbf, Bool.false_eq_true, ite_false, activate, success, replaceWindow,
        freshActivePoint] at mem
      obtain ⟨old, oldMem, eq⟩ := List.mem_map.mp mem
      split at eq
      · subst out
        intro cache hit
        simp [modifyPane, unzoomed] at hit
      · subst out
        exact zoomOK_options_frame rfl hopts.symm (beforeZoom old oldMem)

theorem runFloating_zoomToggle_invariants {g : Given} {st : State} {inv : Invocation}
    {cmd : Command} {t : Find.FindState} {w : Window} {l : Floating.Layout} {step : Step}
    (name : textOf (entryName cmd) = "resize-pane")
    (noT : has cmd 'T' = false) (noM : has cmd 'M' = false) (flagZ : has cmd 'Z' = true)
    (target : zoomTarget (floatingTargetGiven g st cmd) st inv cmd 't' .pane = some (t, w))
    (data : w.floating = some l) (live : w ∈ st.windows)
    (inWindow : ∀ p, t.pane = some p → p ∈ w.panes.map Pane.id)
    (wf : WellFormed st) (beforeFl : FloatingOKState st) (beforeZoom : ZoomOKState g st)
    (beforeTiled : AllTiled st)
    (ran : runFloatingUnchecked g st inv cmd = some step) :
    WellFormed step.state ∧ FloatingOKState step.state ∧
      ZoomOKState g step.state ∧ AllTiled step.state := by
  let P : State → Prop := fun s => WellFormed s ∧ FloatingOKState s ∧ ZoomOKState g s ∧ AllTiled s
  let given := floatingTargetGiven g st cmd
  let id := t.pane.getD w.focus.active
  have hidMem : id ∈ w.panes.map Pane.id := by
    cases hp : t.pane with
    | none => simpa [id, hp] using (wf.windowsValid w live).activePane
    | some p => simpa [id, hp] using inWindow p hp
  unfold runFloatingUnchecked at ran
  let action : Step :=
    if w.zoom.isSome then
      let changed := fixWindowStatus given st (mixedUnzoom w l)
      { success (replaceWindow st changed) with
        events := viewportEvents given st w changed ++ [Parse.bytes "after-resize-pane"] }
    else if w.panes.length ≤ 1 then success st ["after-resize-pane"]
    else
      let keepFocus := l.modal.any (· != id) ||
        (l.overZoom.contains w.focus.active && l.root.isFloat w.focus.active)
      let selected := if keepFocus then success st else selectId st t w id false
      let next := (windowById selected.state w.id).getD w
      let changed := mixedZoom given selected.state next l id st.keptRects
      { success (replaceWindow selected.state changed) with
        events := selected.events ++ viewportEvents given st next changed ++ [Parse.bytes "after-resize-pane"] }
  have dispatch : floatTransition g st inv cmd = some action := by
    simp [floatTransition, name, noT, noM, flagZ, target, data, given, id, action]
    split <;> try rfl
    split <;> rfl
  rw [dispatch] at ran
  simp only [Option.map_some, Option.some.injEq] at ran
  rw [← ran]
  apply finishFloating_property (P := P) ⟨wf, beforeFl, beforeZoom, beforeTiled⟩
  unfold action
  cases hzm : w.zoom with
  | some cache =>
    simp only [Option.isSome_some, ite_true]
    have hwinInv := mixedUnzoom_window_invariants_any (g := g) (st := st) data (beforeFl w live)
    let unz := fixWindowStatus given st (mixedUnzoom w l)
    have hunz : WellFormed (replaceWindow st unz) ∧
        FloatingOKState (replaceWindow st unz) ∧
        ZoomOKState g (replaceWindow st unz) :=
      replaceMixed_invariants wf live beforeFl beforeZoom
        ((fixWindowStatus_id _ _ _).trans (mixedUnzoom_id w l))
        (fixWindowStatus_valid (mixedUnzoom_valid w l (wf.windowsValid w live)))
        ((fixWindowStatus_panes _ _ _).trans (mixedUnzoom_panes w l))
        ((fixWindowStatus_layout _ _ _).trans (mixedUnzoom_layout w l))
        ⟨fixWindowStatus_floatingOK hwinInv.1, fixWindowStatus_zoomOK hwinInv.2 (mixedUnzoom_zoom w l)⟩
    have hpres : Preserves st (replaceWindow st (fixWindowStatus given st (mixedUnzoom w l))) :=
      replace_metadata_of_mem wf live ((fixWindowStatus_id _ _ _).trans (mixedUnzoom_id w l))
        (fixWindowStatus_valid (mixedUnzoom_valid w l (wf.windowsValid w live)))
        (congrArg (List.map Pane.id) ((fixWindowStatus_panes _ _ _).trans (mixedUnzoom_panes w l)))
        (congrArg Layout.root ((fixWindowStatus_layout _ _ _).trans (mixedUnzoom_layout w l))).symm
    exact ⟨hunz.1, hunz.2.1, hunz.2.2, hpres.geometry.allTiled beforeTiled⟩
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, ite_false]
    by_cases hle : w.panes.length ≤ 1
    · simp only [hle, ite_true]
      exact ⟨wf, beforeFl, beforeZoom, beforeTiled⟩
    · simp only [hle, ite_false]
      have hmany : 1 < w.panes.length := by omega
      let keepFocus := l.modal.any (· != id) ||
        (l.overZoom.contains w.focus.active && l.root.isFloat w.focus.active)
      let selected := if keepFocus then success st else selectId st t w id false
      have hselInv : Preserves st selected.state ∧ FloatingOKState selected.state ∧
          ZoomOKState g selected.state ∧ AllTiled selected.state := by
        cases hkf : keepFocus with
        | true =>
          simp only [selected, hkf, ite_true, success]
          exact ⟨Preserves.refl st, beforeFl, beforeZoom, beforeTiled⟩
        | false =>
          simp only [selected, hkf, Bool.false_eq_true, ite_false]
          exact selectId_invariants wf live hidMem hzm beforeFl beforeZoom beforeTiled
      have hselWf := hselInv.1.wf wf
      have hnextEq : ∃ next, windowById selected.state w.id = some next ∧
          next ∈ selected.state.windows ∧ next.id = w.id ∧ next.floating = some l ∧
          next.panes.length = w.panes.length := by
        cases hkf : keepFocus with
        | true =>
          have hfind : windowById st w.id = some w := windowById_of_mem wf live
          exact ⟨w, by simpa [selected, hkf, success] using hfind,
            by simpa [selected, hkf, success] using live, rfl, data, rfl⟩
        | false =>
          by_cases hsame : id = w.focus.active
          · have hfind : windowById st w.id = some w := windowById_of_mem wf live
            exact ⟨w, by simpa [selected, hkf, selectId, hsame, success] using hfind,
              by simpa [selected, hkf, selectId, hsame, success] using live, rfl, data, rfl⟩
          · have hbf : (id == w.focus.active) = false := beq_eq_false_iff_ne.mpr hsame
            let upd : Window := { modifyPane w id (fun p => { p with activePoint := st.nextActivePoint }) with focus := w.focus.select id }
            have hmemUpd : upd ∈ selected.state.windows := by
              simp only [selected, hkf, Bool.false_eq_true, ite_false, selectId, hbf, activate,
                success, replaceWindow, freshActivePoint]
              exact List.mem_map.mpr ⟨w, live, by simp [upd, modifyPane]⟩
            have hfind : windowById selected.state w.id = some upd :=
              windowById_of_mem hselWf hmemUpd
            exact ⟨upd, hfind, hmemUpd, rfl, data, by simp [upd, modifyPane]⟩
      obtain ⟨next, hnextFind, hnextMem, hnextId, hnextFl, hnextLen⟩ := hnextEq
      rw [hnextFind]
      simp only [Option.getD_some]
      have hnextMany : 1 < next.panes.length := by omega
      have hzmInv := mixedZoom_window_invariants (g := given) (id := id) (kept := st.keptRects) hselWf hnextMem hnextFl
        (hselInv.2.1 next hnextMem) (hselInv.2.2.2 next hnextMem) hnextMany
      have hrepPres : Preserves selected.state (replaceWindow selected.state (mixedZoom given selected.state next l id st.keptRects)) :=
        replace_metadata_of_mem hselWf hnextMem (mixedZoom_id _ _ _ _ _)
          (mixedZoom_valid _ _ _ _ _ (hselWf.windowsValid next hnextMem))
          (congrArg (List.map Pane.id) (mixedZoom_ids _ _ _ _ _))
          (congrArg Layout.root (mixedZoom_layout _ _ _ _ _)).symm
      refine ⟨hrepPres.wf hselWf, ?_, ?_, hrepPres.geometry.allTiled hselInv.2.2.2⟩
      · intro out mem
        obtain ⟨old, oldMem, eq⟩ := List.mem_map.mp mem
        change (if old.id == (mixedZoom given selected.state next l id st.keptRects).id then
          mixedZoom given selected.state next l id st.keptRects else old) = out at eq
        split at eq
        · exact eq ▸ hzmInv.1
        · exact eq ▸ hselInv.2.1 old oldMem
      · intro out mem
        obtain ⟨old, oldMem, eq⟩ := List.mem_map.mp mem
        change (if old.id == (mixedZoom given selected.state next l id st.keptRects).id then
          mixedZoom given selected.state next l id st.keptRects else old) = out at eq
        split at eq
        · exact eq ▸ zoomOK_options_frame rfl rfl hzmInv.2
        · exact eq ▸ zoomOK_options_frame rfl rfl (hselInv.2.2.1 old oldMem)

theorem runFloating_zoom_roundtrip {g : Given} {st : State} {inv1 inv2 : Invocation}
    {cmd1 cmd2 : Command} {t1 t2 : Find.FindState} {w : Window} {l : Floating.Layout}
    {step1 step2 : Step}
    (name1 : textOf (entryName cmd1) = "resize-pane")
    (noT1 : has cmd1 'T' = false) (noM1 : has cmd1 'M' = false) (flagZ1 : has cmd1 'Z' = true)
    (target1 : zoomTarget (floatingTargetGiven g st cmd1) st inv1 cmd1 't' .pane = some (t1, w))
    (data : w.floating = some l) (unzoomed : w.zoom = none) (many : 1 < w.panes.length)
    (live : w ∈ st.windows) (inWindow1 : ∀ p, t1.pane = some p → p ∈ w.panes.map Pane.id)
    (wf : WellFormed st) (beforeFl : FloatingOKState st) (beforeZoom : ZoomOKState g st)
    (beforeTiled : AllTiled st)
    (ran1 : runFloatingUnchecked g st inv1 cmd1 = some step1)
    (name2 : textOf (entryName cmd2) = "resize-pane")
    (noT2 : has cmd2 'T' = false) (noM2 : has cmd2 'M' = false) (flagZ2 : has cmd2 'Z' = true)
    (w1 : Window)
    (target2 : zoomTarget (floatingTargetGiven g step1.state cmd2) step1.state inv2 cmd2 't' .pane = some (t2, w1))
    (sameWin : w1.id = w.id)
    (ran2 : runFloatingUnchecked g step1.state inv2 cmd2 = some step2) :
    WellFormed step2.state ∧ FloatingOKState step2.state ∧
      ZoomOKState g step2.state ∧ AllTiled step2.state ∧
      ∃ w2, windowById step2.state w.id = some w2 ∧
        w2.zoom = none ∧
        w2.floating.map (·.root) = some l.root ∧
        w2.floating.map (·.live) = some none ∧
        w2.floating.map (·.overZoom) = some l.overZoom := by
  have h1 := runFloating_zoomToggle_invariants name1 noT1 noM1 flagZ1 target1 data live inWindow1
    wf beforeFl beforeZoom beforeTiled ran1
  have h1live : w1 ∈ step1.state.windows := zoomTarget_mem target2
  let given1 := floatingTargetGiven g st cmd1
  let id1 := t1.pane.getD w.focus.active
  have hid1Mem : id1 ∈ w.panes.map Pane.id := by
    cases hp : t1.pane with
    | none => simpa [id1, hp] using (wf.windowsValid w live).activePane
    | some p => simpa [id1, hp] using inWindow1 p hp
  let keepFocus := l.modal.any (· != id1) ||
    (l.overZoom.contains w.focus.active && l.root.isFloat w.focus.active)
  let selStep := if keepFocus then success st else selectId st t1 w id1 false
  let selSt := selStep.state
  have hdispatch1 : floatTransition g st inv1 cmd1 = some
      { success (replaceWindow selSt (mixedZoom given1 selSt ((windowById selSt w.id).getD w) l id1 st.keptRects)) with
        events := selStep.events ++
          viewportEvents given1 st ((windowById selSt w.id).getD w)
            (mixedZoom given1 selSt ((windowById selSt w.id).getD w) l id1 st.keptRects) ++
          [Parse.bytes "after-resize-pane"] } := by
    simp [floatTransition, name1, noT1, noM1, flagZ1, target1, data, unzoomed,
      Nat.not_le.mpr many, given1, id1, keepFocus, selStep, selSt]
  have hst1 : step1.state = replaceWindow selSt
      (mixedZoom given1 selSt ((windowById selSt w.id).getD w) l id1 st.keptRects) := by
    unfold runFloatingUnchecked at ran1
    rw [hdispatch1] at ran1
    simp only [Option.map_some, Option.some.injEq] at ran1
    rw [← ran1]
    simp [finishFloating, finish, success]
  have hselWf : WellFormed selSt := by
    cases hkf : keepFocus with
    | true => simpa [selSt, selStep, hkf, success] using wf
    | false =>
      simpa [selSt, selStep, hkf] using
        (selectId_invariants wf live hid1Mem unzoomed beforeFl beforeZoom beforeTiled).1.wf wf
  have hselFl : FloatingOKState selSt := by
    cases hkf : keepFocus with
    | true => simpa [selSt, selStep, hkf, success] using beforeFl
    | false =>
      simpa [selSt, selStep, hkf] using
        (selectId_invariants wf live hid1Mem unzoomed beforeFl beforeZoom beforeTiled).2.1
  have hnext : ∃ next, windowById selSt w.id = some next ∧ next ∈ selSt.windows ∧
      next.id = w.id ∧ next.floating = some l ∧ next.panes.length = w.panes.length := by
    cases hkf : keepFocus with
    | true =>
      exact ⟨w, by simpa [selSt, selStep, hkf, success] using windowById_of_mem wf live,
        by simpa [selSt, selStep, hkf, success] using live, rfl, data, rfl⟩
    | false =>
      by_cases hsame : id1 = w.focus.active
      · exact ⟨w, by simpa [selSt, selStep, hkf, selectId, hsame, success] using windowById_of_mem wf live,
          by simpa [selSt, selStep, hkf, selectId, hsame, success] using live, rfl, data, rfl⟩
      · have hbf : (id1 == w.focus.active) = false := beq_eq_false_iff_ne.mpr hsame
        let upd : Window := { modifyPane w id1 (fun p => { p with activePoint := st.nextActivePoint }) with focus := w.focus.select id1 }
        have hm : upd ∈ selSt.windows := by
          simp only [selSt, selStep, hkf, Bool.false_eq_true, ite_false, selectId, hbf, activate,
            success, replaceWindow, freshActivePoint]
          exact List.mem_map.mpr ⟨w, live, by simp [upd, modifyPane]⟩
        exact ⟨upd, windowById_of_mem hselWf hm, hm, rfl, data, by simp [upd, modifyPane]⟩
  obtain ⟨next, hnf, hnm, hnid, hnfl, hnlen⟩ := hnext
  have hzmIn : mixedZoom given1 selSt next l id1 st.keptRects ∈ step1.state.windows := by
    rw [hst1, hnf]
    simp only [Option.getD_some, replaceWindow]
    exact List.mem_map.mpr ⟨next, hnm, by simp [mixedZoom_id]⟩
  have hw1Eq : w1 = mixedZoom given1 selSt next l id1 st.keptRects :=
    same_of_mem_nodup_map h1.1.windowIds h1live hzmIn (sameWin.trans ((mixedZoom_id _ _ _ _ _).trans hnid).symm)
  have hnmany : 1 < next.panes.length := by omega
  have hw1Zoom : w1.zoom.isSome = true := by
    rw [hw1Eq]
    simp [mixedZoom, Nat.not_le.mpr hnmany]
  have hw1FlIsSome : w1.floating.isSome = true := by
    rw [hw1Eq]
    simp [mixedZoom, Nat.not_le.mpr hnmany]
  obtain ⟨l1, hl1⟩ := Option.isSome_iff_exists.mp hw1FlIsSome
  let unz2 := fixWindowStatus (floatingTargetGiven g step1.state cmd2) step1.state (mixedUnzoom w1 l1)
  have hdispatch2 : floatTransition g step1.state inv2 cmd2 = some
      { success (replaceWindow step1.state unz2) with
        events := viewportEvents (floatingTargetGiven g step1.state cmd2) step1.state w1 unz2 ++
          [Parse.bytes "after-resize-pane"] } := by
    simp [floatTransition, name2, noT2, noM2, flagZ2, target2, hl1, hw1Zoom, unz2]
  have hst2 : step2.state = replaceWindow step1.state unz2 := by
    unfold runFloatingUnchecked at ran2
    rw [hdispatch2] at ran2
    simp only [Option.map_some, Option.some.injEq] at ran2
    rw [← ran2]
    simp [finishFloating, finish, success]
  have h2WinInv := mixedUnzoom_window_invariants_any (g := g) (st := step1.state) hl1 (h1.2.1 w1 h1live)
  have h2Inv : WellFormed (replaceWindow step1.state unz2) ∧
      FloatingOKState (replaceWindow step1.state unz2) ∧
      ZoomOKState g (replaceWindow step1.state unz2) :=
    replaceMixed_invariants h1.1 h1live h1.2.1 h1.2.2.1
    ((fixWindowStatus_id _ _ _).trans (mixedUnzoom_id w1 l1))
    (fixWindowStatus_valid (mixedUnzoom_valid w1 l1 (h1.1.windowsValid w1 h1live)))
    ((fixWindowStatus_panes _ _ _).trans (mixedUnzoom_panes w1 l1))
    ((fixWindowStatus_layout _ _ _).trans (mixedUnzoom_layout w1 l1))
    ⟨fixWindowStatus_floatingOK h2WinInv.1, fixWindowStatus_zoomOK h2WinInv.2 (mixedUnzoom_zoom w1 l1)⟩
  have h2Pres : Preserves step1.state (replaceWindow step1.state unz2) :=
    replace_metadata_of_mem h1.1 h1live ((fixWindowStatus_id _ _ _).trans (mixedUnzoom_id w1 l1))
      (fixWindowStatus_valid (mixedUnzoom_valid w1 l1 (h1.1.windowsValid w1 h1live)))
      (congrArg (List.map Pane.id) ((fixWindowStatus_panes _ _ _).trans (mixedUnzoom_panes w1 l1)))
      (congrArg Layout.root ((fixWindowStatus_layout _ _ _).trans (mixedUnzoom_layout w1 l1))).symm
  have h2Wf : WellFormed step2.state := by rw [hst2]; exact h2Inv.1
  have h2Fl : FloatingOKState step2.state := by rw [hst2]; exact h2Inv.2.1
  have h2Zm : ZoomOKState g step2.state := by rw [hst2]; exact h2Inv.2.2
  have h2Tiled : AllTiled step2.state := by rw [hst2]; exact h2Pres.geometry.allTiled h1.2.2.2
  have hrt := mixedZoom_unzoom_roundtrip (kept := st.keptRects) given1 selSt next l id1 hnfl (hselFl next hnm) hnmany
    (windowPaneIds_unique hselWf hnm)
  have hl1Eq : (mixedZoom given1 selSt next l id1 st.keptRects).floating.getD l = l1 := by
    rw [← hw1Eq, hl1]; rfl
  have hw2Mem : unz2 ∈ step2.state.windows := by
    rw [hst2, replaceWindow]
    exact List.mem_map.mpr ⟨w1, h1live, by simp [unz2, fixWindowStatus_id, mixedUnzoom_id]⟩
  have hw2Id : unz2.id = w.id := (fixWindowStatus_id _ _ _).trans ((mixedUnzoom_id w1 l1).trans sameWin)
  have hfind2 : windowById step2.state w.id = some unz2 := by
    rw [← hw2Id]
    exact windowById_of_mem h2Wf hw2Mem
  have hmapFix : ∀ {α : Type} (f : Floating.Layout → α), (∀ fl s, f (fl.fixStatus s) = f fl) →
      unz2.floating.map f = (mixedUnzoom w1 l1).floating.map f := by
    intro _ f hf
    dsimp only [unz2, fixWindowStatus]
    cases (mixedUnzoom w1 l1).floating with
    | none => rfl
    | some fl => simp [hf]
  refine ⟨h2Wf, h2Fl, h2Zm, h2Tiled, unz2, hfind2, ?_, ?_, ?_, ?_⟩
  · change (mixedUnzoom w1 l1).zoom = none; rw [hw1Eq, ← hl1Eq]; exact hrt.1
  · rw [hmapFix _ (fun _ _ => rfl), hw1Eq, ← hl1Eq]; exact hrt.2.2.2.2.1
  · rw [hmapFix _ (fun _ _ => rfl), hw1Eq, ← hl1Eq]; exact hrt.2.2.2.2.2.1
  · rw [hmapFix _ (fun _ _ => rfl), hw1Eq, ← hl1Eq]; exact hrt.2.2.2.2.2.2.1

end Tmuxspec.Server.Panes
