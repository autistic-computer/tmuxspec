import Tmuxspec.Server.SessionsCore

namespace Tmuxspec.Server.WinlinkTree

@[simp] theorem paint_inorder (color : Bool) (t : WinlinkTree) : (t.paint color).inorder = t.inorder := by
  cases t <;> rfl

@[simp] theorem balanceLeft_inorder (color : Bool) (left : WinlinkTree) (key : Nat) (right : WinlinkTree) :
    (balanceLeft color left key right).inorder = left.inorder ++ key :: right.inorder := by
  unfold balanceLeft
  split <;> simp [inorder, List.append_assoc]
  all_goals split <;> simp [inorder, List.append_assoc]

@[simp] theorem balanceRight_inorder (color : Bool) (left : WinlinkTree) (key : Nat) (right : WinlinkTree) :
    (balanceRight color left key right).inorder = left.inorder ++ key :: right.inorder := by
  unfold balanceRight
  split <;> simp [inorder, List.append_assoc]
  all_goals split <;> simp [inorder, List.append_assoc]

@[simp] theorem restoreLeftBlack_inorder (color : Bool) (left : WinlinkTree) (key : Nat)
    (right : WinlinkTree) :
    (restoreLeftBlack color left key right).2.inorder = left.inorder ++ key :: right.inorder := by
  unfold restoreLeftBlack
  split <;> simp [inorder, List.append_assoc]

@[simp] theorem restoreRightBlack_inorder (color : Bool) (left : WinlinkTree) (key : Nat)
    (right : WinlinkTree) :
    (restoreRightBlack color left key right).2.inorder = left.inorder ++ key :: right.inorder := by
  unfold restoreRightBlack
  split <;> simp [inorder, List.append_assoc]

@[simp] theorem restoreLeft_inorder (color : Bool) (left : WinlinkTree) (key : Nat)
    (right : WinlinkTree) :
    (restoreLeft color left key right).2.inorder = left.inorder ++ key :: right.inorder := by
  unfold restoreLeft
  split <;> simp [inorder, List.append_assoc]

@[simp] theorem restoreRight_inorder (color : Bool) (left : WinlinkTree) (key : Nat)
    (right : WinlinkTree) :
    (restoreRight color left key right).2.inorder = left.inorder ++ key :: right.inorder := by
  unfold restoreRight
  split <;> simp [inorder, List.append_assoc]

@[simp] theorem promote_inorder (color : Bool) (child : WinlinkTree) :
    (promote color child).2.inorder = child.inorder := by
  cases color <;> simp [promote]

@[simp] theorem keepLeft_inorder (color deficit : Bool) (left : WinlinkTree) (key : Nat)
    (right : WinlinkTree) :
    (keepLeft color deficit left key right).2.inorder = left.inorder ++ key :: right.inorder := by
  cases deficit <;> simp [keepLeft, inorder]

@[simp] theorem keepRight_inorder (color deficit : Bool) (left : WinlinkTree) (key : Nat)
    (right : WinlinkTree) :
    (keepRight color deficit left key right).2.inorder = left.inorder ++ key :: right.inorder := by
  cases deficit <;> simp [keepRight, inorder]

theorem pullMinimum_inorder (t : WinlinkTree) :
    match t.pullMinimum with
    | none => t.inorder = []
    | some (key, _, rest) => t.inorder = key :: rest.inorder := by
  induction t with
  | empty => rfl
  | node color left key right ih _ =>
    cases left with
    | empty => cases color <;> simp [pullMinimum, promote, inorder]
    | node lc a prior b =>
      cases h : (node lc a prior b).pullMinimum with
      | none =>
        rw [h] at ih
        simp [inorder] at ih
      | some data =>
        rcases data with ⟨minimum, deficit, rest⟩
        rw [h] at ih
        have carried := congrArg (fun keys => keys ++ key :: right.inorder) ih
        cases deficit <;> simpa [pullMinimum, h, inorder, bind, Option.bind, pure, keepLeft] using carried

@[simp] theorem eraseHere_inorder (color : Bool) (left : WinlinkTree) (key : Nat)
    (right : WinlinkTree) :
    (eraseHere color left key right).2.inorder = left.inorder ++ right.inorder := by
  unfold eraseHere
  split
  · simp [inorder]
  · simp [inorder]
  · rename_i notEmpty
    have h := pullMinimum_inorder right
    split
    · rename_i absent
      rw [absent] at h
      cases right <;> simp_all [inorder]
    · rename_i minimum deficit rest removed
      rw [removed] at h
      simp [h]

def insertKey (key : Nat) : List Nat → List Nat
  | [] => [key]
  | old :: rest =>
    if key < old then key :: old :: rest
    else if old < key then old :: insertKey key rest
    else old :: rest

theorem insertKey_at (left right : List Nat) (old key : Nat) (before : ∀ a ∈ left, a < old) :
    insertKey key (left ++ old :: right) =
      if key < old then insertKey key left ++ old :: right
      else if old < key then left ++ old :: insertKey key right
      else left ++ old :: right := by
  induction left with
  | nil => simp [insertKey]
  | cons a tail ih =>
    have lt := before a (by simp)
    have prior := ih (fun x hx => before x (by simp [hx]))
    by_cases low : key < a
    · have lowOld : key < old := by omega
      simp [insertKey, low, lowOld]
    · by_cases high : a < key
      · by_cases lowOld : key < old <;> simp [insertKey, low, high, lowOld, prior] <;> split <;> rfl
      · have lowOld : key < old := by omega
        simp [insertKey, low, high, lowOld]

theorem inorder_split {color : Bool} {left : WinlinkTree} {old : Nat} {right : WinlinkTree}
    (ordered : (node color left old right).inorder.Pairwise (· < ·)) :
    left.inorder.Pairwise (· < ·) ∧ right.inorder.Pairwise (· < ·) ∧
      (∀ a ∈ left.inorder, a < old) ∧ ∀ a ∈ right.inorder, old < a := by
  rw [inorder, List.pairwise_append, List.pairwise_cons] at ordered
  exact ⟨ordered.1, ordered.2.1.2, fun a ha => ordered.2.2 a ha old (by simp), ordered.2.1.1⟩

theorem insertRaw_inorder (t : WinlinkTree) (key : Nat)
    (ordered : t.inorder.Pairwise (· < ·)) :
    (insertRaw key t).inorder = insertKey key t.inorder := by
  induction t with
  | empty => rfl
  | node color left old right ihL ihR =>
    obtain ⟨orderedL, orderedR, before, _⟩ := inorder_split ordered
    rw [insertRaw, inorder, insertKey_at _ _ _ _ before]
    split
    · simp [ihL orderedL]
    · split
      · simp [ihR orderedR]
      · rfl

theorem eraseRaw_inorder (t : WinlinkTree) (key : Nat)
    (ordered : t.inorder.Pairwise (· < ·)) :
    (eraseRaw key t).2.inorder = t.inorder.filter (· != key) := by
  induction t with
  | empty => rfl
  | node color left old right ihL ihR =>
    obtain ⟨orderedL, orderedR, before, after⟩ := inorder_split ordered
    have leftSame (h : old ≤ key) : left.inorder.filter (· != key) = left.inorder :=
      List.filter_eq_self.mpr fun a ha => by
        have lt := before a ha
        simp [show a ≠ key by omega]
    have rightSame (h : key ≤ old) : right.inorder.filter (· != key) = right.inorder :=
      List.filter_eq_self.mpr fun a ha => by
        have lt := after a ha
        simp [show a ≠ key by omega]
    rw [eraseRaw, inorder, List.filter_append]
    by_cases low : key < old
    · simp [low, ihL orderedL, rightSame (Nat.le_of_lt low), show old ≠ key by omega]
    · by_cases high : old < key
      · simp [low, high, ihR orderedR, leftSame (Nat.le_of_lt high), show old ≠ key by omega]
      · have same : key = old := by omega
        subst key
        simp [leftSame (Nat.le_refl _), rightSame (Nat.le_refl _)]

theorem tree_inorder (t : WinlinkTree) (key : Nat)
    (ordered : t.inorder.Pairwise (· < ·)) :
    (t.insert key).inorder = insertKey key t.inorder ∧
      (t.erase key).inorder = t.inorder.filter (· != key) :=
  ⟨by simpa [insert] using insertRaw_inorder t key ordered,
    by simpa [erase] using eraseRaw_inorder t key ordered⟩

theorem mem_insertKey {a key : Nat} {keys : List Nat} (h : a ∈ insertKey key keys) :
    a = key ∨ a ∈ keys := by
  induction keys with
  | nil => simpa [insertKey] using h
  | cons old rest ih =>
    simp only [insertKey] at h
    split at h
    · simpa using h
    · split at h
      · rcases List.mem_cons.mp h with rfl | tail
        · exact Or.inr (by simp)
        · exact (ih tail).imp_right (List.mem_cons_of_mem _)
      · exact Or.inr h

theorem insertKey_ordered (key : Nat) {keys : List Nat} (ordered : keys.Pairwise (· < ·)) :
    (insertKey key keys).Pairwise (· < ·) := by
  induction keys with
  | nil => simp [insertKey]
  | cons old rest ih =>
    obtain ⟨lower, tail⟩ := List.pairwise_cons.mp ordered
    simp only [insertKey]
    split
    · rename_i before
      exact List.pairwise_cons.mpr ⟨fun a ha => by
        rcases List.mem_cons.mp ha with rfl | mem
        · exact before
        · exact Nat.lt_trans before (lower a mem), ordered⟩
    · split
      · rename_i after
        exact List.pairwise_cons.mpr ⟨fun a ha => by
          rcases mem_insertKey ha with rfl | mem
          · exact after
          · exact lower a mem, ih tail⟩
      · exact ordered

theorem tree_ordered (t : WinlinkTree) (key : Nat) (ordered : t.inorder.Pairwise (· < ·)) :
    (t.insert key).inorder.Pairwise (· < ·) ∧ (t.erase key).inorder.Pairwise (· < ·) := by
  obtain ⟨inserted, erased⟩ := tree_inorder t key ordered
  rw [inserted, erased]
  exact ⟨insertKey_ordered key ordered, ordered.sublist List.filter_sublist⟩

inductive RB : WinlinkTree → Nat → Prop where
  | empty : RB .empty 0
  | black : RB l n → RB r n → RB (.node false l k r) (n + 1)
  | red : RB l n → RB r n → l.red = false → r.red = false → RB (.node true l k r) n

def Nearly (t : WinlinkTree) (n : Nat) : Prop :=
  match t with
  | .node true l _ r => RB l n ∧ RB r n ∧ (l.red = false ∨ r.red = false)
  | t => RB t n

@[simp] theorem paint_black (t : WinlinkTree) : (t.paint false).red = false := by
  cases t <;> rfl

theorem RB.nearly {t : WinlinkTree} {n : Nat} (h : RB t n) : Nearly t n := by
  cases h with
  | empty => exact RB.empty
  | black l r => exact RB.black l r
  | red l r lc _ => exact ⟨l, r, Or.inl lc⟩

theorem RB.blacken {t : WinlinkTree} {n : Nat} (h : RB t n) :
    RB (t.paint false) (n + t.red.toNat) := by
  cases h with
  | empty => exact RB.empty
  | black l r => exact RB.black l r
  | red l r _ _ => exact RB.black l r

theorem Nearly.blacken {t : WinlinkTree} {n : Nat} (h : Nearly t n) :
    RB (t.paint false) (n + t.red.toNat) := by
  cases t with
  | empty => cases h; exact RB.empty
  | node c l k r =>
    cases c
    · exact h
    · exact RB.black h.1 h.2.1

theorem RB.redChildren {l r : WinlinkTree} {k n : Nat} (h : RB (.node true l k r) n) :
    RB l n ∧ RB r n ∧ l.red = false ∧ r.red = false := by
  cases h with
  | red hl hr lc rc => exact ⟨hl, hr, lc, rc⟩

theorem balanceLeft_inner (a b c right : WinlinkTree) (x y key : Nat) (blackA : a.red = false) :
    balanceLeft false (.node true a x (.node true b y c)) key right =
      if right.red then .node true (.node false a x (.node true b y c)) key (right.paint false)
      else .node false (.node true a x b) y (.node true c key right) := by
  cases a with
  | empty => rfl
  | node color l k r =>
    cases color
    · rfl
    · simp [red] at blackA

theorem balanceLeft_stable (l r right : WinlinkTree) (k key : Nat)
    (blackL : l.red = false) (blackR : r.red = false) :
    balanceLeft false (.node true l k r) key right = .node false (.node true l k r) key right := by
  cases l <;> cases r <;> simp_all [red, balanceLeft]

theorem balanceLeft_black {t right : WinlinkTree} {key h : Nat}
    (left : Nearly t h) (rightRB : RB right h) :
    RB (balanceLeft false t key right) (h + 1) := by
  cases t with
  | empty => exact RB.black left rightRB
  | node color l k r =>
    cases color
    · exact RB.black left rightRB
    · change RB l h ∧ RB r h ∧ (l.red = false ∨ r.red = false) at left
      have flipped (redRight : right.red = true) :
          RB (.node true ((.node true l k r : WinlinkTree).paint false) key
              (right.paint false)) (h + 1) :=
        RB.red (RB.black left.1 left.2.1)
          (by simpa [redRight] using rightRB.blacken) (by rfl) (paint_black _)
      by_cases redL : l.red = true
      · cases l with
        | empty => simp [red] at redL
        | node lc a x b =>
          change lc = true at redL
          subst lc
          have blackR : r.red = false := left.2.2.resolve_left (by simp [red])
          change RB (if right.red then
              .node true (.node false (.node true a x b) k r) key (right.paint false)
            else .node false (.node true a x b) k (.node true r key right)) (h + 1)
          cases redRight : right.red
          · simpa [redRight] using RB.black left.1 (RB.red left.2.1 rightRB blackR redRight)
          · simpa [redRight, paint] using flipped redRight
      · have blackL := Bool.eq_false_iff.mpr redL
        by_cases redR : r.red = true
        · cases r with
          | empty => simp [red] at redR
          | node rc b y c =>
            change rc = true at redR
            subst rc
            rw [balanceLeft_inner _ _ _ _ _ _ _ blackL]
            obtain ⟨bh, ch, bc, cc⟩ := left.2.1.redChildren
            cases redRight : right.red
            · simpa [redRight] using RB.black (RB.red left.1 bh blackL bc) (RB.red ch rightRB cc redRight)
            · simpa [redRight, paint] using flipped redRight
        · rw [balanceLeft_stable _ _ _ _ _ blackL (Bool.eq_false_iff.mpr redR)]
          exact RB.black (RB.red left.1 left.2.1 blackL (Bool.eq_false_iff.mpr redR)) rightRB

def mirror : WinlinkTree → WinlinkTree
  | .empty => .empty
  | .node color l k r => .node color r.mirror k l.mirror

@[simp] theorem mirror_red (t : WinlinkTree) : t.mirror.red = t.red := by
  cases t <;> rfl

@[simp] theorem mirror_mirror (t : WinlinkTree) : t.mirror.mirror = t := by
  induction t <;> simp_all [mirror]

@[simp] theorem mirror_paint (t : WinlinkTree) (c : Bool) :
    (t.paint c).mirror = t.mirror.paint c := by
  cases t <;> rfl

theorem RB.mirror {t : WinlinkTree} {n : Nat} (h : RB t n) : RB t.mirror n := by
  induction h with
  | empty => exact RB.empty
  | @black l n r k hl hr il ir => exact RB.black ir il
  | @red l n r k hl hr lc rc il ir => exact RB.red ir il (by simpa using rc) (by simpa using lc)

theorem Nearly.mirror {t : WinlinkTree} {n : Nat} (h : Nearly t n) : Nearly t.mirror n := by
  cases t with
  | empty => exact h
  | node c l k r =>
    cases c
    · exact (show RB _ _ from h).mirror
    · exact ⟨h.2.1.mirror, h.1.mirror, by simpa using h.2.2.symm⟩

theorem balanceRight_mirror (color : Bool) (l r : WinlinkTree) (k : Nat) :
    (balanceLeft color r.mirror k l.mirror).mirror = balanceRight color l k r := by
  cases color
  · cases r with
    | empty => simp [mirror, balanceLeft, balanceRight]
    | node c a key b =>
      cases c
      · simp [mirror, balanceLeft, balanceRight]
      · cases b with
        | empty =>
          cases a with
          | empty => simp [mirror, balanceLeft, balanceRight]
          | node ac al ak ar =>
            cases ac <;> simp [mirror, balanceLeft, balanceRight]
            all_goals split <;> simp only [mirror, mirror_paint, mirror_mirror]
        | node bc bl bk br =>
          cases bc
          · cases a with
            | empty => simp [mirror, balanceLeft, balanceRight]
            | node ac al ak ar =>
              cases ac <;> simp [mirror, balanceLeft, balanceRight]
              all_goals split <;> simp only [mirror, mirror_paint, mirror_mirror]
          · simp [mirror, balanceLeft, balanceRight]
            split <;> simp only [mirror, mirror_paint, mirror_mirror]
  · simp [mirror, balanceLeft, balanceRight]

theorem balanceRight_black {left t : WinlinkTree} {key h : Nat}
    (leftRB : RB left h) (right : Nearly t h) :
    RB (balanceRight false left key t) (h + 1) :=
  balanceRight_mirror false left t key ▸ (balanceLeft_black right.mirror leftRB.mirror).mirror

theorem insertRaw_rb {t : WinlinkTree} {n : Nat} (h : RB t n) (key : Nat) :
    Nearly (insertRaw key t) n ∧ (t.red = false → RB (insertRaw key t) n) := by
  induction h with
  | empty =>
    exact ⟨⟨RB.empty, RB.empty, Or.inl rfl⟩, fun _ => RB.red RB.empty RB.empty rfl rfl⟩
  | @black l n r k hl hr il ir =>
    rw [insertRaw]
    split
    · have valid := balanceLeft_black il.1 hr (key := k)
      exact ⟨valid.nearly, fun _ => valid⟩
    · split
      · have valid := balanceRight_black hl ir.1 (key := k)
        exact ⟨valid.nearly, fun _ => valid⟩
      · exact ⟨(RB.black hl hr).nearly, fun _ => RB.black hl hr⟩
  | @red l n r k hl hr lc rc il ir =>
    rw [insertRaw]
    split
    · exact ⟨⟨il.2 lc, hr, Or.inr rc⟩, by simp [red]⟩
    · split
      · exact ⟨⟨hl, ir.2 rc, Or.inl lc⟩, by simp [red]⟩
      · exact ⟨⟨hl, hr, Or.inl lc⟩, by simp [red]⟩

theorem insert_rb {t : WinlinkTree} {n : Nat} (h : RB t n) (key : Nat) :
    ∃ m, RB (t.insert key) m ∧ (t.insert key).red = false :=
  ⟨_, (insertRaw_rb h key).1.blacken, paint_black _⟩

structure Erased (height : Nat) (oldRed : Bool) (result : Bool × WinlinkTree) : Prop where
  balance : ∃ n, RB result.2 n ∧ n + result.1.toNat = height
  root : result.2.red = true → oldRed = true
  deficit : result.1 = true → oldRed = false

theorem coloredNode {l r : WinlinkTree} {key n : Nat} (color : Bool)
    (left : RB l n) (right : RB r n) (compat : color = true → l.red = false ∧ r.red = false) :
    RB (.node color l key r) (n + (!color).toNat) := by
  cases color
  · exact RB.black left right
  · exact RB.red left right (compat rfl).1 (compat rfl).2

theorem erasedNode {l r : WinlinkTree} {key n : Nat} (color : Bool)
    (left : RB l n) (right : RB r n) (compat : color = true → l.red = false ∧ r.red = false) :
    Erased (n + (!color).toNat) color (false, .node color l key r) :=
  ⟨⟨_, coloredNode color left right compat, rfl⟩, id, by simp⟩

theorem promote_rb {child : WinlinkTree} {n : Nat} (h : RB child n) (color : Bool) :
    Erased (n + (!color).toNat) color (promote color child) := by
  cases color
  · cases was : child.red
    · refine ⟨⟨n, ?_, by simp [promote, was]⟩, ?_, fun _ => rfl⟩
      · simpa [promote, was] using h.blacken
      · simp [promote]
    · refine ⟨⟨n + 1, ?_, ?_⟩, ?_, fun _ => rfl⟩
      · simpa [promote, was] using h.blacken
      · simp [promote, was]
      · simp [promote]
  · exact ⟨⟨n, h, rfl⟩, fun _ => rfl, by simp [promote]⟩

theorem restoreLeftBlack_near (left a b outer : WinlinkTree) (key near sibling : Nat)
    (color : Bool) (black : outer.red = false) :
    restoreLeftBlack color left key (.node false (.node true a near b) sibling outer) =
      (false, .node color (.node false left key a) near (.node false b sibling outer)) := by
  cases outer <;> simp_all [red, restoreLeftBlack]

theorem restoreLeftBlack_plain (left inner outer : WinlinkTree) (key sibling : Nat)
    (color : Bool) (innerBlack : inner.red = false) (outerBlack : outer.red = false) :
    restoreLeftBlack color left key (.node false inner sibling outer) =
      (!color, .node false left key (.node true inner sibling outer)) := by
  cases inner <;> cases outer <;> simp_all [red, restoreLeftBlack, paint]

theorem restoreLeftBlack_rb {left right : WinlinkTree} {h key : Nat} (color : Bool)
    (short : RB left h) (sibling : RB right (h + 1)) (black : right.red = false) :
    Erased (h + 1 + (!color).toNat) color (restoreLeftBlack color left key right) := by
  cases sibling with
  | @black inner n outer pivot innerRB outerRB =>
    by_cases outerRed : outer.red = true
    · cases outer with
      | empty => simp [red] at outerRed
      | node oc a far b =>
        change oc = true at outerRed
        subst oc
        obtain ⟨ar, br, _, _⟩ := outerRB.redChildren
        exact erasedNode color (RB.black short innerRB) (RB.black ar br) (by simp [red])
    · have outerBlack := Bool.eq_false_iff.mpr outerRed
      by_cases innerRed : inner.red = true
      · cases inner with
        | empty => simp [red] at innerRed
        | node ic a near b =>
          change ic = true at innerRed
          subst ic
          rw [restoreLeftBlack_near _ _ _ _ _ _ _ _ outerBlack]
          obtain ⟨ar, br, _, _⟩ := innerRB.redChildren
          exact erasedNode color (RB.black short ar) (RB.black br outerRB) (by simp [red])
      · have innerBlack := Bool.eq_false_iff.mpr innerRed
        rw [restoreLeftBlack_plain _ _ _ _ _ _ innerBlack outerBlack]
        refine ⟨⟨h + 1, RB.black short (RB.red innerRB outerRB innerBlack outerBlack), rfl⟩,
          by simp [red], ?_⟩
        cases color <;> simp
  | red _ _ _ _ => simp [red] at black

theorem restoreLeft_rb {left right : WinlinkTree} {h key : Nat} (color : Bool)
    (short : RB left h) (sibling : RB right (h + 1))
    (compat : color = true → right.red = false) :
    Erased (h + 1 + (!color).toNat) color (restoreLeft color left key right) := by
  cases sibling with
  | black l r => exact restoreLeftBlack_rb color short (RB.black l r) rfl
  | @red inner n outer pivot innerRB outerRB innerBlack outerBlack =>
    have oldBlack : color = false := Bool.eq_false_iff.mpr fun yes => by
      have bad := compat yes
      simp [red] at bad
    subst color
    have turn := restoreLeftBlack_rb true (key := key) short innerRB innerBlack
    let fixed := restoreLeftBlack true left key inner
    change Erased _ true fixed at turn
    have noDrop : fixed.1 = false := Bool.eq_false_iff.mpr fun yes => by
      have bad := turn.deficit yes
      contradiction
    obtain ⟨n, good, height⟩ := turn.balance
    have hn : n = h + 1 := by simpa [noDrop] using height
    subst n
    change Erased _ false (false, .node false fixed.2 pivot outer)
    exact erasedNode false good outerRB (by simp)

theorem restoreRightBlack_mirror (left right : WinlinkTree) (key : Nat) (color : Bool) :
    let x := restoreLeftBlack color right.mirror key left.mirror
    (x.1, x.2.mirror) = restoreRightBlack color left key right := by
  cases left with
  | empty => simp [restoreLeftBlack, restoreRightBlack, mirror, paint]
  | node c outer pivot inner =>
    cases outer with
    | empty =>
      cases inner with
      | empty => simp [restoreLeftBlack, restoreRightBlack, mirror, paint]
      | node nc a k b =>
        cases nc <;> simp [restoreLeftBlack, restoreRightBlack, mirror, paint]
    | node oc a k b =>
      cases oc
      · cases inner with
        | empty => simp [restoreLeftBlack, restoreRightBlack, mirror, paint]
        | node nc a k b =>
          cases nc <;> simp [restoreLeftBlack, restoreRightBlack, mirror, paint]
      · simp [restoreLeftBlack, restoreRightBlack, mirror]

theorem restoreRight_mirror (left right : WinlinkTree) (key : Nat) (color : Bool) :
    let x := restoreLeft color right.mirror key left.mirror
    (x.1, x.2.mirror) = restoreRight color left key right := by
  cases left with
  | empty => exact restoreRightBlack_mirror _ _ _ _
  | node c outer pivot inner =>
    cases c
    · simpa only [mirror, restoreLeft, restoreRight] using
        restoreRightBlack_mirror (.node false outer pivot inner) right key color
    · have mirrored := congrArg Prod.snd (restoreRightBlack_mirror inner right key true)
      simp only at mirrored
      simp only [mirror, restoreLeft, restoreRight, mirror_mirror, mirrored]

theorem restoreRight_rb {left right : WinlinkTree} {h key : Nat} (color : Bool)
    (sibling : RB left (h + 1)) (short : RB right h)
    (compat : color = true → left.red = false) :
    Erased (h + 1 + (!color).toNat) color (restoreRight color left key right) := by
  rw [← restoreRight_mirror]
  have fixed := restoreLeft_rb (key := key) color short.mirror sibling.mirror
    (fun yes => by simpa using compat yes)
  refine ⟨?_, ?_, fixed.deficit⟩
  · obtain ⟨n, rb, hh⟩ := fixed.balance
    exact ⟨n, rb.mirror, hh⟩
  · intro h
    exact fixed.root (by simpa using h)

theorem keepLeft_rb {left right : WinlinkTree} {n key : Nat} {deficit oldLeft : Bool}
    (color : Bool) (changed : Erased n oldLeft (deficit, left)) (rightRB : RB right n)
    (compat : color = true → oldLeft = false ∧ right.red = false) :
    Erased (n + (!color).toNat) color (keepLeft color deficit left key right) := by
  obtain ⟨h, leftRB, height⟩ := changed.balance
  cases deficit with
  | false =>
    change h = n at height
    subst h
    exact erasedNode color leftRB rightRB (fun yes =>
      ⟨Bool.eq_false_iff.mpr (fun no => by
          have bad := (changed.root no).symm.trans (compat yes).1
          contradiction),
        (compat yes).2⟩)
  | true =>
    change h + 1 = n at height
    subst n
    exact restoreLeft_rb color leftRB rightRB (fun yes => (compat yes).2)

theorem keepRight_rb {left right : WinlinkTree} {n key : Nat} {deficit oldRight : Bool}
    (color : Bool) (leftRB : RB left n) (changed : Erased n oldRight (deficit, right))
    (compat : color = true → left.red = false ∧ oldRight = false) :
    Erased (n + (!color).toNat) color (keepRight color deficit left key right) := by
  obtain ⟨h, rightRB, height⟩ := changed.balance
  cases deficit with
  | false =>
    change h = n at height
    subst h
    exact erasedNode color leftRB rightRB (fun yes =>
      ⟨(compat yes).1, Bool.eq_false_iff.mpr (fun no => by
          have bad := (changed.root no).symm.trans (compat yes).2
          contradiction)⟩)
  | true =>
    change h + 1 = n at height
    subst n
    exact restoreRight_rb color leftRB rightRB (fun yes => (compat yes).1)

theorem pullMinimum_node_rb {left right : WinlinkTree} {n key : Nat} (color : Bool)
    (hl : RB left n) (hr : RB right n) (compat : color = true → left.red = false ∧ right.red = false)
    (ih : match left.pullMinimum with
      | none => left = .empty
      | some (_, deficit, rest) => Erased n left.red (deficit, rest)) :
    match (node color left key right).pullMinimum with
    | none => node color left key right = .empty
    | some (_, deficit, rest) =>
      Erased (n + (!color).toNat) color (deficit, rest) := by
  cases left with
  | empty =>
    simp only [pullMinimum]
    rcases h : promote color right with ⟨deficit, rest⟩
    exact h ▸ promote_rb hr color
  | node lc ll lk lr =>
    cases h : (node lc ll lk lr).pullMinimum with
    | none => simp [h] at ih
    | some data =>
      rcases data with ⟨minimum, deficit, rest⟩
      rw [h] at ih
      simp only [pullMinimum, h, bind, Option.bind, pure]
      rcases ready : keepLeft color deficit rest key right with ⟨short, next⟩
      exact ready ▸ keepLeft_rb color ih hr compat

theorem pullMinimum_rb {t : WinlinkTree} {n : Nat} (h : RB t n) :
    match t.pullMinimum with
    | none => t = .empty
    | some (_, deficit, rest) => Erased n t.red (deficit, rest) := by
  induction h with
  | empty => rfl
  | @black l n r k hl hr il ir =>
    exact pullMinimum_node_rb false hl hr (by simp) il
  | @red l n r k hl hr lc rc il ir =>
    simpa only [Bool.not_true, Bool.toNat_false, Nat.add_zero, red] using
      pullMinimum_node_rb true hl hr (fun _ => ⟨lc, rc⟩) il

theorem eraseHere_rb {color : Bool} {left right : WinlinkTree} {n key : Nat}
    (hl : RB left n) (hr : RB right n) (compat : color = true → left.red = false ∧ right.red = false) :
    Erased (n + (!color).toNat) color (eraseHere color left key right) := by
  cases left with
  | empty => exact promote_rb hr color
  | node lc ll lk lr =>
    cases right with
    | empty => exact promote_rb hl color
    | node rc rl rk rr =>
      have extracted := pullMinimum_rb hr
      cases h : (node rc rl rk rr).pullMinimum with
      | none => simp [h] at extracted
      | some data =>
        rcases data with ⟨minimum, deficit, rest⟩
        rw [h] at extracted
        simp only [eraseHere, h]
        exact keepRight_rb color hl extracted compat

theorem eraseRaw_rb {t : WinlinkTree} {n key : Nat} (h : RB t n) :
    Erased n t.red (eraseRaw key t) := by
  induction h with
  | empty => exact ⟨⟨0, RB.empty, rfl⟩, by simp [eraseRaw, red], by simp [eraseRaw]⟩
  | @black l n r k hl hr il ir =>
    rw [eraseRaw]
    split
    · rcases result : eraseRaw key l with ⟨short, rest⟩
      rw [result] at il
      exact keepLeft_rb false il hr (by simp)
    · split
      · rcases result : eraseRaw key r with ⟨short, rest⟩
        rw [result] at ir
        exact keepRight_rb false hl ir (by simp)
      · exact eraseHere_rb (color := false) hl hr (by simp)
  | @red l n r k hl hr lc rc il ir =>
    rw [eraseRaw]
    split
    · rcases result : eraseRaw key l with ⟨short, rest⟩
      rw [result] at il
      exact keepLeft_rb true il hr (fun _ => ⟨lc, rc⟩)
    · split
      · rcases result : eraseRaw key r with ⟨short, rest⟩
        rw [result] at ir
        exact keepRight_rb true hl ir (fun _ => ⟨lc, rc⟩)
      · exact eraseHere_rb (color := true) hl hr (fun _ => ⟨lc, rc⟩)

theorem erase_rb {t : WinlinkTree} {n : Nat} (h : RB t n) (key : Nat) :
    ∃ m, RB (t.erase key) m ∧ (t.erase key).red = false := by
  obtain ⟨_, good, _⟩ := (eraseRaw_rb (key := key) h).balance
  exact ⟨_, good.blacken, paint_black _⟩

theorem tree_rb {t : WinlinkTree} {height : Nat} (h : t.RB height) (key : Nat) :
    (∃ n, (t.insert key).RB n ∧ (t.insert key).red = false) ∧
      (∃ n, (t.erase key).RB n ∧ (t.erase key).red = false) :=
  ⟨insert_rb h key, erase_rb h key⟩

theorem fromKeys_rb (keys : List Nat) :
    ∃ n, (fromKeys keys).RB n ∧ (fromKeys keys).red = false := by
  have fold (keys : List Nat) (t : WinlinkTree)
      (valid : ∃ n, t.RB n ∧ t.red = false) :
      ∃ n, (keys.foldl insert t).RB n ∧ (keys.foldl insert t).red = false := by
    induction keys generalizing t with
    | nil => exact valid
    | cons key rest ih =>
      obtain ⟨_, rb, _⟩ := valid
      exact ih (t.insert key) (insert_rb rb key)
  exact fold keys .empty ⟨0, RB.empty, rfl⟩

theorem insertKey_end {keys : List Nat} {key : Nat} (before : ∀ old ∈ keys, old < key) :
    insertKey key keys = keys ++ [key] := by
  induction keys with
  | nil => rfl
  | cons old rest ih =>
    have this := before old (by simp)
    have prior := ih (fun n hn => before n (by simp [hn]))
    simp [insertKey, Nat.not_lt_of_ge (Nat.le_of_lt this), this, prior]

theorem fromKeys_inorder {keys : List Nat} (ordered : keys.Pairwise (· < ·)) :
    (fromKeys keys).inorder = keys := by
  have build (done suffix : List Nat) (t : WinlinkTree)
      (view : t.inorder = done) (whole : (done ++ suffix).Pairwise (· < ·)) :
      (suffix.foldl insert t).inorder = done ++ suffix := by
    induction suffix generalizing done t with
    | nil => simpa using view
    | cons next rest ih =>
      have pieces := List.pairwise_append.mp whole
      have prior := fun n hn => pieces.2.2 n hn next (by simp)
      have inserted := (tree_inorder t next (by simpa [view] using pieces.1)).1
      rw [view, insertKey_end prior] at inserted
      simpa [List.append_assoc] using ih (done ++ [next]) (t.insert next) inserted
        (by simpa [List.append_assoc] using whole)
  simpa [fromKeys] using build [] keys .empty rfl (by simpa using ordered)

theorem liveWinlinkTree_inorder (s : Session)
    (ordered : s.links.Pairwise (fun a b => a.index < b.index)) :
    (Sessions.liveWinlinkTree s).inorder = s.links.map Winlink.index := by
  have sorted : (s.links.map Winlink.index).Pairwise (· < ·) :=
    List.pairwise_map.mpr ordered
  unfold Sessions.liveWinlinkTree
  split
  · dsimp only
    split
    · rename_i same
      exact beq_iff_eq.mp same
    · exact fromKeys_inorder sorted
  · exact fromKeys_inorder sorted

def SessionTreeOK (s : Session) : Prop :=
  ∃ t, s.winlinkTree = some t ∧ t.inorder = s.links.map Winlink.index ∧
    ∃ n, t.RB n ∧ t.red = false

def WinlinkTreesOK (st : State) : Prop :=
  ∀ s ∈ st.sessions, SessionTreeOK s

theorem liveWinlinkTree_stored {s : Session} {t : WinlinkTree}
    (stored : s.winlinkTree = some t) (view : t.inorder = s.links.map Winlink.index) :
    Sessions.liveWinlinkTree s = t := by
  simp [Sessions.liveWinlinkTree, stored, view]

theorem liveWinlinkTree_no_rebuild {s : Session} (ok : SessionTreeOK s) :
    ∃ t, s.winlinkTree = some t ∧ Sessions.liveWinlinkTree s = t ∧
      t.inorder = s.links.map Winlink.index ∧ ∃ n, t.RB n ∧ t.red = false := by
  obtain ⟨t, stored, view, rb⟩ := ok
  exact ⟨t, stored, liveWinlinkTree_stored stored view, view, rb⟩

theorem initial_winlinkTreesOK (g : Given) (startup : Options.Startup) :
    WinlinkTreesOK (initial g startup) := by
  intro s hs
  simp [initial] at hs

theorem sessionTreeOK_of_same {s t : Session} (ok : SessionTreeOK s)
    (sameTree : t.winlinkTree = s.winlinkTree)
    (sameKeys : t.links.map Winlink.index = s.links.map Winlink.index) :
    SessionTreeOK t := by
  obtain ⟨tree, stored, view, rb⟩ := ok
  exact ⟨tree, sameTree.trans stored, view.trans sameKeys.symm, rb⟩

theorem empty_sessionTreeOK {s : Session} (empty : s.links = [])
    (stored : s.winlinkTree = some .empty) : SessionTreeOK s :=
  ⟨.empty, stored, by simp [empty, inorder], 0, RB.empty, rfl⟩

theorem insertOrdered_index_map (l : Winlink) (ls : List Winlink)
    (ordered : ls.Pairwise (fun a b => a.index < b.index))
    (fresh : ∀ x ∈ ls, x.index ≠ l.index) :
    (insertOrdered (fun a b : Winlink => a.index < b.index) l ls).map Winlink.index =
      insertKey l.index (ls.map Winlink.index) := by
  induction ls with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨_, tail⟩ := List.pairwise_cons.mp ordered
    have diff := fresh x (by simp)
    have rest := ih tail (fun y hy => fresh y (List.mem_cons_of_mem _ hy))
    by_cases low : l.index < x.index
    · simp [insertOrdered, insertKey, low]
    · have high : x.index < l.index := by omega
      simp [insertOrdered, insertKey, low, high, rest]

theorem map_filter_index (ls : List Winlink) (idx : Nat) :
    (ls.filter (·.index != idx)).map Winlink.index = (ls.map Winlink.index).filter (· != idx) := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    by_cases eq : l.index = idx <;> simp [eq, ih]

theorem insertLink_treeOK {s : Session} {l : Winlink}
    (ordered : s.links.Pairwise (fun a b => a.index < b.index))
    (fresh : ∀ x ∈ s.links, x.index ≠ l.index) (ok : SessionTreeOK s) :
    SessionTreeOK (Sessions.insertLink s l) := by
  obtain ⟨t, stored, view, n, rb, _⟩ := ok
  have live := liveWinlinkTree_stored stored view
  refine ⟨t.insert l.index, by simp [Sessions.insertLink, live], ?_, insert_rb rb l.index⟩
  rw [(tree_inorder t l.index (view ▸ List.pairwise_map.mpr ordered)).1, view]
  exact (insertOrdered_index_map l s.links ordered fresh).symm

theorem eraseLink_treeOK {s : Session} (idx : Nat)
    (ordered : s.links.Pairwise (fun a b => a.index < b.index)) (ok : SessionTreeOK s) :
    SessionTreeOK (Sessions.eraseLink s idx) := by
  obtain ⟨t, stored, view, n, rb, _⟩ := ok
  have live := liveWinlinkTree_stored stored view
  refine ⟨t.erase idx, by simp [Sessions.eraseLink, live], ?_, erase_rb rb idx⟩
  rw [(tree_inorder t idx (view ▸ List.pairwise_map.mpr ordered)).2, view]
  exact (map_filter_index s.links idx).symm

theorem rebuildIndex_treeOK (s : Session) (links : List Winlink) (current : Nat)
    (history : List Nat) (ordered : links.Pairwise (fun a b => a.index < b.index)) :
    SessionTreeOK (Sessions.rebuildIndex s links current history) :=
  ⟨fromKeys (links.map Winlink.index), rfl,
    fromKeys_inorder (List.pairwise_map.mpr ordered), fromKeys_rb _⟩

theorem insertKey_between (left right : List Nat) (key : Nat)
    (before : ∀ a ∈ left, a < key) (after : ∀ b ∈ right, key < b) :
    insertKey key (left ++ right) = left ++ key :: right := by
  induction left with
  | nil =>
    cases right with
    | nil => rfl
    | cons b rest =>
      have lt := after b (by simp)
      simp [insertKey, lt]
  | cons a tail ih =>
    have lt := before a (by simp)
    have notLt : ¬ key < a := Nat.not_lt_of_ge (Nat.le_of_lt lt)
    have rest := ih (fun x hx => before x (List.mem_cons_of_mem _ hx))
    simp [insertKey, lt, notLt, rest]

theorem shuffledFold_spec (start free : Nat) (rev suff : List Winlink) (t : WinlinkTree)
    (ordered : (rev.reverse ++ suff).Pairwise (fun a b => a.index < b.index))
    (noFree : ∀ l ∈ rev.reverse ++ suff, l.index ≠ free)
    (view : t.inorder = rev.reverse.map Winlink.index ++
      suff.map (fun l => if start ≤ l.index && l.index < free then l.index + 1 else l.index))
    (rb : ∃ n, t.RB n ∧ t.red = false) :
    let rekey := fun idx => if start ≤ idx && idx < free then idx + 1 else idx
    let final := rev.foldl (fun tree l =>
      let key := rekey l.index
      if key == l.index then tree else (tree.erase l.index).insert key) t
    final.inorder = (rev.reverse ++ suff).map (fun l => rekey l.index) ∧
      ∃ n, final.RB n ∧ final.red = false := by
  let rekey := fun idx => if start ≤ idx && idx < free then idx + 1 else idx
  have rekeyStrict : ∀ {a b : Nat}, a < b → b ≠ free → rekey a < rekey b := by
    intro a b lt ne
    dsimp only [rekey]
    split <;> split <;> simp_all <;> omega
  have rekeyLe : ∀ x, x ≤ rekey x := by
    intro x
    dsimp only [rekey]
    split <;> omega
  induction rev generalizing suff t with
  | nil =>
    exact ⟨by simpa [rekey] using view, rb⟩
  | cons a tail ih =>
    let front := tail.reverse
    have ordSplit : (front ++ a :: suff).Pairwise (fun x y => x.index < y.index) := by
      simpa [front, List.reverse_cons, List.append_assoc] using ordered
    have pieces := List.pairwise_append.mp ordSplit
    have afterA := List.pairwise_cons.mp pieces.2.1
    have frontOrdered : (front.map Winlink.index).Pairwise (· < ·) :=
      List.pairwise_map.mpr pieces.1
    have suffOrdered : (suff.map (fun l => rekey l.index)).Pairwise (· < ·) := by
      rw [List.pairwise_map]
      exact afterA.2.imp_of_mem fun {_ y} _ hy lt =>
        rekeyStrict lt (noFree y (by simp [hy]))
    have tView : t.inorder = front.map Winlink.index ++ a.index :: suff.map (fun l => rekey l.index) := by
      simpa [front, List.reverse_cons, List.map_append, List.append_assoc, rekey] using view
    have tOrdered : t.inorder.Pairwise (· < ·) := by
      rw [tView, List.pairwise_append, List.pairwise_cons]
      refine ⟨frontOrdered, ⟨?_, suffOrdered⟩, ?_⟩
      · intro k hk
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hk
        exact Nat.lt_of_lt_of_le (afterA.1 y hy) (rekeyLe y.index)
      · intro k hk m hm
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hk
        rcases List.mem_cons.mp hm with rfl | rest
        · exact pieces.2.2 x hx a (by simp)
        · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp rest
          exact Nat.lt_of_lt_of_le (pieces.2.2 x hx y (List.mem_cons_of_mem _ hy)) (rekeyLe y.index)
    have step :
        let next := if rekey a.index == a.index then t else (t.erase a.index).insert (rekey a.index)
        next.inorder = front.map Winlink.index ++ (a :: suff).map (fun l => rekey l.index) ∧
          ∃ n, next.RB n ∧ next.red = false := by
      dsimp only
      by_cases same : (rekey a.index == a.index) = true
      · have eq := beq_iff_eq.mp same
        simp only [same, ite_true]
        exact ⟨by simpa [eq] using tView, rb⟩
      · simp only [same, Bool.false_eq_true, ite_false]
        have shifted : start ≤ a.index ∧ a.index < free ∧ rekey a.index = a.index + 1 := by
          have ne : rekey a.index ≠ a.index := fun h => same (beq_iff_eq.mpr h)
          dsimp only [rekey] at ne ⊢
          split at ne
          · rename_i cond
            obtain ⟨lo, hi⟩ := Bool.and_eq_true_iff.mp cond
            exact ⟨of_decide_eq_true lo, of_decide_eq_true hi, by simp [cond]⟩
          · exact (ne rfl).elim
        obtain ⟨n, tRb, _⟩ := rb
        obtain ⟨m, erasedRb, _⟩ := erase_rb tRb a.index
        have erasedInorder : (t.erase a.index).inorder =
            front.map Winlink.index ++ suff.map (fun l => rekey l.index) := by
          rw [(tree_inorder t a.index tOrdered).2, tView, List.filter_append, List.filter_cons]
          have leftKeep : (front.map Winlink.index).filter (· != a.index) = front.map Winlink.index := by
            apply List.filter_eq_self.mpr
            intro k hk
            obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hk
            have lt := pieces.2.2 x hx a (by simp)
            simp [Nat.ne_of_lt lt]
          have rightKeep : (suff.map (fun l => rekey l.index)).filter (· != a.index) =
              suff.map (fun l => rekey l.index) := by
            apply List.filter_eq_self.mpr
            intro k hk
            obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hk
            have lt := Nat.lt_of_lt_of_le (afterA.1 y hy) (rekeyLe y.index)
            simp [Nat.ne_of_gt lt]
          simp [leftKeep, rightKeep]
        have erasedOrdered : (t.erase a.index).inorder.Pairwise (· < ·) :=
          (tree_ordered t a.index tOrdered).2
        refine ⟨?_, insert_rb erasedRb (rekey a.index)⟩
        rw [(tree_inorder (t.erase a.index) (rekey a.index) erasedOrdered).1, erasedInorder]
        rw [insertKey_between]
        · simp
        · intro k hk
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hk
          have lt := pieces.2.2 x hx a (by simp)
          omega
        · intro k hk
          obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hk
          have lt := afterA.1 y hy
          have yNe := noFree y (by simp [hy])
          exact rekeyStrict lt yNe
    change ((a :: tail).foldl (fun tree l =>
      let key := rekey l.index
      if key == l.index then tree else (tree.erase l.index).insert key) t).inorder = _ ∧ _
    rw [List.foldl_cons]
    have applied := ih (a :: suff)
      (if rekey a.index == a.index then t else (t.erase a.index).insert (rekey a.index))
      ordSplit (by intro l hl; exact noFree l (by simpa [front, List.reverse_cons, List.append_assoc] using hl))
      step.1 step.2
    simpa [front, List.reverse_cons, List.append_assoc, rekey] using applied

theorem shiftedSession_treeOK {s : Session} {start free : Nat}
    (ordered : s.links.Pairwise (fun a b => a.index < b.index))
    (noFree : ∀ l ∈ s.links, l.index ≠ free) (ok : SessionTreeOK s) :
    let rekey := fun idx => if start ≤ idx && idx < free then idx + 1 else idx
    SessionTreeOK (Sessions.shiftedSession s rekey) := by
  obtain ⟨t, stored, view, rb⟩ := ok
  have live := liveWinlinkTree_stored stored view
  have folded := shuffledFold_spec start free s.links.reverse [] t
    (by simpa using ordered) (by simpa using noFree) (by simpa using view) rb
  let rekey := fun idx => if start ≤ idx && idx < free then idx + 1 else idx
  refine ⟨Sessions.shuffledTree s rekey, rfl, ?_, ?_⟩
  · have treeEq : Sessions.shuffledTree s rekey = s.links.reverse.foldl (fun tree l =>
        let key := rekey l.index
        if key == l.index then tree else (tree.erase l.index).insert key) t := by
      simp [Sessions.shuffledTree, live, rekey]
    rw [treeEq]
    simpa [Sessions.shiftedSession, List.map_map, Function.comp_def, rekey] using folded.1
  · have treeEq : Sessions.shuffledTree s rekey = s.links.reverse.foldl (fun tree l =>
        let key := rekey l.index
        if key == l.index then tree else (tree.erase l.index).insert key) t := by
      simp [Sessions.shuffledTree, live, rekey]
    rw [treeEq]
    exact folded.2

end Tmuxspec.Server.WinlinkTree
