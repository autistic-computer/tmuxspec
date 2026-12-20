import Tmuxspec.Server.GroupsThm

namespace Tmuxspec.Server.Groups

open Sessions
open Events (LinkTree)

def entries : LinkTree → List Winlink
  | .empty => []
  | .node _ left link right => entries left ++ link :: entries right

@[simp] theorem paint_entries (tree : LinkTree) (color : Bool) :
    entries (tree.paint color) = entries tree := by
  cases tree <;> rfl

@[simp] theorem appendRight_entries (tree : LinkTree) (link : Winlink) :
    entries (tree.appendRight link) = entries tree ++ [link] := by
  induction tree with
  | empty => rfl
  | node color left root right _ ih =>
    unfold Events.LinkTree.appendRight
    split
    · split <;> simp_all [entries, List.append_assoc]
    · simpa [entries, List.append_assoc] using congrArg (fun rest => entries left ++ root :: rest) ih

@[simp] theorem restoreLeftBlack_entries (color : Bool) (left : LinkTree)
    (root : Winlink) (right : LinkTree) :
    entries (Events.LinkTree.restoreLeftBlack color left root right).2 =
      entries left ++ root :: entries right := by
  unfold Events.LinkTree.restoreLeftBlack
  split <;> simp [entries, List.append_assoc]

@[simp] theorem restoreRightBlack_entries (color : Bool) (left : LinkTree)
    (root : Winlink) (right : LinkTree) :
    entries (Events.LinkTree.restoreRightBlack color left root right).2 =
      entries left ++ root :: entries right := by
  unfold Events.LinkTree.restoreRightBlack
  split <;> simp [entries, List.append_assoc]

@[simp] theorem restoreLeft_entries (color : Bool) (left : LinkTree)
    (root : Winlink) (right : LinkTree) :
    entries (Events.LinkTree.restoreLeft color left root right).2 =
      entries left ++ root :: entries right := by
  unfold Events.LinkTree.restoreLeft
  split <;> simp [entries, List.append_assoc]

@[simp] theorem restoreRight_entries (color : Bool) (left : LinkTree)
    (root : Winlink) (right : LinkTree) :
    entries (Events.LinkTree.restoreRight color left root right).2 =
      entries left ++ root :: entries right := by
  unfold Events.LinkTree.restoreRight
  split <;> simp [entries, List.append_assoc]

theorem pullMinimum_entries (tree : LinkTree) :
    match tree.pullMinimum with
    | none => entries tree = []
    | some (link, _, rest) => entries tree = link :: entries rest := by
  induction tree with
  | empty => rfl
  | node color left root right ih _ =>
    cases left with
    | empty => cases color <;> simp [Events.LinkTree.pullMinimum, entries]
    | node lc a l b =>
      cases eq : (LinkTree.node lc a l b).pullMinimum with
      | none =>
        have absurd : entries (LinkTree.node lc a l b) = [] := by simpa [eq] using ih
        simp [entries] at absurd
      | some result =>
        obtain ⟨minimum, deficit, rest⟩ := result
        simp only [eq] at ih
        have carried := congrArg (fun before => before ++ root :: entries right) ih
        cases deficit <;>
          simpa [Events.LinkTree.pullMinimum, eq, bind, Option.bind, entries, pure,
            List.append_assoc] using carried

theorem takeRoot_entries (tree : LinkTree) :
    match tree.takeRoot with
    | none => entries tree = []
    | some (link, rest) => (entries tree).Perm (link :: entries rest) := by
  cases tree with
  | empty => rfl
  | node color left root right =>
    cases left with
    | empty =>
      simp [Events.LinkTree.takeRoot, entries]
    | node lc a l b =>
      have step := pullMinimum_entries right
      cases eq : right.pullMinimum with
      | none =>
        simp only [eq] at step
        simpa [Events.LinkTree.takeRoot, eq, entries, step] using
          (List.perm_append_comm (l₁ := entries (.node lc a l b)) (l₂ := [root]))
      | some result =>
        obtain ⟨next, deficit, rest⟩ := result
        simp only [eq] at step
        cases deficit <;>
          simpa [Events.LinkTree.takeRoot, eq, entries, step, List.append_assoc] using
          (List.perm_middle (a := root) (l₁ := entries a ++ l :: entries b)
            (l₂ := next :: entries rest))

theorem roots_perm (tree : LinkTree) (fuel : Nat) (enough : (entries tree).length ≤ fuel) :
    (tree.roots fuel).Perm (entries tree) := by
  induction fuel generalizing tree with
  | zero =>
    have empty : entries tree = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero enough)
    simp [Events.LinkTree.roots, empty]
  | succ remaining ih =>
    have taken := takeRoot_entries tree
    cases h : tree.takeRoot with
    | none => simp [Events.LinkTree.roots, h, show entries tree = [] by simpa [h] using taken]
    | some pair =>
      obtain ⟨link, rest⟩ := pair
      simp only [h] at taken
      have length := taken.length_eq
      have bound : (entries rest).length ≤ remaining := by simp at length; omega
      simp only [Events.LinkTree.roots, h]
      exact ((ih rest bound).cons link).trans taken.symm

theorem ascendingWinlinkOrder_perm (links : List Winlink) :
    (Events.ascendingWinlinkOrder links).Perm links := by
  have kept (tree : LinkTree) (links : List Winlink) :
      entries (links.foldl (fun t l => (t.appendRight l).paint false) tree) =
        entries tree ++ links := by
    induction links generalizing tree with
    | nil => simp
    | cons l more ih =>
      simp [ih, List.append_assoc]
  unfold Events.ascendingWinlinkOrder
  have eq := kept LinkTree.empty links
  change _ = [] ++ links at eq
  simp only [List.nil_append] at eq
  have length : (entries (links.foldl (fun t l => (t.appendRight l).paint false) LinkTree.empty)).length ≤
      links.length := by rw [eq]; exact Nat.le_refl _
  simpa only [eq] using roots_perm _ links.length length

theorem drainLinks_open {st : State} {sid : Nat} {kept : List Winlink} {pin : Option Nat}
    {orphans : List Nat} (links : List Winlink) (wf : OpenWF st orphans) :
    OpenWF (drainLinks st sid kept pin links).1
      (orphans.filter (fun w => pin == some w || !(links.any (·.window == w)))) := by
  induction links generalizing st orphans with
  | nil =>
    apply wf.mono
    intro w hw
    exact List.mem_filter.mpr ⟨hw, by simp⟩
  | cons l later ih =>
    let nextPin := if later.any (·.window == l.window) then some l.window else pin
    let released := (releaseWindow st l.window nextPin).1
    have next := releaseWindow_open (wid := l.window) (pin := nextPin) wf
    have out := ih (st := released) next
    apply out.mono
    intro w hw
    obtain ⟨ho, allowed⟩ := List.mem_filter.mp hw
    apply List.mem_filter.mpr
    refine ⟨?_, ?_⟩
    · split at ho
      · exact ho
      · exact (List.mem_filter.mp ho).1
    · by_cases pinned : pin = some w
      · simp [pinned]
      · have absent : later.any (·.window == w) = false := by
          simpa [pinned] using allowed
        have ne : l.window ≠ w := by
          intro eq
          subst w
          simp [nextPin, absent, pinned] at ho
        simp [ne, absent, pinned]

theorem drainLinks_sessions (st : State) (sid : Nat) (kept : List Winlink) (pin : Option Nat)
    (links : List Winlink) : (drainLinks st sid kept pin links).1.sessions = st.sessions := by
  induction links generalizing st with
  | nil => rfl
  | cons l more ih =>
    simp only [drainLinks, ih, releaseWindow_sessions]

end Tmuxspec.Server.Groups
