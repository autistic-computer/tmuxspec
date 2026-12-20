import Tmuxspec.Layout.Str
import Tmuxspec.Layout.Wf

namespace Tmuxspec

open Cell

namespace Cell

inductive LeavesPositive : Cell → Prop where
  | pane {id sx sy : Nat} : 1 ≤ sx → 1 ≤ sy → LeavesPositive (.pane id sx sy)
  | node {d : Dir} {sx sy : Nat} {cs : List Cell} : (∀ c ∈ cs, LeavesPositive c) → LeavesPositive (.node d sx sy cs)

theorem leavesPositive_pane_iff {id sx sy : Nat} :
    LeavesPositive (.pane id sx sy) ↔ 1 ≤ sx ∧ 1 ≤ sy := by
  constructor
  · intro h
    cases h with | pane w h => exact ⟨w, h⟩
  · rintro ⟨w, h⟩
    exact .pane w h

theorem leavesPositive_node_iff {d : Dir} {sx sy : Nat} {cs : List Cell} :
    LeavesPositive (.node d sx sy cs) ↔ ∀ c ∈ cs, LeavesPositive c := by
  constructor
  · intro h
    cases h with | node all => exact all
  · exact .node

end Cell

namespace LayoutV1

private theorem readHeader_positive {input rest : List Char} {sx sy : Nat}
    (h : readHeader input = some (sx, sy, rest)) : 1 ≤ sx ∧ 1 ≤ sy := by
  unfold readHeader at h
  simp only [bind, Option.bind] at h
  split at h
  · contradiction
  · dsimp only at h
    split at h
    · contradiction
    · dsimp only at h
      split at h
      · contradiction
      · dsimp only at h
        split at h
        · contradiction
        · dsimp only at h
          split at h
          · rename_i bounds
            cases h
            exact ⟨bounds.1, bounds.2.2.1⟩
          · contradiction

private theorem readChildren_positive {read : List Char → Option (Cell × List Char)}
    (positive : ∀ {input c rest}, read input = some (c, rest) → c.LeavesPositive)
    {close : Char} {budget : Nat} {input rest : List Char} {cs : List Cell}
    (h : readChildren read close budget input = some (cs, rest)) :
    ∀ c ∈ cs, c.LeavesPositive := by
  induction budget generalizing input rest cs with
  | zero => contradiction
  | succ budget ih =>
    simp only [readChildren, bind, Option.bind] at h
    split at h
    · contradiction
    · rename_i result parsed
      obtain ⟨child, tail⟩ := result
      have head := positive parsed
      simp only at h
      split at h
      · split at h
        · contradiction
        · rename_i result more
          obtain ⟨children, remaining⟩ := result
          cases h
          intro c mem
          rcases List.mem_cons.mp mem with rfl | mem
          · exact head
          · exact ih more c mem
      · split at h
        · cases h
          simpa using head
        · contradiction
      · contradiction

theorem readCell_positive {depth : Nat} {input rest : List Char} {c : Cell}
    (h : readCell depth input = some (c, rest)) : c.LeavesPositive := by
  induction depth generalizing input rest c with
  | zero => contradiction
  | succ depth ih =>
    simp only [readCell, bind, Option.bind] at h
    split at h
    · contradiction
    · rename_i result header
      obtain ⟨sx, sy, tail⟩ := result
      have ⟨width, height⟩ := readHeader_positive header
      simp only at h
      split at h
      · split at h
        · contradiction
        · rename_i result children
          obtain ⟨cs, remaining⟩ := result
          cases h
          exact .node (readChildren_positive (fun read => ih read) children)
      · split at h
        · contradiction
        · rename_i result children
          obtain ⟨cs, remaining⟩ := result
          cases h
          exact .node (readChildren_positive (fun read => ih read) children)
      · cases h; exact .pane width height
      · cases h; exact .pane width height
      · cases h; exact .pane width height
      · cases h; exact .pane width height
      · contradiction

theorem construct_positive {input : List Char} {c : Cell}
    (h : construct input = some c) : c.LeavesPositive := by
  simp only [construct, bind, Option.bind] at h
  split at h
  · contradiction
  · dsimp only at h
    split at h
    · contradiction
    · rename_i result parsed
      obtain ⟨root, rest⟩ := result
      dsimp only at h
      split at h
      · cases h
        exact readCell_positive parsed
      · contradiction

mutual
inductive Fits : Nat → Nat → Nat → Cell → Prop where
  | pane {depth x y id sx sy} :
    sx ≤ maximum → sy ≤ maximum → x ≤ maximum → y ≤ maximum →
    Fits (depth + 1) x y (.pane id sx sy)
  | node {depth x y d sx sy cs} :
    sx ≤ maximum → sy ≤ maximum → x ≤ maximum → y ≤ maximum →
    FitsList depth d x y cs →
    Fits (depth + 1) x y (.node d sx sy cs)
inductive FitsList : Nat → Dir → Nat → Nat → List Cell → Prop where
  | nil : FitsList depth d x y []
  | cons : Fits depth x y c →
      FitsList depth d (stepX d x c) (stepY d y c) cs →
      FitsList depth d x y (c :: cs)
end

theorem digits_all (n : Nat) : ∀ ch ∈ Nat.toDigits 10 n, ch.isDigit = true :=
  fun _ h => Nat.isDigit_of_mem_toDigits (by decide) (by decide) h

theorem digits_drop (n : Nat) (rest : List Char) :
    (Nat.toDigits 10 n ++ rest).dropWhile Char.isDigit = rest.dropWhile Char.isDigit :=
  List.dropWhile_append_of_pos (digits_all n)

theorem number_printed (n : Nat) (long : Bool) (ch : Char) (rest : List Char)
    (hn : n ≤ maximum) (hch : ch.isDigit = false) :
    readNumber long (Nat.toDigits 10 n ++ ch :: rest) = some (n, ch :: rest) := by
  have hlen : (Nat.toDigits 10 n).length ≤ 5 := by
    apply (Nat.length_toDigits_le_iff (by decide) (by decide)).2
    unfold maximum at hn
    omega
  have hnonempty : (Nat.toDigits 10 n).isEmpty = false := by
    simp [Nat.toDigits_ne_nil]
  simp [readNumber, List.takeWhile_append_of_pos (digits_all n), digits_drop, hch,
    hnonempty, List.take_of_length_le hlen, Nat.not_lt.mpr hlen]

theorem field_printed (n : Nat) (ch : Char) (rest : List Char)
    (hn : n ≤ maximum) (hch : ch.isDigit = false) :
    readField ch (Nat.toDigits 10 n ++ ch :: rest) = some (n, rest) := by
  simp [readField, number_printed n false ch rest hn hch]

theorem header_printed (sx sy x y : Nat) (ch : Char) (rest : List Char)
    (hsx : 1 ≤ sx) (hsy : 1 ≤ sy)
    (hxw : sx ≤ maximum) (hyw : sy ≤ maximum) (hx : x ≤ maximum) (hy : y ≤ maximum)
    (hch : ch.isDigit = false) :
    readHeader (layoutHeader sx sy x y ++ ch :: rest) =
      some (sx, sy, skipPaneId (ch :: rest)) := by
  simp only [layoutHeader, List.append_assoc, List.cons_append]
  simp [readHeader, field_printed sx 'x' _ hxw (by decide),
    field_printed sy ',' _ hyw (by decide), field_printed x ',' _ hx (by decide),
    number_printed y true ch rest hy hch, hsx, hsy, hxw, hyw, hx, hy]

inductive Boundary : List Char → Prop where
  | endOfInput : Boundary []
  | comma (rest : List Char) : Boundary (',' :: rest)
  | rightBrace (rest : List Char) : Boundary ('}' :: rest)
  | rightBracket (rest : List Char) : Boundary (']' :: rest)

theorem skip_printed_id (id : Nat) {rest : List Char} (h : Boundary rest) :
    skipPaneId (',' :: (Nat.toDigits 10 id ++ rest)) = rest := by
  cases h with
  | endOfInput =>
    have hd : (Nat.toDigits 10 id).dropWhile Char.isDigit = [] := by
      simpa using digits_drop id []
    simp [skipPaneId, hd]
  | comma rest => simp [skipPaneId, digits_drop]
  | rightBrace rest => simp [skipPaneId, digits_drop]
  | rightBracket rest => simp [skipPaneId, digits_drop]

theorem read_printed_pane {depth id sx sy x y : Nat} {rest : List Char}
    (hs : 1 ≤ sx) (ht : 1 ≤ sy) (hxw : sx ≤ maximum) (hyw : sy ≤ maximum)
    (hx : x ≤ maximum) (hy : y ≤ maximum) (hrest : Boundary rest) :
    readCell (depth + 1) ((pane id sx sy).dumpChars x y ++ rest) =
      some (pane 0 sx sy, rest) := by
  simp only [dumpChars, List.append_assoc, List.cons_append, readCell]
  rw [header_printed _ _ _ _ ',' _ hs ht hxw hyw hx hy (by decide), skip_printed_id _ hrest]
  cases hrest <;> rfl

theorem printed_nonempty (c : Cell) (x y : Nat) :
    0 < (c.dumpChars x y).length := by
  cases c <;> simp [dumpChars, layoutHeader] <;> omega

theorem printed_children_length (d : Dir) (x y : Nat) (cs : List Cell) :
    cs.length ≤ (dumpCharsList d x y cs).length := by
  induction cs generalizing x y with
  | nil => simp
  | cons c cs ih =>
    have hc := printed_nonempty c x y
    have hcs := ih (stepX d x c) (stepY d y c)
    simp only [dumpCharsList, List.length_cons, List.length_append]
    omega

theorem read_printed_children (depth : Nat) (d : Dir) (cs : List Cell)
    (cells : ∀ c ∈ cs, ∀ x y rest, Fits depth x y c → Boundary rest →
      readCell depth (c.dumpChars x y ++ rest) = some (c.mapIds (fun _ => 0), rest))
    (x y : Nat) (hfits : FitsList depth d x y cs) (hne : cs ≠ [])
    (rest : List Char) (budget : Nat) (hbudget : cs.length ≤ budget) :
    readChildren (readCell depth) (layoutClose d) budget
        (dumpCharsList d x y cs ++ layoutClose d :: rest) =
      some (mapIdsList (fun _ => 0) cs, rest) := by
  induction cs generalizing x y budget with
  | nil => contradiction
  | cons c cs ih =>
    cases hfits with
    | cons hc hcs =>
      cases budget with
      | zero => simp at hbudget
      | succ budget =>
        have hr := cells c (by simp) x y
        cases cs with
        | nil =>
          have hb : Boundary (layoutClose d :: rest) := by cases d <;> constructor
          simp [dumpCharsList, readChildren, hr _ hc hb, mapIdsList]
          cases d <;> rfl
        | cons c' cs =>
          have hi := ih (fun q hq => cells q (by simp [hq])) (stepX d x c) (stepY d y c)
            hcs (by simp) budget (by simpa using hbudget)
          let tail := dumpCharsList d (stepX d x c) (stepY d y c) (c' :: cs) ++ layoutClose d :: rest
          have hin : dumpCharsList d x y (c :: c' :: cs) ++ layoutClose d :: rest =
              c.dumpChars x y ++ ',' :: tail := by
            simp [tail, dumpCharsList, List.append_assoc]
          rw [hin, readChildren, hr _ hc (.comma tail)]
          change (readChildren (readCell depth) (layoutClose d) budget tail).bind
            (fun (cs, rest) => some (c.mapIds (fun _ => 0) :: cs, rest)) = _
          simp [tail, hi, mapIdsList]

theorem wf_sizes {c : Cell} (h : WF c) : 1 ≤ c.sx ∧ 1 ≤ c.sy := by
  induction c using Cell.induct with
  | hp id sx sy => exact wf_pane_iff.mp h
  | hn d sx sy cs ih =>
    obtain ⟨hlen, hall, hspan⟩ := wf_node_iff.mp h
    cases cs with
    | nil => simp at hlen
    | cons c cs =>
      have hc := hall c (by simp)
      have hpos := ih c (by simp) hc.1
      cases d <;> simp [Cell.sz, Cell.sx, Cell.sy, pick, Dir.flip] at * <;> omega

theorem read_printed_cell (c : Cell) (h : WF c) (depth x y : Nat)
    (hf : Fits depth x y c) (rest : List Char) (hr : Boundary rest) :
    readCell depth (c.dumpChars x y ++ rest) = some (c.mapIds (fun _ => 0), rest) := by
  induction c using Cell.induct generalizing depth x y rest with
  | hp id sx sy =>
    obtain ⟨hs, ht⟩ := wf_pane_iff.mp h
    cases hf with
    | pane hxw hyw hx hy => exact read_printed_pane hs ht hxw hyw hx hy hr
  | hn d sx sy cs ih =>
    obtain ⟨hs, ht⟩ := wf_sizes h
    obtain ⟨hlen, hall, _⟩ := wf_node_iff.mp h
    cases hf with
    | node hxw hyw hx hy hcs =>
      rename_i depth
      let tail := dumpCharsList d x y cs ++ layoutClose d :: rest
      have hne : cs ≠ [] := by intro he; simp [he] at hlen
      have hbudget : cs.length ≤ tail.length := by
        have hl := printed_children_length d x y cs
        simp only [tail, List.length_append, List.length_cons]
        omega
      have hchildren := read_printed_children depth d cs
        (fun c hc x y rest fit bound => ih c hc (hall c hc).1 depth x y fit rest bound)
        x y hcs hne rest tail.length hbudget
      have hopen : (layoutOpen d).isDigit = false := by cases d <;> decide
      have hin : (node d sx sy cs).dumpChars x y ++ rest =
          layoutHeader sx sy x y ++ layoutOpen d :: tail := by
        simp [dumpChars, tail, List.append_assoc]
      rw [hin, readCell, header_printed sx sy x y _ tail hs ht hxw hyw hx hy hopen]
      cases d <;> simp [layoutOpen, layoutClose, skipPaneId, tail] at hchildren ⊢ <;>
        simp [hchildren, mapIds]

theorem digitChar_not_space {n : Nat} (h : n < 16) :
    isCWhitespace n.digitChar = false := by
  have hc : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem frameBody_frame (body : List Char) :
    frameBody ((frame body).dropWhile isCWhitespace) = some body := by
  have hs : (checksum body).toNat < 65536 := (checksum body).toFin.isLt
  simp only [frame, checksumChars, List.cons_append, List.nil_append]
  rw [List.dropWhile_cons, digitChar_not_space (by omega)]
  simp [frameBody, checksumChars]

theorem mapIds_size (f : Nat → Nat) (c : Cell) (d : Dir) :
    (c.mapIds f).sz d = c.sz d := by cases c <;> rfl

theorem mapIds_members (f : Nat → Nat) (cs : List Cell) :
    mapIdsList f cs = cs.map (mapIds f) := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [mapIdsList, ih]

theorem mapIds_span (f : Nat → Nat) (cs : List Cell) (d : Dir) :
    span d (mapIdsList f cs) = span d cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [mapIdsList, mapIds_size, ih]

theorem wf_mapIds {c : Cell} (h : WF c) (f : Nat → Nat) : WF (c.mapIds f) := by
  induction c using Cell.induct with
  | hp id sx sy => exact WF.pane (wf_pane_iff.mp h).1 (wf_pane_iff.mp h).2
  | hn d sx sy cs ih =>
    obtain ⟨hlen, hall, hspan⟩ := wf_node_iff.mp h
    apply wf_node_iff.mpr
    refine ⟨by simpa [mapIds_members] using hlen, ?_, by rwa [mapIds_span]⟩
    intro c hc
    obtain ⟨old, hold, rfl⟩ := List.mem_map.mp (by rwa [mapIds_members] at hc)
    exact ⟨ih old hold (hall old hold).1, by simpa [mapIds_size] using (hall old hold).2⟩

theorem removeEmpty_wf {c : Cell} (h : WF c) : removeEmpty c = some c := by
  induction c using Cell.induct with
  | hp id sx sy => rfl
  | hn d sx sy cs ih =>
    obtain ⟨hlen, hall, hspan⟩ := wf_node_iff.mp h
    have heq : removeEmptyList cs = cs := by
      clear h hlen hspan
      induction cs with
      | nil => rfl
      | cons c cs hcs =>
        simp [removeEmptyList, ih c (by simp) (hall c (by simp)).1,
          hcs (fun x hx => ih x (by simp [hx])) (fun x hx => hall x (by simp [hx]))]
    cases cs with
    | nil => simp at hlen
    | cons c cs => simp [removeEmpty, heq]

theorem compat_wf {c : Cell} (h : WF c) : c.layoutCompat = some c := by
  induction c using Cell.induct with
  | hp id sx sy => rfl
  | hn d sx sy cs ih =>
    obtain ⟨hlen, hall, hspan⟩ := wf_node_iff.mp h
    have heq : layoutCompatList cs = cs := by
      clear h hlen hspan
      induction cs with
      | nil => rfl
      | cons c cs hcs =>
        simp [layoutCompatList, ih c (by simp) (hall c (by simp)).1,
          hcs (fun x hx => ih x (by simp [hx])) (fun x hx => hall x (by simp [hx]))]
    cases cs with
    | nil => simp at hlen
    | cons c cs =>
      cases cs with
      | nil => simp at hlen
      | cons q qs => simp [layoutCompat, heq]

theorem repair_wf {c : Cell} (h : WF c) : repairRoot c = c := by
  cases c with
  | pane id sx sy => rfl
  | node d sx sy cs =>
    obtain ⟨hlen, hall, hspan⟩ := wf_node_iff.mp h
    have hne : cs ≠ [] := by intro he; simp [he] at hlen
    let last := cs.getLast hne
    have hl := (hall last (List.getLast_mem hne)).2
    have hc : lastCross d cs = pick d.flip sx sy + 1 := by
      simp [lastCross, List.getLast?_eq_some_getLast hne, hl, last]
    simp only [repairRoot, hspan, hc]
    cases d <;> simp [pick, Dir.flip]

theorem checked_wf {c : Cell} (h : WF c) : layoutCheck c = true := by
  induction c using Cell.induct with
  | hp id sx sy => rfl
  | hn d sx sy cs ih =>
    obtain ⟨hlen, hall, hspan⟩ := wf_node_iff.mp h
    have hlist : layoutCheckList d (pick d.flip sx sy) cs = true := by
      clear h hlen hspan
      induction cs with
      | nil => rfl
      | cons c cs hcs =>
        have hc := hall c (by simp)
        simp [layoutCheckList, hc.2, ih c (by simp) hc.1,
          hcs (fun x hx => ih x (by simp [hx])) (fun x hx => hall x (by simp [hx]))]
    simp [layoutCheck, hlist, hspan]

theorem validate_wf {c : Cell} (h : WF c) : validate c = some c := by
  simp [validate, removeEmpty_wf h, repair_wf h, checked_wf h]

theorem construct_printChars {c : Cell} (h : WF c) (hf : Fits (maxDepth + 1) 0 0 c) :
    construct (printChars c) = some (c.mapIds (fun _ => 0)) := by
  have hr := read_printed_cell c h (maxDepth + 1) 0 0 hf [] .endOfInput
  simp [printChars, compat_wf h, construct, frameBody_frame, List.append_nil] at hr ⊢
  simp [hr]

theorem parse_printChars {c : Cell} (h : WF c) (hf : Fits (maxDepth + 1) 0 0 c) :
    parseChars (printChars c) = some (c.mapIds (fun _ => 0)) := by
  simp [parseChars, construct_printChars h hf, validate_wf (wf_mapIds h _)]

theorem parse_print {c : Cell} (h : WF c) (hf : Fits (maxDepth + 1) 0 0 c) :
    parse (print c) = some (c.mapIds (fun _ => 0)) := by
  simpa [parse, print] using parse_printChars h hf

end LayoutV1

end Tmuxspec
