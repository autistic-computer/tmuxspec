import Tmuxspec.Layout.Floating
import Tmuxspec.Parse.Types

namespace Tmuxspec.Server

open Tmuxspec.Parse (Bytes bytes)

def charsBytes (cs : List Char) : Bytes :=
  cs.flatMap String.utf8EncodeChar

private theorem toByteArray_loop (l : List UInt8) (acc : ByteArray) :
    (List.toByteArray.loop l acc).data.toList = acc.data.toList ++ l := by
  induction l generalizing acc with
  | nil => simp [List.toByteArray.loop]
  | cons b rest ih =>
    simp only [List.toByteArray.loop, ih]
    rw [ByteArray.data_push, Array.toList_push, List.append_assoc, List.singleton_append]

theorem charsBytes_eq_bytes_ofList (cs : List Char) :
    charsBytes cs = bytes (String.ofList cs) := by
  simp only [charsBytes, bytes, String.toUTF8, String.toByteArray_ofList, List.utf8Encode,
    List.toByteArray, toByteArray_loop, ByteArray.empty, ByteArray.emptyWithCapacity]
  rfl

def layoutV1Bytes (c : Cell) : Bytes :=
  charsBytes (LayoutV1.printChars c)

theorem layoutV1Bytes_eq (c : Cell) :
    layoutV1Bytes c = bytes (LayoutV1.print c) :=
  charsBytes_eq_bytes_ofList (LayoutV1.printChars c)

def layoutV2Bytes (l : Layout) (f : Focus) (paneBaseIndex : Nat) : Option Bytes :=
  (LayoutV2.printChars l f paneBaseIndex).map charsBytes

theorem layoutV2Bytes_eq (l : Layout) (f : Focus) (paneBaseIndex : Nat) :
    layoutV2Bytes l f paneBaseIndex = (printV2 l f paneBaseIndex).map bytes := by
  unfold layoutV2Bytes printV2
  cases LayoutV2.printChars l f paneBaseIndex with
  | none => rfl
  | some cs => exact congrArg some (charsBytes_eq_bytes_ofList cs)

theorem layoutV2Bytes_getD_eq (l : Layout) (f : Focus) (paneBaseIndex : Nat) :
    (layoutV2Bytes l f paneBaseIndex).getD [] = bytes ((printV2 l f paneBaseIndex).getD "") := by
  rw [layoutV2Bytes_eq]
  cases printV2 l f paneBaseIndex with
  | none => exact charsBytes_eq_bytes_ofList []
  | some s => rfl

def floatingV1Bytes (t : Floating.Tree) : Bytes :=
  t.tiles.elim (bytes "0000,") layoutV1Bytes

theorem floatingV1Bytes_eq (t : Floating.Tree) :
    floatingV1Bytes t = bytes t.printV1 := by
  unfold floatingV1Bytes Floating.Tree.printV1
  cases t.tiles with
  | none => rfl
  | some c => exact layoutV1Bytes_eq c

def floatingV2Bytes (t : Floating.Tree) (ids zOrder : List Nat) (focus : Focus) (base : Nat) :
    Option Bytes :=
  (t.render ids (zOrder.filter t.isFloat) focus base).map fun body =>
    charsBytes ("\"V\":2,\"L\":".toList ++ body ++ ['}'] |>.cons '{')

theorem floatingV2Bytes_eq (t : Floating.Tree) (ids zOrder : List Nat) (focus : Focus) (base : Nat) :
    floatingV2Bytes t ids zOrder focus base = (t.printV2 ids zOrder focus base).map bytes := by
  unfold floatingV2Bytes Floating.Tree.printV2
  cases t.render ids (zOrder.filter t.isFloat) focus base with
  | none => rfl
  | some body =>
    exact congrArg some (charsBytes_eq_bytes_ofList ("\"V\":2,\"L\":".toList ++ body ++ ['}'] |>.cons '{'))

end Tmuxspec.Server
