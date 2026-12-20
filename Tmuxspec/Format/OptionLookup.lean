import Tmuxspec.Format.Expand
import Tmuxspec.Options.Tree

namespace Tmuxspec.Format

open Tmuxspec.Parse (bytes)

def lookupScopeValue (values : List (Bytes × Value)) (key : Bytes) : Option Value :=
  match values.lookup key with
  | some value => some value
  | none =>
    match Tmuxspec.Options.options_parse key with
    | some (base, some _) =>
      if Tmuxspec.Options.isUser base then values.lookup base else none
    | _ => none

def userOptionArrayGiven (values : List (Bytes × Value)) : Given Unit where
  lookup _ _ locals key :=
    if let some value := locals.lookup key then .text value
    else (lookupScopeValue values key).getD .missing

def scopeTextEntries (values : List (Bytes × Value)) : Locals :=
  values.filterMap fun
    | (name, .text value) => some (name, value)
    | _ => none

def loopRowItem (callerId rowId : Nat) (kind : LoopKind) (current : Bool) (index : Nat)
    (userOptions : Locals) (values : List (Bytes × Value)) : LoopItem Nat :=
  match kind with
  | .options _ | .environment _ =>
    { scope := callerId, current, index, userOptions, entries := scopeTextEntries values }
  | _ =>
    { scope := rowId, current, index, userOptions }

theorem lookupScopeValue_userOptionArray_case :
    let values : List (Bytes × Value) :=
      [(bytes "@u_one", .text (bytes "1")), (bytes "session_name", .text (bytes "s0"))]
    let g := userOptionArrayGiven values
    expand g () {}
      (bytes "#{?@u_one[e],#{?00,a#,b,c#}d},#{?missing_var,x{y#},#[[fg=red,bg=blu[e]z}}") =
      .ok (bytes "c}d") ∧
    expand g () {} (bytes "#{@u_one[0]}|#{@u_one[999999999999]}|#{@u_one[]}|#{session_name[e]}") =
      .ok (bytes "1|||") := by
  decide +kernel

theorem loopRowItem_preserves_enclosing_scope_case :
    let callerValues : List (Bytes × Value) :=
      [ (bytes "pane_id", .text (bytes "%3"))
      , (bytes "window_flags", .text (bytes "*"))
      , (bytes "host", .text (bytes "box.example"))
      , (bytes "window_index", .text (bytes "7"))
      , (bytes "pane_index", .text (bytes "0"))
      , (bytes "session_name", .text (bytes "s0"))
      , (bytes "pane_title", .text (bytes "sh"))
      , (bytes "window_name", .text (bytes "a/b"))
      , (bytes "host_short", .text (bytes "box"))
      , (bytes "@u_one", .text (bytes "1")) ]
    let envRows : List (Nat × List (Bytes × Value)) :=
      [ (10, [(bytes "environ_name", .text (bytes "FMT_HIDDEN")), (bytes "environ_value", .text (bytes "h")),
              (bytes "environ_hidden", .text (bytes "1")), (bytes "environ_removed", .text (bytes "0"))])
      , (11, [(bytes "environ_name", .text (bytes "FMT_SESS")), (bytes "environ_value", .text (bytes "v")),
              (bytes "environ_hidden", .text (bytes "0")), (bytes "environ_removed", .text (bytes "0"))])
      , (12, [(bytes "environ_name", .text (bytes "FMT_SHADOW")), (bytes "environ_value", .text (bytes "s")),
              (bytes "environ_hidden", .text (bytes "0")), (bytes "environ_removed", .text (bytes "0"))]) ]
    let optRows : List (Nat × List (Bytes × Value)) :=
      [ (20, [(bytes "option_name", .text (bytes "@u_one")), (bytes "option_value", .text (bytes "1"))]) ]
    let g : Given Nat :=
      { lookup := fun id mode locals key =>
          if let some v := locals.lookup key then .text v
          else if id == 0 then
            if let some v := lookupScopeValue callerValues key then v
            else if mode == .ordinary && key == bytes "FMT_SESS" then .text (bytes "v")
            else .missing
          else .missing
        loopRows := fun id kind _ =>
          match kind with
          | .environment .session | .environment .global =>
            envRows.map fun (rid, vals) => loopRowItem id rid kind false 0 [] vals
          | .options .session =>
            optRows.map fun (rid, vals) => loopRowItem id rid kind false 0 [] vals
          | _ => []
        hasObject := fun id _ => id == 0 }
    expand g 0 {} (bytes "#{Vs:#{loop_index}:#{environ_name}=#W{eviron_vlaue};}") =
      .ok (bytes "0:FMT_HIDDEN=a/b{eviron_vlaue1:FMT_SESS=a/b{eviron_vlaue2:FMT_SHADOW=a/b{eviron_vlaue;}") ∧
    expand g 0 {} (bytes "#{Vg:#{?#{==:#{loop_index},0},#{environ_name}:#D/#F/#H/#I/#P/#S/#T/#W/#h/#{@u_one}/#{FMT_SESS},}}") =
      .ok (bytes "FMT_HIDDEN:%3/*/box.example/7/0/s0/sh/a/b/box/1/v") ∧
    expand g 0 {} (bytes "#{Os:#{option_name}=#D/#F/#H/#I/#P/#S/#T/#W/#h/#{FMT_SESS}}") =
      .ok (bytes "@u_one=%3/*/box.example/7/0/s0/sh/a/b/box/v") := by
  decide +kernel

end Tmuxspec.Format
