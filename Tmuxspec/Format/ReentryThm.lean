import Tmuxspec.Format.Expand

namespace Tmuxspec.Format

open Tmuxspec.Parse (bytes)

def scratchFixture : Given Nat where
  sortScratchEnabled := true
  lookup id _ locals name :=
    if let some value := locals.lookup name then .text value
    else if name == bytes "session_id" then .text (decimal id)
    else if name == bytes "session_name" then .text (([97, 98, 99] : Bytes).drop id |>.take 1)
    else .missing
  loopRows _ kind sort :=
    if kind != .sessions then [] else
      let rows := [({scope := 0, current := true} : LoopItem Nat), {scope := 1}, {scope := 2}]
      if sort.reversed then rows.reverse else rows

def scratchWindowFixture : Given Nat where
  sortScratchEnabled := true
  lookup index _ locals name :=
    if let some value := locals.lookup name then .text value
    else if name == bytes "session_id" then .text [48]
    else if name == bytes "window_index" then .text (decimal index)
    else .missing
  loopRows _ kind sort :=
    if kind != .windows then [] else
      let rows : List (LoopItem Nat) := [{scope := 0, index := 0, current := true},
        {scope := 2, index := 2}, {scope := 3, index := 3}]
      if sort.reversed then rows.reverse else rows
  hasObject _ _ := true

example : expand scratchFixture 0 {} (bytes "#{Sn:#S(#{Snr:#S})}") =
    .ok (bytes "a(cba)b(cba)a(cba)") := by decide +kernel

example : expand scratchWindowFixture 0 {} (bytes "#{W:#I(#{Wir:#I})}") =
    .ok (bytes "0(320)2(320)0(320)") := by decide +kernel

example : expand scratchWindowFixture 0 {} (bytes
    "#{W:<#I[#{prev_window_index}/#{next_window_index}](#{Wir:#I})>,<#I*[#{prev_window_index}/#{next_window_index}](#{Wir:#I})>}") =
    .ok (bytes "<0*[/2](320)><2[3/0](320)><0*[2/](320)>") := by decide +kernel

example : ((writeRows .windows [{scope := 7}] [(.windows,
    (#[{scope := 0}, {scope := 2}, {scope := 3}] : Array (LoopItem Nat)))]).lookup .windows).map
    (fun rows => rows.map (·.scope)) = some #[7, 2, 3] := by decide +kernel

def rebasedWindowFixture : Given Nat where
  sortScratchEnabled := true
  lookup scope _ locals name :=
    if let some value := locals.lookup name then .text value
    else
      let owner := if scope == 4 || scope == 5 then 1 else 0
      if name == bytes "session_id" then .text (decimal owner)
      else if name == bytes "session_name" then .text (if owner == 0 then [97] else [98])
      else if name == bytes "window_index" then
        .text (decimal (if scope == 4 then 0 else if scope == 6 then 5 else scope))
      else .missing
  loopRows scope kind _ :=
    match kind with
    | .sessions => [{scope := 0}, {scope := 4}]
    | .windows =>
      if scope == 4 || scope == 5 then [{scope := 4, index := 0}, {scope := 5, index := 5}]
      else [{scope := 0, index := 0}, {scope := 2, index := 2}, {scope := 3, index := 3}]
    | _ => []
  hasObject _ _ := true
  loopRebase kind caller row :=
    if kind == .windows && caller == 0 && row == 5 then some 6 else none

example : expand rebasedWindowFixture 0 {} (bytes "#{W:#S.#I(#{Sn:#S[#{W:#I}]})}") =
    .ok (bytes "a.0(a[023]b[05])a.5(a[023]b[05])a.3(a[023]b[05])") := by decide +kernel

end Tmuxspec.Format
