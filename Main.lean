import Tmuxspec.Layout.Exe

open Tmuxspec.Layout.Exe

def readProtocolLine (stdin : IO.FS.Stream) : IO (Option ByteArray) := do
  let mut data := ByteArray.empty
  repeat
    let next ← stdin.read 1
    if next.isEmpty then return if data.isEmpty then none else some data
    if next[0]! == 10 then return some data
    data := data.push next[0]!

partial def loop (stdin stdout : IO.FS.Stream) (state : State) : IO Unit := do
  let some raw ← readProtocolLine stdin | return
  let (next, reply) := step state raw
  match reply with
  | .silent => pure ()
  | .output data =>
    stdout.write data
    stdout.flush
  | .bad message => throw (IO.userError message)
  loop stdin stdout next

def main : IO Unit := do
  loop (← IO.getStdin) (← IO.getStdout) initial
