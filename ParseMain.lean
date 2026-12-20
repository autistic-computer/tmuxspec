import Tmuxspec.Parse.Exe

open Tmuxspec.Parse.Exe

partial def loop [Tmuxspec.Parse.Utf8Locale] (stdin stdout : IO.FS.Stream) (session : Session) : IO Unit := do
  let line ← stdin.getLine
  if line.isEmpty then return
  let (next, reply) := step session line
  match reply with
  | .ok text =>
    stdout.putStrLn text
    stdout.flush
    loop stdin stdout next
  | .error message => throw (IO.userError message)

def main : IO Unit := do
  letI : Tmuxspec.Parse.Utf8Locale := if System.Platform.isOSX then .darwin else .glibc
  loop (← IO.getStdin) (← IO.getStdout) {}
