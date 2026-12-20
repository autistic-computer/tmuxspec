import Tmuxspec.Server.BuffersExe

open Tmuxspec.Server.Buffers.Exe

partial def loop (stdin stdout : IO.FS.Stream) (state : Session) : IO Unit := do
  let line ← stdin.getLine
  if line.isEmpty then return
  let (next, reply) := step state line
  stdout.putStrLn reply
  stdout.flush
  loop stdin stdout next

def main : IO Unit := do
  loop (← IO.getStdin) (← IO.getStdout) {}
