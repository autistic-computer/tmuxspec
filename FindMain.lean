import Tmuxspec.Find.Exe

open Tmuxspec.Find.Exe

partial def loop (stdin stdout : IO.FS.Stream) (state : Build) : IO Unit := do
  let line ← stdin.getLine
  if line.isEmpty then return
  let (next, reply) := step state line
  stdout.putStrLn reply
  stdout.flush
  loop stdin stdout next

def main : IO Unit := do
  loop (← IO.getStdin) (← IO.getStdout) {}
