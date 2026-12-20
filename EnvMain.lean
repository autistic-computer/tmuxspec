import Tmuxspec.Server.EnvExe

open Tmuxspec.Server.Env.Exe
open Tmuxspec.Server.Env (Store)

partial def loop (stdin stdout : IO.FS.Stream) (state : Store) : IO Unit := do
  let line ← stdin.getLine
  if line.isEmpty then return
  let (next, reply) := step state line
  stdout.putStrLn reply
  stdout.flush
  loop stdin stdout next

def main : IO Unit := do
  loop (← IO.getStdin) (← IO.getStdout) {}
