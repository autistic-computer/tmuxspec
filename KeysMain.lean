import Tmuxspec.Server.KeysExe

open Tmuxspec.Server.Keys.Exe

partial def loop (stdin stdout : IO.FS.Stream) (session : Session) : IO Unit := do
  let line ← stdin.getLine
  if line.isEmpty then return
  let (next, reply) := step session line
  for (repetitions, chunk) in reply do
    for _ in [:repetitions] do
      stdout.putStr chunk
  stdout.flush
  loop stdin stdout next

def main : IO Unit := do
  match boot with
  | .ok session => loop (← IO.getStdin) (← IO.getStdout) session
  | .error message => throw (IO.userError message)
