import Tmuxspec.Server.AccessReplay

def main : List String → IO Unit
  | [] => Tmuxspec.Server.Access.Replay.main
  | ["--model", accounts] => Tmuxspec.Server.Access.Replay.printModel accounts
  | _ => throw (IO.userError "expected no arguments or --model with account data")
