import Tmuxspec.Find.Target
import Tmuxspec.Find.Geometry
import Tmuxspec.Find.Fnmatch

namespace Tmuxspec.Find

def given : Given where
  fnmatch := fnmatch
  position := position
  neighbor := neighbor

def resolveTarget (srv : Server) (ctx : Context) (target : Option Bytes) (type : FindType)
    (flags : Flags) : Outcome :=
  resolve given srv ctx target type flags

end Tmuxspec.Find
