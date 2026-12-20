import Tmuxspec.Server.ExecDispositionBreakThm
import Tmuxspec.Server.ExecDispositionMoveThm
import Tmuxspec.Server.ExecDispositionTransferThm

namespace Tmuxspec.Server.Exec

open Groups

theorem windowDispositionStep_accepts_of_groupsOK {params : Params} {full : Full} {inv : Invocation}
    {cmd : Parse.Cmd} {raw : Step} (valid : Server.WellFormed full.state) (groups : GroupsOK full.state)
    (ran : windowDispositionStep params full inv cmd = some raw) :
    @decide _ (decideDispositionPublication full.state raw.state) = true := by
  have tag : windowDispositionCommand (Sessions.entryName cmd) = true := by
    cases recognized : windowDispositionCommand (Sessions.entryName cmd)
    · simp [windowDispositionStep, windowDispositionTarget, recognized, Bind.bind, Option.bind] at ran
    · rfl
  simp only [windowDispositionCommand, List.map_cons, List.map_nil, List.contains_iff_mem,
    List.mem_cons, List.not_mem_nil, or_false] at tag
  rcases tag with kill | unlink | move | killPane | breakPane | joinPane | movePane
  · exact windowDisposition_killOrUnlink_accepts valid groups (Or.inl kill) ran
  · exact windowDisposition_killOrUnlink_accepts valid groups (Or.inr unlink) ran
  · exact windowDisposition_moveWindow_accepts valid groups move ran
  · exact windowDisposition_killPane_accepts valid groups killPane ran
  · exact windowDisposition_breakPane_accepts valid groups breakPane ran
  · exact windowDisposition_joinOrMovePane_accepts valid groups (Or.inl joinPane) ran
  · exact windowDisposition_joinOrMovePane_accepts valid groups (Or.inr movePane) ran

theorem windowDispositionStep_publish_without_check {params : Params} {full : Full} {inv : Invocation}
    {cmd : Parse.Cmd} {raw : Step} (valid : Server.WellFormed full.state) (groups : GroupsOK full.state)
    (ran : windowDispositionStep params full inv cmd = some raw) :
    publishDisposition full raw = publishDisposition full raw false := by
  have accepts := windowDispositionStep_accepts_of_groupsOK valid groups ran
  cases status : raw.status <;>
    simp only [publishDisposition, status, accepts, ite_true, Bool.false_eq_true, ite_false]

end Tmuxspec.Server.Exec
