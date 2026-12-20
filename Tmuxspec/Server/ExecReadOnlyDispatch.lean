import Tmuxspec.Server.ExecReadOnlyThm
import Tmuxspec.Server.ExecThm

namespace Tmuxspec.Server.Exec

open Parse (bytes)

theorem options_readonly {params : Params} {full : Full} {inv : Invocation} {cmd : Parse.Cmd}
    (reads : isOptionShow (Sessions.entryName cmd) = true) :
    Preserves full (runOptions params full inv cmd) := by
  unfold runOptions
  split
  · exact preserves_diagnose _ _
  · simp only [reads, ite_true]
    intro result ran
    cases ran
    rfl

theorem environment_readonly {params : Params} {full : Full} {inv : Invocation} {cmd : Parse.Cmd}
    (name : Sessions.entryName cmd = bytes "show-environment") :
    Preserves full (runEnvironment params full inv cmd) := by
  unfold runEnvironment
  split
  · exact preserves_diagnose _ _
  · simp only [name, beq_self_eq_true, ite_true]
    intro result ran
    cases ran
    rfl

theorem buffers_readonly {params : Params} {full : Full} {inv : Invocation} {cmd : Parse.Cmd}
    (reads : isBufferReadOnly (Sessions.entryName cmd) = true) :
    Preserves full (runBuffer params full inv cmd) := by
  unfold runBuffer
  split
  · exact preserves_diagnose _ _
  · split
    · intro result ran
      cases ran
    · split
      · intro result ran
        cases ran
      · simp only [reads, ite_true]
        intro result ran
        cases ran
        rfl

theorem clients_readonly {params : Params} {full : Full} {inv : Invocation} {cmd : Parse.Cmd}
    (reads : isClientReadOnly (Sessions.entryName cmd) = true) :
    Preserves full (runClients params full inv cmd) := by
  unfold runClients
  split
  · intro result ran
    cases ran
  · dsimp only
    split
    · intro result ran
      cases ran
    · split <;> intro result ran <;> try simp only [reads, ite_true] at ran
      all_goals cases ran <;> rfl

theorem families_readonly {params : Params} {full : Full} {inv : Invocation} {cmd : Parse.Cmd}
    (read : isFamilyReadOnly cmd = true) (check : Bool) :
    Preserves full (runFamily params full inv cmd check) := by
  unfold runFamily
  split
  · intro result ran
    cases ran
  · split
    · intro result ran
      cases ran
    · intro result ran
      cases ran
    · simp only [read, ite_true]
      split <;> intro result ran <;> cases ran <;> rfl

theorem keys_readonly {params : Params} {full : Full} {inv : Invocation} {cmd : Parse.Cmd}
    (read : isKeyReadOnly (Sessions.entryName cmd) = true) :
    Preserves full (runKeys params full inv cmd) := by
  have name : Sessions.entryName cmd = bytes "list-keys" := beq_iff_eq.mp read
  have frame (reply : Keys.Reply) : finishKeys params full cmd reply = full := by
    simp [finishKeys, name, bytes_beq, bytes_eq_iff]
  have send : Keys.isSend (Sessions.entryName cmd) = false := by rw [name]; decide +kernel
  unfold runKeys
  split
  · exact preserves_diagnose _ _
  · split
    · intro _ ran; cases ran
    · simp only [frame, send, Bool.false_eq_true, ite_false]
      split
      · intro _ ran; cases ran
      · intro _ ran; cases ran; rfl
      · split <;> intro _ ran <;> cases ran <;> rfl

def routes (params : Params) (full : Full) (inv : Invocation) (cmd : Parse.Cmd) (check : Bool) : Outcome :=
  let name := Sessions.entryName cmd
  if isOptions name then runOptions params full inv cmd
  else if isEnvironment name then runEnvironment params full inv cmd
  else if isBuffer name then runBuffer params full inv cmd
  else if isClientCommand name then runClients params full inv cmd
  else if isKeys name then runKeys params full inv cmd
  else match windowDispositionStep params full inv cmd with
    | some raw => publishDisposition full raw check
    | none => match checkedPaneStep params full inv cmd with
      | some raw => if check then runJson full raw else publishJson full raw
      | none => runFamily params full inv cmd check

theorem family_routing {params : Params} {full : Full} {inv : Invocation} {cmd : Parse.Cmd}
    (read : isFamilyReadOnly cmd = true) (check : Bool) :
    routes params full inv cmd check = runFamily params full inv cmd check := by
  rcases family_read_names read with key | key | key | key | key | ⟨key, _⟩
  all_goals
    have noJson : checkedPaneStep params full inv cmd = none := by
      simp [checkedPaneStep, floatingStep, read, jsonLayout, key, bytes_eq_iff]
    simp [routes, key, noJson, isOptions, isOptionShow, isEnvironment, isBuffer, isClientCommand,
      isKeys, Keys.isSend, windowDispositionStep, windowDispositionTarget, windowDispositionCommand,
      bytes_beq, bytes_eq_iff]

theorem option_read_routing {params : Params} {full : Full} {inv : Invocation} {cmd : Parse.Cmd}
    (read : isOptionShow (Sessions.entryName cmd) = true) (check : Bool) :
    routes params full inv cmd check = runOptions params full inv cmd := by
  simp [routes, isOptions, read]

theorem environment_read_routing {params : Params} {full : Full} {inv : Invocation} {cmd : Parse.Cmd}
    (name : Sessions.entryName cmd = bytes "show-environment") (check : Bool) :
    routes params full inv cmd check = runEnvironment params full inv cmd := by
  simp [routes, name, isOptions, isOptionShow, isEnvironment, bytes_beq, bytes_eq_iff]

theorem buffer_read_routing {params : Params} {full : Full} {inv : Invocation} {cmd : Parse.Cmd}
    (read : isBufferReadOnly (Sessions.entryName cmd) = true) (check : Bool) :
    routes params full inv cmd check = runBuffer params full inv cmd := by
  have names : Sessions.entryName cmd ∈ (["show-buffer", "list-buffers", "save-buffer"].map bytes) :=
    List.contains_iff_mem.mp read
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at names
  rcases names with name | name | name
  all_goals simp [routes, name, isOptions, isOptionShow, isEnvironment, isBuffer, bytes_beq, bytes_eq_iff]

theorem client_read_routing {params : Params} {full : Full} {inv : Invocation} {cmd : Parse.Cmd}
    (read : isClientReadOnly (Sessions.entryName cmd) = true) (check : Bool) :
    routes params full inv cmd check = runClients params full inv cmd := by
  have names : Sessions.entryName cmd ∈ (["list-clients", "list-commands", "show-messages", "start-server"].map bytes) :=
    List.contains_iff_mem.mp read
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at names
  rcases names with name | name | name | name
  all_goals simp [routes, name, isOptions, isOptionShow, isEnvironment, isBuffer, isClientCommand, bytes_beq, bytes_eq_iff]

theorem unchecked_command_readonly {params : Params} {full : Full} {inv : Invocation}
    {cmd : Parse.Cmd} (read : isReadOnly cmd = true) (check : Bool := false) :
    Preserves full (executeCommand params full inv cmd check) := by
  have notNew : (Sessions.entryName cmd == bytes "new-session") = false := by
    cases cmp : (Sessions.entryName cmd == bytes "new-session") with
    | false => rfl
    | true =>
      have name := beq_iff_eq.mp cmp
      simp [isReadOnly, isFamilyReadOnly, name, isOptionShow, isBufferReadOnly,
        isClientReadOnly, isKeyReadOnly, bytes_beq, bytes_eq_iff] at read
  have notMaintenance : Maintenance.handled (Sessions.entryName cmd) = false := by
    simp only [isReadOnly, Bool.or_eq_true_iff, beq_iff_eq] at read
    rcases read with (((((family | option) | buffer) | client) | key) | environment)
    · rcases family_read_names family with name | name | name | name | name | ⟨name, _⟩ <;>
        rw [name] <;> decide +kernel
    · simp only [isOptionShow, List.map_cons, List.map_nil, List.contains_iff_mem,
        List.mem_cons, List.not_mem_nil, or_false] at option
      rcases option with name | name | name <;> rw [name] <;> decide +kernel
    · simp only [isBufferReadOnly, List.map_cons, List.map_nil, List.contains_iff_mem,
        List.mem_cons, List.not_mem_nil, or_false] at buffer
      rcases buffer with name | name | name <;> rw [name] <;> decide +kernel
    · simp only [isClientReadOnly, List.map_cons, List.map_nil, List.contains_iff_mem,
        List.mem_cons, List.not_mem_nil, or_false] at client
      rcases client with name | name | name | name <;> rw [name] <;> decide +kernel
    · rw [beq_iff_eq.mp key]; decide +kernel
    · rw [environment]; decide +kernel
  have classified : Preserves full (routes params full inv cmd check) := by
    simp only [isReadOnly, Bool.or_eq_true_iff, beq_iff_eq] at read
    rcases read with (((((family | option) | buffer) | client) | key) | environment)
    · rw [family_routing family check]
      exact families_readonly family check
    · rw [option_read_routing option check]
      exact options_readonly option
    · rw [buffer_read_routing buffer check]
      exact buffers_readonly buffer
    · rw [client_read_routing client check]
      exact clients_readonly client
    · have name : Sessions.entryName cmd = bytes "list-keys" := beq_iff_eq.mp key
      have chosen : routes params full inv cmd check = runKeys params full inv cmd := by
        simp [routes, name, isOptions, isOptionShow, isEnvironment, isBuffer, isClientCommand,
          isKeys, bytes_beq, bytes_eq_iff]
      rw [chosen]
      exact keys_readonly key
    · rw [environment_read_routing environment check]
      exact environment_readonly environment
  cases row : coverageFor (Sessions.entryName cmd) with
  | none => simp only [executeCommand, row]; intro result ran; cases ran
  | some kind =>
    cases kind with
    | outside reason => simp only [executeCommand, row]; intro result ran; cases ran
    | modelled | partly _ =>
      cases display : Sessions.entryName cmd == bytes "display-message" with
      | true =>
        simpa only [executeCommand, row, notMaintenance, display, Bool.false_eq_true, ite_false,
          ite_true] using (show Preserves full (runDisplayMessage params full inv cmd) from
            fun _ ran => runDisplayMessage_frame ran)
      | false =>
        cases disposition : windowDispositionStep params full inv cmd <;>
          cases chosen : checkedPaneStep params full inv cmd <;>
          simpa only [executeCommand, row, routes, routesToClients, disposition, chosen,
            notNew, notMaintenance, display, Bool.false_eq_true, ite_false, Bool.false_and,
            Bool.or_false, Bool.not_false, Bool.true_and] using classified

theorem preserveFull_redundant {full : Full} {out : Outcome} (framed : Preserves full out) :
    preserveFull full out = out := by
  cases out with
  | outside _ | rejected _ => rfl
  | step result =>
    have same := framed result rfl
    change Outcome.step { result with full := full } = Outcome.step result
    cases result
    cases same
    rfl

theorem execute_eq_preserved (params : Params) (full : Full) (inv : Invocation)
    (cmd : Parse.Cmd) (check : Bool) :
    execute params full inv cmd check =
      if isReadOnly cmd then preserveFull full (executeCommand params full inv cmd check)
      else if settles cmd then settle params full inv cmd (executeCommand params full inv cmd check)
      else executeCommand params full inv cmd check := by
  split
  · rename_i read
    rw [execute_of_not_settles (settles_of_readOnly read)]
    exact (preserveFull_redundant (unchecked_command_readonly read check)).symm
  · rfl

theorem dispatchUnchecked_readonly {params : Params} {full : Full} {inv : Invocation}
    {argv : List Bytes} {cmd : Parse.Cmd} (parsed : prepare full argv = .ok cmd)
    (read : isReadOnly cmd = true) : Preserves full (dispatchUnchecked params full inv argv) := by
  simpa only [dispatchUnchecked, dispatchCandidate, parsed, execute_of_not_settles (settles_of_readOnly read)] using
    unchecked_command_readonly (params := params) (full := full) (inv := inv) read

theorem dispatch_readonly {params : Params} {full : Full} {inv : Invocation}
    {argv : List Bytes} {cmd : Parse.Cmd} (parsed : prepare full argv = .ok cmd)
    (read : isReadOnly cmd = true) : Preserves full (dispatch params full inv argv) := by
  simpa only [dispatch, dispatchCandidate, parsed, execute_of_not_settles (settles_of_readOnly read)] using
    preserves_validate (unchecked_command_readonly (params := params) (full := full) (inv := inv) read true)

end Tmuxspec.Server.Exec
