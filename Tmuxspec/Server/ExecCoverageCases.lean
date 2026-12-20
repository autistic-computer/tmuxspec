import Tmuxspec.Server.ExecCoverageFirstCases

namespace Tmuxspec.Server.Exec

open Parse (bytes)

namespace CoverageScenes

def scenes3 : List Scene := [
  ⟨"rename-session", .single, ["work"], none⟩,
  ⟨"rename-window", .single, ["work"], none⟩,
  ⟨"resize-pane", .split, ["-L", "1"], none⟩,
  ⟨"resize-window", .single, ["-x", "100"], none⟩,
  ⟨"respawn-pane", .single, ["-k", "-E", "-t", "%0"], none⟩,
  ⟨"respawn-window", .split, ["-k", "-E", "-t", "@0"], none⟩,
  ⟨"rotate-window", .split, [], none⟩,
  ⟨"run-shell", .clients, ["-C", "display-message -p yes"], some 0⟩,
  ⟨"save-buffer", .buffered, ["-b", "sample", "/fixture"], none⟩,
  ⟨"select-layout", .split, ["even-horizontal"], none⟩,
  ⟨"select-pane", .split, ["-t", "%0"], none⟩,
  ⟨"select-window", .pair, ["-t", "main:0"], none⟩,
  ⟨"send-keys", .single, ["-t", "%0", "Enter"], none⟩,
  ⟨"send-prefix", .single, [], none⟩,
  ⟨"server-access", .empty, ["-l"], none⟩,
  ⟨"set-buffer", .empty, ["data"], none⟩,
  ⟨"set-environment", .empty, ["-g", "COVERAGE", "yes"], none⟩,
  ⟨"set-hook", .empty, ["-gu", "after-rename-session"], none⟩,
  ⟨"set-option", .empty, ["-g", "@coverage", "yes"], none⟩,
  ⟨"set-window-option", .single, ["@coverage", "yes"], none⟩,
  ⟨"show-buffer", .buffered, ["-b", "sample"], none⟩]

def scenes4 : List Scene := [
  ⟨"show-environment", .empty, ["-g"], none⟩,
  ⟨"show-hooks", .empty, ["-g"], none⟩,
  ⟨"show-messages", .clients, ["-T"], some 0⟩,
  ⟨"show-options", .empty, ["-g", "default-shell"], none⟩,
  ⟨"show-prompt-history", .empty, ["-T", "command"], none⟩,
  ⟨"show-window-options", .empty, ["-g"], none⟩,
  ⟨"source-file", .clients, ["/fixture"], some 0⟩,
  ⟨"split-window", .single, ["-h", "-E"], none⟩,
  ⟨"start-server", .empty, [], none⟩,
  ⟨"suspend-client", .empty, ["-t", "missing"], none⟩,
  ⟨"swap-pane", .split, ["-s", "%0", "-t", "%1"], none⟩,
  ⟨"swap-window", .pair, ["-s", "main:0", "-t", "main:1"], none⟩,
  ⟨"switch-client", .clients, ["-t", "other"], some 0⟩,
  ⟨"unbind-key", .empty, ["-n", "x"], none⟩,
  ⟨"unlink-window", .pair, ["-k", "-t", "main:0"], none⟩,
  ⟨"wait-for", .clients, ["ready"], some 0⟩]

def scenes : List Scene := scenes1 ++ scenes2 ++ scenes3 ++ scenes4

theorem scene_names : scenes.map Scene.name =
    (coverage.filter (fun row => row.2.supports)).map Prod.fst := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem scenes_checked : scenes.all Scene.witnesses = true := by
  have third : scenes3.all Scene.witnesses = true := by
    rw [Scene.witnesses_checked]
    decide +kernel
  have fourth : scenes4.all Scene.witnesses = true := by
    rw [Scene.witnesses_checked]
    decide +kernel
  simp only [scenes, List.all_append, scenes1_checked, scenes2_checked, third, fourth, Bool.and_self]

theorem checked_scene (row : String × Coverage) (member : row ∈ coverage)
    (supported : row.2.supports = true) :
    ∃ scene ∈ scenes, scene.name = row.1 ∧
      Reachable params scene.start.full ∧ scene.witnesses = true := by
  have named : row.1 ∈ scenes.map Scene.name := by
    rw [scene_names]
    exact List.mem_map_of_mem (List.mem_filter.mpr ⟨member, supported⟩)
  obtain ⟨scene, inList, named⟩ := List.mem_map.mp named
  exact ⟨scene, inList, named, scene.start.reachable, List.all_eq_true.mp scenes_checked _ inList⟩

theorem checked_queue_scene (row : String × Coverage) (member : row ∈ coverage)
    (supported : row.2.supports = true) (queuedRow : isQueueCoverage row.1 = true) :
    ∃ scene ∈ scenes, ∃ client q, scene.name = row.1 ∧ Reachable params scene.start.full ∧
      scene.parses = true ∧ scene.client = some client ∧ scene.start.full.state.clients[client]?.isSome = true ∧
      (runArgv params queueInputs (queued scene.start.full) scene.client scene.argv = .done q ∨
        runArgv params queueInputs (queued scene.start.full) scene.client scene.argv = .blocked q) ∧
      (queueReply q (some client)).status = .ok ∧ scene.queueEffect client q = true ∧
      scene.QueueEffect client q := by
  obtain ⟨scene, inList, named, reachable, checked⟩ := checked_scene row member supported
  unfold Scene.witnesses at checked
  have routed : isQueueCoverage scene.name = true := named.symm ▸ queuedRow
  simp only [routed, ite_true, Bool.and_eq_true] at checked
  obtain ⟨client, q, live, existsClient, ran, ok, effect⟩ := Scene.queuedStep_effect checked.2
  exact ⟨scene, inList, client, q, named, reachable, checked.1, live, existsClient, ran, ok, effect,
    Scene.queueEffect_spec effect⟩

theorem Scene.dispatch_step {scene : Scene} (checked : scene.witnesses = true)
    (direct : isQueueCoverage scene.name = false) :
    ∃ cmd result, prepare scene.start.full scene.argv = .ok cmd ∧
      Sessions.entryName cmd = bytes scene.name ∧
      dispatch params scene.start.full scene.inv scene.argv = .step result := by
  unfold Scene.witnesses at checked
  simp only [direct, Bool.false_eq_true, ite_false, Bool.and_eq_true] at checked
  unfold Scene.parses at checked
  cases parsed : prepare scene.start.full scene.argv with
  | error diagnostic => simp [parsed] at checked
  | ok cmd =>
    have named : Sessions.entryName cmd = bytes scene.name := by
      simpa only [parsed, beq_iff_eq] using checked.1
    have after := checked.2
    unfold Scene.routed at after
    split at after
    · next result ran => exact ⟨cmd, result, rfl, named, ran⟩
    all_goals contradiction

end CoverageScenes

end Tmuxspec.Server.Exec
