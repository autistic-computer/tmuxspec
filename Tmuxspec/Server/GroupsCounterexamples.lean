import Tmuxspec.Server.GroupsFixtures

namespace Tmuxspec.Server.Groups

open Sessions
open Parse (bytes)

def isSynchronized (st : State) : Bool :=
  st.sessions.all fun a =>
    st.sessions.all fun b =>
      !(a.group.isSome && a.group == b.group) || a.links == b.links

theorem isSynchronized_false_not_synchronized {st : State}
    (h : isSynchronized st = false) : ¬ Synchronized st := by
  intro sync
  have notAll : ¬ (∀ a ∈ st.sessions, ∀ b ∈ st.sessions,
      (!(a.group.isSome && a.group == b.group) || a.links == b.links) = true) := by
    intro allTrue
    have hTrue : isSynchronized st = true := by
      unfold isSynchronized
      exact List.all_eq_true.mpr fun a ha => List.all_eq_true.mpr fun b hb => allTrue a ha b hb
    rw [hTrue] at h
    cases h
  apply notAll
  intro a ha b hb
  by_cases grp : (a.group.isSome && a.group == b.group) = true
  · obtain ⟨named, same⟩ := Bool.and_eq_true_iff.mp grp
    have eq := sync a ha b hb named (beq_iff_eq.mp same)
    simp [eq]
  · have grpF : (a.group.isSome && a.group == b.group) = false := Bool.eq_false_iff.mpr grp
    simp [grpF]

def afterScene (scene : Replay.Case) : State :=
  let st := scene.setup.foldl (fun st argv => (Replay.execute st argv).state) Replay.initial
  (Replay.execute st scene.argv).state

def afterForkFailNewWindowK : State :=
  let st := Replay.setup7.foldl (fun st argv => (Replay.execute st argv).state) Replay.initial
  let gFail : Given := { Replay.given with panePid := fun _ => 0 }
  match Parse.parseCmd Parse.table 0 0 (["new-window", "-dk", "-t", "a:2"].map (Parse.Value.text ∘ bytes)) with
  | .ok cmd =>
    let step := (rawWithGroups gFail st {} cmd).getD (outside st "unsupported")
    (commandBoundary st cmd step).state
  | .error _ => st

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem scene61_check : Replay.scene61.check = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem move_window_r_desynchronizes : ¬ Synchronized (afterScene Replay.scene46) :=
  isSynchronized_false_not_synchronized (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem move_window_b_same_group_desynchronizes : ¬ Synchronized (afterScene Replay.scene24) :=
  isSynchronized_false_not_synchronized (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem new_session_t_collision_desynchronizes : ¬ Synchronized (afterScene Replay.scene8) :=
  isSynchronized_false_not_synchronized (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem kill_window_diff_base_index_desynchronizes : ¬ Synchronized (afterScene Replay.scene37) :=
  isSynchronized_false_not_synchronized (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem move_window_implicit_renumber_desynchronizes : ¬ Synchronized (afterScene Replay.scene61) :=
  isSynchronized_false_not_synchronized (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem new_window_k_fork_fail_desynchronizes : ¬ Synchronized afterForkFailNewWindowK :=
  isSynchronized_false_not_synchronized (by decide +kernel)

end Tmuxspec.Server.Groups
