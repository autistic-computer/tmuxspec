import Tmuxspec.Server.SessionsSpawn
import Tmuxspec.Server.EnvThm

namespace Tmuxspec.Server.Groups

open Sessions
open Parse (bytes)

theorem lookup_of_mem_nodup {α β : Type} [BEq α] [LawfulBEq α]
    {rows : List (α × β)} {k : α} {v : β}
    (unique : (rows.map Prod.fst).Nodup) (mem : (k, v) ∈ rows) :
    rows.lookup k = some v := by
  induction rows with
  | nil => simp at mem
  | cons head tail ih =>
    rcases head with ⟨a, b⟩
    obtain ⟨notMem, tailNodup⟩ := List.nodup_cons.mp unique
    rcases List.mem_cons.mp mem with eq | rest
    · cases eq
      simp
    · have ne : k ≠ a := fun same =>
        notMem (same ▸ List.mem_map.mpr ⟨(k, v), rest, rfl⟩)
      have beqFalse : (k == a) = false := beq_false_of_ne ne
      simpa [List.lookup, beqFalse] using ih tailNodup rest

theorem mem_of_lookup_eq_some {α β : Type} [BEq α] [LawfulBEq α]
    {rows : List (α × β)} {k : α} {v : β} (hit : rows.lookup k = some v) :
    (k, v) ∈ rows := by
  induction rows with
  | nil => simp at hit
  | cons head tail ih =>
    rcases head with ⟨a, b⟩
    simp only [List.lookup] at hit
    by_cases eq : (k == a) = true
    · simp only [eq, Option.some.injEq] at hit
      have ka : k = a := beq_iff_eq.mp eq
      subst ka; subst hit
      exact List.mem_cons_self
    · simp only [eq] at hit
      exact List.mem_cons_of_mem _ (ih hit)

theorem lookup_none_of_absent {α β : Type} [BEq α] [LawfulBEq α]
    {rows : List (α × β)} {k : α} (absent : ∀ v, (k, v) ∉ rows) :
    rows.lookup k = none := by
  induction rows with
  | nil => rfl
  | cons head tail ih =>
    rcases head with ⟨a, b⟩
    have ne : k ≠ a := fun same => absent b (same ▸ List.mem_cons_self ..)
    have beqFalse : (k == a) = false := beq_false_of_ne ne
    simpa [List.lookup, beqFalse] using ih (fun v hv => absent v (List.mem_cons_of_mem _ hv))

theorem cString_data_inj {a b : Env.CStringBytes} (eq : a.data = b.data) : a = b :=
  Env.CStringBytes.eq_of_data eq

theorem takeWhile_mem {α : Type} {p : α → Bool} {xs : List α} {x : α}
    (h : x ∈ xs.takeWhile p) : x ∈ xs := by
  induction xs with
  | nil => simp at h
  | cons a rest ih =>
    by_cases pa : p a = true
    · simp only [List.takeWhile_cons, pa, ite_true] at h
      rcases List.mem_cons.mp h with rfl | mem
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (ih mem)
    · simp [pa] at h

theorem cString_ofBytes_id {data : Bytes} (noNul : 0 ∉ data) :
    (Env.CStringBytes.ofBytes data).data = data := by
  have keep : ∀ bs : Bytes, 0 ∉ bs → Parse.Lex.cString bs = bs := by
    intro bs h
    induction bs with
    | nil => rfl
    | cons b rest ih =>
      have bNe : b ≠ 0 := fun eq => h (eq ▸ List.mem_cons_self ..)
      have tailNo : 0 ∉ rest := fun mem => h (List.mem_cons_of_mem _ mem)
      simpa [Parse.Lex.cString, bNe] using ih tailNo
  exact keep data noNul

theorem takeWhile_append_eq {name value : Bytes} (noEq : 61 ∉ name) :
    (name ++ 61 :: value).takeWhile (· != 61) = name := by
  induction name with
  | nil => rfl
  | cons b rest ih =>
    have bNe : b ≠ 61 := fun eq => noEq (eq ▸ List.mem_cons_self ..)
    have tailNo : 61 ∉ rest := fun mem => noEq (List.mem_cons_of_mem _ mem)
    simp [bNe, ih tailNo]

theorem environ_put_sets (env : Env.Environment) (name value : Bytes)
    (noNulName : 0 ∉ name) (noEqName : 61 ∉ name) (noNulVal : 0 ∉ value) (hidden : Bool := false) :
    Env.environ_find (Env.environ_put env (Env.CStringBytes.ofBytes (name ++ 61 :: value)) hidden)
      (Env.CStringBytes.ofBytes name) =
      some ⟨some (Env.CStringBytes.ofBytes value), hidden⟩ := by
  have noNulAll : 0 ∉ name ++ 61 :: value := by
    intro h
    rcases List.mem_append.mp h with h1 | h2
    · exact noNulName h1
    · rcases List.mem_cons.mp h2 with eq | h3
      · cases eq
      · exact noNulVal h3
  have raw : (Env.CStringBytes.ofBytes (name ++ 61 :: value)).data = name ++ 61 :: value :=
    cString_ofBytes_id noNulAll
  unfold Env.environ_put
  rw [raw]
  dsimp only
  rw [takeWhile_append_eq noEqName, List.drop_left]
  exact Env.set_find env (Env.CStringBytes.ofBytes name) (Env.CStringBytes.ofBytes value) hidden

theorem environ_put_other (env : Env.Environment) (assignment : Bytes) (other : Env.CStringBytes)
    (hidden : Bool := false)
    (different : (Env.CStringBytes.ofBytes assignment).data.takeWhile (· != 61) ≠ other.data) :
    Env.environ_find (Env.environ_put env (Env.CStringBytes.ofBytes assignment) hidden) other =
      Env.environ_find env other := by
  unfold Env.environ_put
  dsimp only
  split
  · rfl
  · apply Env.set_find_other
    intro eq
    apply different
    have noNul : 0 ∉ (Env.CStringBytes.ofBytes assignment).data.takeWhile (· != 61) := by
      intro h
      exact (Env.CStringBytes.ofBytes assignment).noNul (takeWhile_mem h)
    rw [← cString_ofBytes_id noNul]
    exact congrArg Env.CStringBytes.data eq

theorem foldl_environ_put_other (env : Env.Environment) (values : List Bytes)
    (other : Env.CStringBytes)
    (absent : ∀ v ∈ values, (Env.CStringBytes.ofBytes v).data.takeWhile (· != 61) ≠ other.data) :
    Env.environ_find (values.foldl (fun e v => Env.environ_put e (Env.CStringBytes.ofBytes v)) env) other =
      Env.environ_find env other := by
  induction values generalizing env with
  | nil => rfl
  | cons v rest ih =>
    rw [List.foldl_cons]
    rw [ih _ (fun x hx => absent x (List.mem_cons_of_mem _ hx))]
    exact environ_put_other env v other false (absent v (List.mem_cons_self ..))

theorem foldl_environ_put_last (env : Env.Environment) (before after : List Bytes)
    (name value : Bytes) (noNulName : 0 ∉ name) (noEqName : 61 ∉ name) (noNulVal : 0 ∉ value)
    (noLater : ∀ v ∈ after, (Env.CStringBytes.ofBytes v).data.takeWhile (· != 61) ≠ name) :
    Env.environ_find ((before ++ (name ++ 61 :: value) :: after).foldl
      (fun e v => Env.environ_put e (Env.CStringBytes.ofBytes v)) env)
      (Env.CStringBytes.ofBytes name) =
      some ⟨some (Env.CStringBytes.ofBytes value), false⟩ := by
  rw [List.foldl_append, List.foldl_cons]
  rw [foldl_environ_put_other _ after (Env.CStringBytes.ofBytes name) (by
    intro v hv
    rw [cString_ofBytes_id noNulName]
    exact noLater v hv)]
  exact environ_put_sets _ name value noNulName noEqName noNulVal false

theorem env_toList_lookup (env : Env.Environment) (key : Env.CStringBytes) :
    (env.toList.map fun (k, v) => (k.data, v.value.map (·.data), v.hidden)).lookup key.data =
      (Env.environ_find env key).map fun v => (v.value.map (·.data), v.hidden) := by
  have unique : ((env.toList.map fun (k, v) => (k.data, v.value.map (·.data), v.hidden)).map Prod.fst).Nodup := by
    rw [List.map_map]
    have keyEq : (Prod.fst ∘ fun p : Env.CStringBytes × Env.EnvEntry => (p.1.data, p.2.value.map (·.data), p.2.hidden)) =
        Env.CStringBytes.data ∘ Prod.fst := rfl
    rw [keyEq, ← List.map_map]
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    exact (List.nodup_iff_pairwise_ne.mp (by simpa using env.nodup_keys)).imp fun ne eq =>
      ne (cString_data_inj eq)
  cases found : Env.environ_find env key with
  | some entry =>
    have mem : (key, entry) ∈ env.toList := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr found
    have mapped : (key.data, entry.value.map (·.data), entry.hidden) ∈
        env.toList.map fun (k, v) => (k.data, v.value.map (·.data), v.hidden) :=
      List.mem_map.mpr ⟨(key, entry), mem, rfl⟩
    exact lookup_of_mem_nodup unique mapped
  | none =>
    apply lookup_none_of_absent
    intro val hm
    obtain ⟨⟨k, e⟩, mem, eq⟩ := List.mem_map.mp hm
    have sameKey : k = key := cString_data_inj (congrArg Prod.fst eq)
    subst sameKey
    have hit : Env.environ_find env k = some e := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp mem
    rw [found] at hit
    contradiction

theorem newSessionEnvironment_flag_E (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (skip : has cmd 'E' = true) :
    newSessionEnvironment g st inv cmd =
      (environmentAssignments ∅ cmd).toList.map fun (k, v) => (k.data, v.value.map (·.data), v.hidden) := by
  simp [newSessionEnvironment, skip]

theorem newSessionEnvironment_e_precedence (g : Given) (st : State) (inv : Invocation)
    (cmd : Parse.Cmd) (before after : List Bytes) (name value : Bytes)
    (noNulName : 0 ∉ name) (noEqName : 61 ∉ name) (noNulVal : 0 ∉ value)
    (flags : ((flagUse cmd 'e').map (·.values)).getD [] = before ++ (name ++ 61 :: value) :: after)
    (noLater : ∀ v ∈ after, (Env.CStringBytes.ofBytes v).data.takeWhile (· != 61) ≠ name) :
    (newSessionEnvironment g st inv cmd).lookup name = some (some value, false) := by
  unfold newSessionEnvironment
  dsimp only
  rw [← cString_ofBytes_id noNulName, env_toList_lookup]
  unfold environmentAssignments
  rw [flags, foldl_environ_put_last _ before after name value noNulName noEqName noNulVal noLater]
  simp [cString_ofBytes_id noNulVal]

theorem newSessionEnvironment_update_when_no_e (g : Given) (st : State) (inv : Invocation)
    (cmd : Parse.Cmd) (key : Env.CStringBytes)
    (notE : has cmd 'E' = false)
    (noOverride : ∀ v ∈ ((flagUse cmd 'e').map (·.values)).getD [],
      (Env.CStringBytes.ofBytes v).data.takeWhile (· != 61) ≠ key.data) :
    let patterns :=
      (Options.options_get g.catalog st.options .globalSession (bytes "update-environment")).toList.flatMap
        fun (_, entry) => (Options.options_array_items entry).filterMap fun (_, value) =>
          match value with
          | .string pattern => some (Env.CStringBytes.ofBytes pattern)
          | _ => none
    let updated := (callerEnvironment st inv).elim ∅ (fun source => Env.environ_update patterns Find.fnmatch source ∅)
    (newSessionEnvironment g st inv cmd).lookup key.data =
      (Env.environ_find updated key).map fun v => (v.value.map (·.data), v.hidden) := by
  unfold newSessionEnvironment
  dsimp only
  rw [env_toList_lookup]
  unfold environmentAssignments
  rw [foldl_environ_put_other _ _ key noOverride]
  simp only [notE, Bool.false_eq_true, ite_false]
  rfl

theorem processEnvironment_lookup_spec (store : Env.Store) (session : Option Nat) (pane : UInt32)
    (args : Env.PaneEnvArgs) (key : Env.CStringBytes) (val : Bytes) :
    ((Env.paneProcessEnvironment store session pane args).map fun (k, v) => (k.data, v.data)).lookup key.data =
      some val ↔
    ∃ v : Env.CStringBytes, v.data = val ∧
      key.data.isEmpty = false ∧ key.data.contains 61 = false ∧
      Env.environ_find (Env.paneEnvironment store session pane args) key = some ⟨some v, false⟩ := by
  have unique : (((Env.paneProcessEnvironment store session pane args).map fun (k, v) => (k.data, v.data)).map Prod.fst).Nodup := by
    rw [List.map_map]
    have keyEq : (Prod.fst ∘ fun p : Env.CStringBytes × Env.CStringBytes => (p.1.data, p.2.data)) =
        Env.CStringBytes.data ∘ Prod.fst := rfl
    rw [keyEq, ← List.map_map]
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    exact (List.nodup_iff_pairwise_ne.mp (Env.pane_process_keys_distinct store session pane args)).imp
      fun ne eq => ne (cString_data_inj eq)
  constructor
  · intro hit
    have mem := mem_of_lookup_eq_some hit
    obtain ⟨⟨k, v⟩, hm, eq⟩ := List.mem_map.mp mem
    have sameKey : k = key := cString_data_inj (congrArg Prod.fst eq)
    subst sameKey
    have spec := (Env.process_environment_spec store session pane args k v).mp hm
    exact ⟨v, congrArg Prod.snd eq, spec.1, spec.2.1, spec.2.2⟩
  · rintro ⟨v, rfl, nonEmpty, noEq, found⟩
    have hm := (Env.process_environment_spec store session pane args key v).mpr ⟨nonEmpty, noEq, found⟩
    exact lookup_of_mem_nodup unique (List.mem_map.mpr ⟨(key, v), hm, rfl⟩)

theorem processEnvironment_pwd (g : Given) (st : State) (s : Session) (rq : SpawnRequest)
    (pid : Nat) (path : Bytes) (store : Env.Store) (args : Env.PaneEnvArgs)
    (configured : g.spawnEnvironment = some (store, args)) :
    (processEnvironment g st s rq pid path).lookup (bytes "PWD") =
      some (Env.CStringBytes.ofBytes path).data := by
  unfold processEnvironment
  rw [configured]
  dsimp only [Option.map_some, Option.getD_some]
  have keyEq : bytes "PWD" = (Env.cstr "PWD").data := by decide +kernel
  rw [keyEq, processEnvironment_lookup_spec]
  refine ⟨Env.CStringBytes.ofBytes path, rfl, by decide +kernel, by decide +kernel, ?_⟩
  rw [Env.pane_environment_lookup]
  simp [Env.assignEntry]

theorem processEnvironment_shell (g : Given) (st : State) (s : Session) (rq : SpawnRequest)
    (pid : Nat) (path : Bytes) (store : Env.Store) (args : Env.PaneEnvArgs)
    (configured : g.spawnEnvironment = some (store, args)) :
    let terminal := (Options.options_get_string g.catalog st.options .server
      (bytes "default-terminal")).toOption.map Env.CStringBytes.ofBytes
    let server := { args.server with defaultTerminal := terminal.getD args.server.defaultTerminal }
    let fullArgs := { args with
      server, overrides := Env.environ_copy rq.environment args.overrides
      unattachedClientPath := rq.clientPath.or args.unattachedClientPath
      defaultShell := Env.CStringBytes.ofBytes (defaultShell g st s)
      actualCwd := some (Env.CStringBytes.ofBytes path) }
    (processEnvironment g st s rq pid path).lookup (bytes "SHELL") =
      some (Env.paneShell fullArgs).data := by
  unfold processEnvironment
  rw [configured]
  dsimp only [Option.map_some, Option.getD_some]
  have keyEq : bytes "SHELL" = (Env.cstr "SHELL").data := by decide +kernel
  rw [keyEq, processEnvironment_lookup_spec]
  refine ⟨_, rfl, by decide +kernel, by decide +kernel, ?_⟩
  rw [Env.pane_environment_lookup]
  have nePwd : Env.cstr "PWD" ≠ Env.cstr "SHELL" := by decide +kernel
  simp [Env.assignEntry, nePwd]

theorem processEnvironment_tmux_pane (g : Given) (st : State) (s : Session) (rq : SpawnRequest)
    (pid : Nat) (path : Bytes) (store : Env.Store) (args : Env.PaneEnvArgs)
    (configured : g.spawnEnvironment = some (store, args)) :
    (processEnvironment g st s rq pid path).lookup (bytes "TMUX_PANE") =
      some (Env.cstr s!"%{pid.toUInt32.toNat}").data := by
  unfold processEnvironment
  rw [configured]
  dsimp only [Option.map_some, Option.getD_some]
  have keyEq : bytes "TMUX_PANE" = (Env.cstr "TMUX_PANE").data := by decide +kernel
  rw [keyEq, processEnvironment_lookup_spec]
  refine ⟨Env.cstr s!"%{pid.toUInt32.toNat}", rfl, by decide +kernel, by decide +kernel, ?_⟩
  rw [Env.pane_environment_lookup]
  have nePwd : Env.cstr "PWD" ≠ Env.cstr "TMUX_PANE" := by decide +kernel
  have neShell : Env.cstr "SHELL" ≠ Env.cstr "TMUX_PANE" := by decide +kernel
  have nePath : Env.cstr "PATH" ≠ Env.cstr "TMUX_PANE" := by decide +kernel
  cases rq.clientPath.or args.unattachedClientPath <;>
    simp [Env.paneValues, Env.assignEntry, nePwd, neShell, nePath]

theorem processEnvironment_override_precedence (g : Given) (st : State) (s : Session)
    (rq : SpawnRequest) (pid : Nat) (path : Bytes) (store : Env.Store) (args : Env.PaneEnvArgs)
    (configured : g.spawnEnvironment = some (store, args))
    (key value : Env.CStringBytes)
    (nonEmpty : key.data.isEmpty = false) (noEq : key.data.contains 61 = false)
    (notPwd : key ≠ Env.cstr "PWD") (notShell : key ≠ Env.cstr "SHELL")
    (notPane : key ≠ Env.cstr "TMUX_PANE") (notPath : key ≠ Env.cstr "PATH")
    (overridden : Env.environ_find rq.environment key = some ⟨some value, false⟩) :
    (processEnvironment g st s rq pid path).lookup key.data = some value.data := by
  unfold processEnvironment
  rw [configured]
  dsimp only [Option.map_some, Option.getD_some]
  rw [processEnvironment_lookup_spec]
  refine ⟨value, rfl, nonEmpty, noEq, ?_⟩
  rw [Env.pane_environment_lookup]
  have copyHit : Env.environ_find (Env.environ_copy rq.environment args.overrides) key =
      some ⟨some value, false⟩ := Env.copy_find_value rq.environment args.overrides key value false overridden
  cases rq.clientPath.or args.unattachedClientPath <;>
    simp [Env.paneValues, Env.assignEntry, Env.overlayEntry, notPwd.symm, notShell.symm,
      notPane.symm, notPath, notPath.symm, copyHit]

theorem processEnvironment_session_beats_global (g : Given) (st : State) (s : Session)
    (rq : SpawnRequest) (pid : Nat) (path : Bytes) (store : Env.Store) (args : Env.PaneEnvArgs)
    (configured : g.spawnEnvironment = some (store, args))
    (freshStore : store.sessions[s.id]? = none)
    (key value : Env.CStringBytes)
    (nonEmpty : key.data.isEmpty = false) (noEq : key.data.contains 61 = false)
    (notPwd : key ≠ Env.cstr "PWD") (notShell : key ≠ Env.cstr "SHELL")
    (notPane : key ≠ Env.cstr "TMUX_PANE") (notPath : key ≠ Env.cstr "PATH")
    (notTmux : key ≠ Env.cstr "TMUX")
    (notTerm : ∀ row ∈ Env.terminalValues { args.server with noTerm := false }, row.1 ≠ key)
    (notSystemd : key ∉ Env.systemdClears args.server)
    (noRq : Env.environ_find rq.environment key = none)
    (noArgs : Env.environ_find args.overrides key = none)
    (inSession : Env.environ_find (Std.TreeMap.ofList (s.environment.map fun (k, v, hidden) =>
      (Env.CStringBytes.ofBytes k, Env.EnvEntry.mk (v.map Env.CStringBytes.ofBytes) hidden))) key =
      some ⟨some value, false⟩) :
    (processEnvironment g st s rq pid path).lookup key.data = some value.data := by
  unfold processEnvironment
  rw [configured]
  dsimp only [Option.map_some, Option.getD_some]
  rw [processEnvironment_lookup_spec]
  refine ⟨value, rfl, nonEmpty, noEq, ?_⟩
  let localEnv : Env.Environment := Std.TreeMap.ofList (s.environment.map fun (k, v, hidden) =>
    (Env.CStringBytes.ofBytes k, Env.EnvEntry.mk (v.map Env.CStringBytes.ofBytes) hidden))
  let terminal := (Options.options_get_string g.catalog st.options .server
    (bytes "default-terminal")).toOption.map Env.CStringBytes.ofBytes
  let server := { args.server with defaultTerminal := terminal.getD args.server.defaultTerminal }
  have noOverride : Env.environ_find (Env.environ_copy rq.environment args.overrides) key = none := by
    rw [Env.copy_find_absent _ _ _ noRq]
    exact noArgs
  have notTerm' : ∀ row ∈ Env.terminalValues { server with noTerm := false }, row.1 ≠ key := by
    intro row hrow
    have sameKeys : (Env.terminalValues { server with noTerm := false }).map Prod.fst =
        (Env.terminalValues { args.server with noTerm := false }).map Prod.fst := rfl
    have mem : row.1 ∈ (Env.terminalValues { args.server with noTerm := false }).map Prod.fst :=
      sameKeys ▸ List.mem_map_of_mem hrow
    obtain ⟨row', hrow', eq⟩ := List.mem_map.mp mem
    exact eq ▸ notTerm row' hrow'
  have noLocal := Env.pane_process_inherits
    { store with sessions := store.sessions.insertIfNew s.id localEnv } (some s.id) pid.toUInt32
    { args with
      server, overrides := Env.environ_copy rq.environment args.overrides
      unattachedClientPath := rq.clientPath.or args.unattachedClientPath
      defaultShell := Env.CStringBytes.ofBytes (defaultShell g st s)
      actualCwd := some (Env.CStringBytes.ofBytes path) }
    key value notTerm' notSystemd notTmux.symm noOverride
    (by
      intro row hrow
      cases hcp : rq.clientPath.or args.unattachedClientPath <;> simp [Env.paneValues, hcp] at hrow
      · exact hrow ▸ notPane.symm
      · rcases hrow with rfl | rfl
        · exact notPane.symm
        · exact notPath.symm)
    notPath.symm notShell.symm (by simp [notPwd.symm])
  have hasLocal : Env.localEntry { store with sessions := store.sessions.insertIfNew s.id localEnv }
      (some s.id) key = some ⟨some value, false⟩ := by
    have notMem : s.id ∉ store.sessions := by
      simp [Std.TreeMap.mem_iff_isSome_getElem?, freshStore]
    unfold Env.localEntry Env.getScope
    simp [Std.TreeMap.getElem?_insertIfNew, notMem]
    exact inSession
  have mem := noLocal.mpr ⟨nonEmpty, noEq, by simp [hasLocal]⟩
  exact ((Env.process_environment_spec _ _ _ _ _ _).mp mem).2.2

end Tmuxspec.Server.Groups
