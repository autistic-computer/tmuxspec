import Tmuxspec.Parse.RoundArgs
import Tmuxspec.Parse.RoundGrammar

namespace Tmuxspec.Parse

def argvWords (cs : List Cmd) : List Bytes :=
  [[59]].intercalate (cs.map (rawWords table))

def ArgvWord (w : Bytes) : Prop :=
  Build.argumentEnd w = (false, some w)

structure ArgvReparsable (ctx : Ctx) (c : Cmd) : Prop where
  reparsable : Reparsable table c
  words : ∀ w ∈ rawWords table c, ArgvWord w
  noAlias : ctx.flags.noAlias = true ∨
    Build.aliasFor ctx ((rawWords table c).headD []) = none

private theorem split_prefix (line : Nat) (ws suffix : List Bytes) (rev : List RawArg)
    (safe : ∀ w ∈ ws, ArgvWord w) :
    Build.split line rev (ws ++ suffix) =
      Build.split line ((ws.map RawArg.text).reverse ++ rev) suffix := by
  induction ws generalizing rev with
  | nil => rfl
  | cons w ws ih =>
    have head : Build.argumentEnd w = (false, some w) := safe w (by simp)
    rw [List.cons_append, Build.split, head]
    simpa [List.reverse_cons, List.append_assoc] using
      ih (RawArg.text w :: rev) (fun v hv => safe v (List.mem_cons_of_mem _ hv))

private theorem split_intercalate (line : Nat) (wss : List (List Bytes))
    (nonempty : ∀ ws ∈ wss, ws ≠ [])
    (safe : ∀ ws ∈ wss, ∀ w ∈ ws, ArgvWord w) :
    splitArguments line ([[59]].intercalate wss) = flatRaw line wss := by
  induction wss with
  | nil => rfl
  | cons ws wss ih =>
    have head := safe ws (by simp)
    have ne := nonempty ws (by simp)
    cases wss with
    | nil =>
      cases ws with
      | nil => contradiction
      | cons w ws =>
        simp only [List.intercalate_singleton, splitArguments, flatRaw, List.map_cons, List.map_nil]
        have h := split_prefix line (w :: ws) [] [] head
        simpa [Build.split, List.reverse_cons] using h
    | cons vs wss =>
      rw [List.intercalate_cons_cons, List.append_assoc]
      unfold splitArguments
      rw [split_prefix line ws _ [] head]
      have tail := ih (fun u h => nonempty u (List.mem_cons_of_mem _ h))
        (fun u h => safe u (List.mem_cons_of_mem _ h))
      unfold splitArguments at tail
      have separator : Build.argumentEnd [59] = (true, none) := by decide +kernel
      simpa [Build.split, separator, flatRaw] using
        congrArg (List.cons (line, ws.map RawArg.text)) tail

private theorem build_text (ctx : Ctx) (cursor : Build.Cursor) (ws : List Bytes) :
    Build.arguments (buildOps ctx) ctx ctx.flags.noAlias cursor (ws.map RawArg.text) =
      .ok (ws.map Value.text, cursor) := by
  induction ws with
  | nil => rw [List.map_nil, Build.arguments]; rfl
  | cons w ws ih =>
    simp [Build.arguments, ih, bind, Except.bind, pure, Except.pure]

private theorem build_rawWords (ctx : Ctx) (cursor : Build.Cursor) (group : Nat)
    (c : Cmd) (h : ArgvReparsable ctx c) :
    Build.command (buildOps ctx) ctx ctx.flags.noAlias cursor group
      ((rawWords table c).map RawArg.text) =
        .ok ([replaceLocation cursor.line group c], Build.allocate cursor) := by
  have parsed := parseCmd_rawWords h.reparsable cursor.line group
  have stable : Build.setGroup group (replaceLocation cursor.line group c) =
      replaceLocation cursor.line group c := by cases c; rfl
  have text := build_text ctx cursor (rawWords table c)
  have missing := h.noAlias
  cases c with
  | mk i line oldGroup flags args =>
    obtain ⟨entry, get, _⟩ := h.reparsable
    simp only [rawWords, commandWords, get, List.map_cons, PrintWord.raw] at text parsed missing ⊢
    have parseOp : (buildOps ctx).parseCmd = parseCmd table := rfl
    rcases missing with off | missing
    · simp only [off] at text
      simp only [Build.command, off, Bool.true_eq_false, dite_false, text, bind, Except.bind,
        parseOp, parsed, stable]
    · have absent : Build.aliasFor ctx entry.name = none := missing
      cases off : ctx.flags.noAlias
      · simp only [off] at text
        simp only [Build.command, dite_true, absent, text, bind, Except.bind,
          parseOp, parsed, stable]
      · simp only [off] at text
        simp only [Build.command, Bool.true_eq_false, dite_false, text, bind, Except.bind,
          parseOp, parsed, stable]

private theorem prepend_built (c : Cmd) (cs : List Cmd)
    (rest : Build.Result (List Cmd × Build.Cursor))
    (done : rest.toOutcome.result = .ok cs) :
    (do
      let (built, cursor) ← rest
      pure (c :: built, cursor) : Build.Result (List Cmd × Build.Cursor)).toOutcome.result =
        .ok (c :: cs) := by
  cases rest <;> simp_all [bind, Except.bind, pure, Except.pure]

private theorem build_argv (ctx : Ctx) (cursor : Build.Cursor) (line group : Nat)
    (cs : List Cmd) (valid : ∀ c ∈ cs, ArgvReparsable ctx c) (current : Option Build.Group)
    (same : current = some ⟨line, group⟩ ∨ (current = none ∧ cursor.nextGroup = group)) :
    (Build.commands (buildOps ctx) ctx ctx.flags.noAlias cursor current
      (flatRaw line (cs.map (rawWords table)))).toOutcome.result =
        .ok (cs.map (replaceLocation line group)) := by
  induction cs generalizing cursor current with
  | nil => simp [flatRaw, Build.commands]
  | cons c cs ih =>
    have tail : ∀ cursor, (Build.commands (buildOps ctx) ctx ctx.flags.noAlias cursor
        (some ⟨line, group⟩) (flatRaw line (cs.map (rawWords table)))).toOutcome.result =
          .ok (cs.map (replaceLocation line group)) :=
      fun cursor => ih cursor (fun d hd => valid d (List.mem_cons_of_mem _ hd)) _ (.inl rfl)
    have head := build_rawWords ctx
    simp only [flatRaw, List.map_cons, List.map_map] at tail ⊢
    rw [Build.commands.eq_def]
    rcases same with rfl | ⟨rfl, hg⟩
    · simp only [beq_self_eq_true, Bool.or_true, ite_true]
      rw [head { cursor with line } group c (valid c (by simp))]
      exact prepend_built _ _ _ (tail _)
    · change (do
        let (first, next) ← Build.command (buildOps ctx) ctx ctx.flags.noAlias
          { Build.allocate cursor with line } cursor.nextGroup ((rawWords table c).map RawArg.text)
        let (rest, done) ← Build.commands (buildOps ctx) ctx ctx.flags.noAlias next
          (some ⟨line, cursor.nextGroup⟩) _
        pure (first ++ rest, done) : Build.Result (List Cmd × Build.Cursor)).toOutcome.result = _
      rw [hg, head { Build.allocate cursor with line } group c (valid c (by simp))]
      exact prepend_built _ _ _ (tail _)

theorem parseArguments_words (ctx : Ctx) (env : Env) (cs : List Cmd)
    (valid : ∀ c ∈ cs, ArgvReparsable ctx c) :
    (parseArguments ctx env (argvWords cs)).result = .ok (cs.map (replaceLocation 0 0)) ∧
    (parseArguments ctx env (argvWords cs)).env = env := by
  have argv : splitArguments 0 (argvWords cs) = flatRaw 0 (cs.map (rawWords table)) := by
    apply split_intercalate
    · intro ws mem
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp mem
      have h := (valid c hc).reparsable
      cases c with
      | mk i line group flags args =>
        obtain ⟨entry, get, _⟩ := h
        simp [rawWords, commandWords, get]
    · intro ws mem
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp mem
      exact (valid c hc).words
  let act := argumentsCtx ctx
  have allowed : ∀ c ∈ cs, ArgvReparsable act c := by
    intro c hc
    exact ⟨(valid c hc).reparsable, (valid c hc).words, (valid c hc).noAlias⟩
  change (build (buildOps act) act env 0 (splitArguments 0 (argvWords cs))).result = _ ∧
    (build (buildOps act) act env 0 (splitArguments 0 (argvWords cs))).env = _
  rw [argv]
  refine ⟨build_argv act ⟨env, 0, 0⟩ 0 0 cs allowed none (.inr ⟨rfl, rfl⟩),
    build_env_no_alias _ _ _ _ _ (flatRaw_noAliases _ _ _ ?_)⟩
  intro name args mem
  obtain ⟨c, hc, words⟩ := List.mem_map.mp mem
  simpa only [words, List.headD_cons] using (allowed c hc).noAlias

theorem parseArguments_single (ctx : Ctx) (env : Env) (c : Cmd)
    (valid : ArgvReparsable ctx c) :
    (parseArguments ctx env (rawWords table c)).result = .ok [replaceLocation 0 0 c] ∧
    (parseArguments ctx env (rawWords table c)).env = env :=
  by simpa [argvWords] using parseArguments_words ctx env [c] (by simpa)

private def display (v : Bytes) : Cmd := .mk 17 0 0 [] [.text v]

private theorem display_entry : lookup table table[17].name = .ok 17 := by
  have found : (lookup table table[17].name).toOption = some 17 := by decide +kernel
  cases h : lookup table table[17].name <;> simp_all [Except.toOption]

private theorem display_reparsable (v : Bytes) (plain : Args.isFlagWord (.text v) = false) :
    Reparsable table (display v) := by
  refine ⟨table[17], rfl, display_entry, by decide +kernel, by simp,
    trivial, trivial, Or.inl plain, ?_⟩
  rfl

private def observed (result : Except ParseError (List Cmd)) : Option (List (Nat × List (Option Bytes))) :=
  result.toOption.map (List.map fun
    | .mk i _ _ _ args => (i, args.map fun
      | .text w => some w
      | .block _ => none))

private theorem observed_one (ctx : Ctx) (argv ws : List Bytes)
    (split : splitArguments 0 argv = [(0, ws.map RawArg.text)]) :
    observed (parseArguments ctx Env.empty argv).result =
      observed ((Build.command (buildOps (argumentsCtx ctx)) (argumentsCtx ctx) ctx.flags.noAlias
        ⟨Env.empty, 0, 1⟩ 0 (ws.map RawArg.text)).toOutcome.result) := by
  unfold parseArguments build
  change observed (Build.commands _ _ _ _ none (splitArguments 0 argv)).toOutcome.result = _
  rw [split, Build.commands.eq_def]
  let act := argumentsCtx ctx
  change observed ((do
    let (first, cursor) ← Build.command (buildOps act) act ctx.flags.noAlias
      ⟨Env.empty, 0, 1⟩ 0 (ws.map RawArg.text)
    let (rest, done) ← Build.commands (buildOps act) act ctx.flags.noAlias cursor (some ⟨0, 0⟩) []
    pure (first ++ rest, done) : Build.Result (List Cmd × Build.Cursor)).toOutcome.result) = _
  cases Build.command (buildOps act) act ctx.flags.noAlias
      ⟨Env.empty, 0, 1⟩ 0 (ws.map RawArg.text) <;>
    simp [Build.commands, bind, Except.bind, pure, Except.pure]

private def unaliased (ws : List Bytes) : Option (List (Nat × List (Option Bytes))) :=
  match parseCmd table 0 0 (ws.map Value.text) with
  | .error _ => none
  | .ok c => observed (.ok [Build.setGroup 0 c])

private theorem observed_unaliased (argv : List Bytes) (name : Bytes) (args : List Bytes)
    (split : splitArguments 0 argv = [(0, (name :: args).map RawArg.text)]) :
    observed (parseArguments {} Env.empty argv).result = unaliased (name :: args) := by
  rw [observed_one {} argv (name :: args) split]
  let ctx := argumentsCtx {}
  have text := build_text ctx ⟨Env.empty, 0, 1⟩ (name :: args)
  have alias : Build.aliasFor ctx name = none := rfl
  change observed ((Build.command (buildOps ctx) ctx ctx.flags.noAlias
    ⟨Env.empty, 0, 1⟩ 0 (List.map RawArg.text _)).toOutcome.result) = _
  simp only [List.map_cons] at text ⊢
  simp only [Build.command, alias, text, bind, Except.bind]
  change observed ((match parseCmd table 0 0 (.text name :: args.map Value.text) with
    | .error e => Except.error (Build.atLine ctx 0 e, Env.empty)
    | .ok cmd => Except.ok ([Build.setGroup 0 cmd], Build.allocate ⟨Env.empty, 0, 1⟩)
      : Build.Result (List Cmd × Build.Cursor)).toOutcome.result) = _
  unfold unaliased
  simp only [List.map_cons]
  cases parseCmd table 0 0 (.text name :: args.map Value.text) <;> rfl

private theorem split_one_word (w : Bytes) (safe : ArgvWord w) :
    splitArguments 0 [w] = [(0, [.text w])] := by
  rw [splitArguments, Build.split, show Build.argumentEnd w = (false, some w) from safe]
  rfl

private theorem display_split (w : Bytes) (ends : Bool) (value : Option Bytes)
    (word : Build.argumentEnd w = (ends, value)) :
    splitArguments 0 (rawWords table (display w)) =
      [(0, RawArg.text (bytes "display-message") :: value.toList.map RawArg.text)] := by
  have words : rawWords table (display w) = [bytes "display-message", w] := by
    have flags : argumentWords [] = [] := rfl
    simp [rawWords, commandWords, display, clusterWords, flags, textWords, PrintWord.raw,
      show table[17]? = some table[17] from rfl,
      show table[17].name = bytes "display-message" from rfl]
  have head : Build.argumentEnd (bytes "display-message") =
      (false, some (bytes "display-message")) := by decide +kernel
  rw [words, splitArguments, Build.split, head]
  change Build.split 0 [.text (bytes "display-message")] [w] = _
  rw [Build.split, word]
  cases value <;> cases ends <;> rfl

private def displayAlias (name : Bytes) : Ctx := { aliases := [(name, [])] }

private theorem observed_empty_alias (argv : List Bytes) (name : Bytes)
    (split : splitArguments 0 argv = [(0, [RawArg.text name])]) :
    observed (parseArguments (displayAlias name) Env.empty argv).result = some [] := by
  rw [observed_one (displayAlias name) argv [name] split]
  let ctx := argumentsCtx (displayAlias name)
  have alias : Build.aliasFor ctx name = some [] := by
    simp [ctx, argumentsCtx, displayAlias, Build.aliasFor, Lex.cString]
  have parsed : (buildOps ctx).parseText Env.empty [] = ⟨[], Env.empty, none⟩ := rfl
  change observed ((Build.command (buildOps ctx) ctx false ⟨Env.empty, 0, 1⟩ 0
    [RawArg.text name]).toOutcome.result) = _
  simp [Build.command, alias, parsed, Build.rebaseCommands, Build.appendSuffix, Build.commands,
    observed, Except.toOption, bind, Except.bind, pure, Except.pure]

set_option maxRecDepth 4096 in
example : Reparsable table (display [59]) ∧
    observed (parseArguments {} Env.empty (rawWords table (display [59]))).result =
      some [(17, [])] := by
  refine ⟨display_reparsable _ (by decide +kernel), ?_⟩
  rw [observed_unaliased _ (bytes "display-message") [] (display_split _ true none (by decide +kernel))]
  decide +kernel

set_option maxRecDepth 4096 in
example : Reparsable table (display (bytes "x;")) ∧
    observed (parseArguments {} Env.empty (rawWords table (display (bytes "x;")))).result =
      some [(17, [some (bytes "x")])] := by
  refine ⟨display_reparsable _ (by decide +kernel), ?_⟩
  rw [observed_unaliased _ (bytes "display-message") [bytes "x"] (display_split _ true (some _) (by decide +kernel))]
  decide +kernel

set_option maxRecDepth 4096 in
example : Reparsable table (display (bytes "x\\;")) ∧
    observed (parseArguments {} Env.empty (rawWords table (display (bytes "x\\;")))).result =
      some [(17, [some (bytes "x;")])] := by
  refine ⟨display_reparsable _ (by decide +kernel), ?_⟩
  rw [observed_unaliased _ (bytes "display-message") [bytes "x;"] (display_split _ false (some _) (by decide +kernel))]
  decide +kernel

set_option maxRecDepth 4096 in
example : let c := Cmd.mk 17 0 0 [] []
    Reparsable table c ∧
    Build.argumentEnd (bytes "display-message") = (false, some (bytes "display-message")) ∧
    observed (parseArguments (displayAlias (bytes "display-message")) Env.empty (rawWords table c)).result =
      some [] := by
  refine ⟨⟨table[17], rfl, display_entry, by decide +kernel,
    by simp, trivial, trivial, Or.inl rfl, rfl⟩, by decide +kernel,
    ?_⟩
  have words : rawWords table (Cmd.mk 17 0 0 [] []) = [bytes "display-message"] := by decide +kernel
  rw [words]
  exact observed_empty_alias _ _ (split_one_word _ (by unfold ArgvWord; decide +kernel))

set_option maxRecDepth 4096 in
example : Lex.isAssignment (bytes "A=x") = true ∧
    observed (parseArguments {} Env.empty (rawWords table (display (bytes "A=x")))).result =
      some [(17, [some (bytes "A=x")])] := by
  refine ⟨by decide +kernel, ?_⟩
  rw [observed_unaliased _ (bytes "display-message") [bytes "A=x"] (display_split _ false (some _) (by decide +kernel))]
  decide +kernel

example : Lex.isAssignment (bytes "A=x") = true ∧
    observed (parseArguments (displayAlias (bytes "A=x")) Env.empty [bytes "A=x"]).result = some [] :=
  ⟨by decide +kernel, observed_empty_alias _ _ (split_one_word _ (by unfold ArgvWord; decide +kernel))⟩

end Tmuxspec.Parse
