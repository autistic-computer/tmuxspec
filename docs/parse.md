# Command parser model

The detail behind the README: which upstream function each Lean definition restates, what the
model takes as given, what each theorem assumes, and how the comparison with tmux is run.

## What is modelled

tmux turns text into commands in four steps, and the model has a module for each. Bytes are
`List UInt8` throughout. `Parse.bytes` turns a string into them as the list behind its UTF-8
array. It is irreducible: elaboration stops at it, and only the kernel unfolds it, when a
`decide +kernel` runs the model.

| Step | tmux 3.8 | Lean | File |
| --- | --- | --- | --- |
| Lexing | `yylex`, `yylex_getc`, `yylex_getc1`, `yylex_ungetc`, `yylex_get_word`, `yylex_format`, `yylex_token`, `yylex_token_escape`, `yylex_token_variable`, `yylex_token_tilde`, `yyerror` | `lexNext`, `lexAll`, `LexState` | `Parse/Lex.lean` |
| Grammar | the productions and actions of `cmd-parse.y`, the `%if` scope stack, `environ_put`, `format_true` | `parseTokens` | `Parse/Grammar.lean` |
| Building | `cmd_parse_build_commands`, `cmd_parse_build_command`, `cmd_parse_expand_alias`, `cmd_get_alias`, `cmd_parse_from_arguments` | `build`, `splitArguments` | `Parse/Build.lean` |
| Lookup | `cmd_find` over the command table | `lookup`, `table` | `Parse/Lookup.lean`, `Parse/Table.lean` |
| Arguments | `cmd_parse`, `args_parse`, `args_parse_flags`, `args_parse_flag_argument`, `args_set`, and the argument callbacks of `bind-key`, `choose-tree`, `command-prompt`, `confirm-before`, `display-menu`, `if-shell`, `run-shell` and `set-option` | `parseCmd` | `Parse/Args.lean` |
| Printing | `cmd_print`, `cmd_list_print`, `args_print`, `args_escape`, `utf8_stravis` and the `vis` rules it applies | `printCmd`, `printList`, `escape` | `Parse/Print.lean` |
| Entry points | `cmd_parse_from_string`, `cmd_parse_from_arguments` | `parseString`, `parseArguments` | `Parse/Parser.lean` |
| A sourced file | `cmd_parse_from_buffer` as `source-file -n -v` calls it, `cmd_parse_print_commands`, `cmd_parse_get_error`, and the error line `cfg_print_causes` writes | `sourceFile`, `buildVerbose` | `Parse/File.lean` |

`Parse/Table.lean` is generated. `compat/extract_table.py` reads the 92 entries of the command
table out of `cmd.c` and the `cmd-*.c` files: name, alias, argument template, bounds on the
positional arguments, and for the eight commands that have one, what their callback says a
positional may be (a string, a command block, or either).

The model takes these as given, in `Ctx` and `Env`:

- the global environment, which `$NAME` reads and assignments write while parsing;
- the home directory for `~` and the home of each user for `~user`;
- the values of the `command-alias` option;
- format expansion for the text of a `%if` or `%elif` condition, as a function. The harness only
  uses conditions without `#`, which expansion leaves unchanged.

The parser models two UTF-8 locales over 8-bit bytes. Its default is glibc, with ASCII
letter and digit classification and up to six bytes for `\u` and `\U` escapes (through
0x7FFFFFFF). On macOS the parser executable uses Darwin's letter classification and Unicode
scalar limit of 0x10FFFF. Both reject surrogates. The command printer uses the same locale to
decide which four-byte sequences to copy and which to escape in octal. Counters are natural
numbers and do not overflow.

Not modelled:

- `source-file` without `-n`, which runs what it parses. `sourceFile` is the parse-only, verbose
  form: it returns the bytes tmux prints, and in that mode tmux does not apply assignments;
- an argv whose values are already command lists, as `bind-key` passes after parsing a block;
- the paths that end tmux on allocation failure.

A NUL byte is modelled where each entry point meets it: a command string and an argv word are C
strings and end at the first NUL; a file is read by length, and there a NUL cuts the word it sits
in, also inside quotes and after a backslash, ends a `%` keyword, cuts the text of a `%if`
condition, and is skipped inside a comment. The environment carries the hidden mark: `%hidden
NAME=value` sets it, a plain assignment clears it, and reading `$NAME` ignores it.

## The memos behind it

[spec/lexer.md](spec/lexer.md), [spec/grammar.md](spec/grammar.md) and [spec/args.md](spec/args.md)
are the readings of the C the model was written from, each rule cited as `file:line` at the
pinned commit, and [spec/observe.md](spec/observe.md) is the study of how to see what tmux parsed
without running it. They were written before the model and their example tables were derived by
reading, not by running tmux. Where a memo and the model disagree, the model is the one that was
checked against tmux: an escaped NUL, a byte 0xff and the range of `\U` are the known cases.

## What is proved

- `parseString_printList`: for `Printable ctx cs`,
  `parseString ctx env (printList table cs)` returns `cs` with every line and group set to 0, and
  returns `env` unchanged. `Printable` asks that the list is nonempty, that every command is
  `Reparsable`, that every word of every command is `Simple`, that all commands are in one group,
  and that no command name has an alias in `ctx` unless aliases are off.
  - `Reparsable` is about one command: its entry exists and its name resolves to it; its flags are
    sorted, allowed by the entry's template, and stored as the parser would store them, which
    rules out a repeated flag with an optional value; its positional arguments are text, within
    the entry's bounds, and do not begin with `-` unless the printer emits `--`.
  - `Simple` is about one word: no NUL, no newline, not shaped like an assignment, and printed by
    `escape` in one of the forms the lexer lemmas cover. `Bare` is the first: printable ASCII and
    the UTF-8 sequences the printer keeps, without the bytes that make the printer quote, without
    a backslash and without a leading `~`, so `a*b`, `café` and `x~y` qualify. The others are
    single quotes around unchanged bytes, a single backslashed byte, and double quotes with the
    escapes `escape` writes. Values the printer writes bare
    with a backslash escape, such as one holding a tab, are covered by the wider theorem below. A
    value shaped like an assignment is outside for a reason: `A=x` lexes as an assignment even
    inside quotes.
- `parseString_printList_deep`: the same for `PrintableDeep ctx cs`, where a positional argument
  may also be a `{ ... }` block whose command list meets the same conditions, at any depth, an
  empty block included, in a position where the entry's policy accepts a block. The result is
  `relocate cs`: every line 0, the outer group 0, and for each nonempty block the group number the
  builder hands out, in depth-first order. `parseString_printList_from_deep` derives the flat
  theorem from it.
- `parseString_printList_escaped`: the flat theorem with `SimpleEscaped` in place of `Simple`.
  `SimpleEscaped` adds every nonempty value without a NUL, not shaped like an assignment, that
  `escape` prints without quotes, its backslash escapes included (`a\tb` for a tab).
  `lexTrace_printed_escaped` is the lexer half. What remains outside: a NUL, an assignment shape,
  and a quoted value that fails `Simple`, such as one holding both `"` and a tab, which comes
  back with a literal backslash.
- `sourceFile_printList`: for a list that is `PrintableEscaped` in the file's context, sourcing
  the printed text followed by a newline prints exactly the file name, `:1: `, the printed text
  and a newline, which is what `source-file -n -v` shows for that line.
- `parseArguments_words`: the argv of a command list (each command's words, a word `;` between
  commands) given to `parseArguments` returns the commands with line and group 0 and leaves the
  environment unchanged, when every command is `Reparsable`, no word is one the argv splitter
  treats specially (a word that is `;` or ends in `;`), and no command name has an alias unless
  aliases are off. Words are not lexed on this path, so no condition on quoting is needed.
  `parseArguments_single` is the case of one command.
- `printList_parseString_printList`: printing the parsed result of such a list gives the same
  bytes again. `parseString_printList_empty`: the empty text parses to no commands.
- The three pieces it is made of: `lexTrace_printed` (the lexer reads the printed text back as
  the words that were printed), `parseString_flat` (the grammar and the builder turn those tokens
  into the commands, given what `parseCmd` returns for each), and `parseCmd_rawWords` (the
  argument parser returns the command from its printed words).
- `lookup_total_spec`, for any table: the first entry whose alias or exact name equals the given
  name decides, an alias winning a tie and overriding abbreviations seen before it; otherwise no
  entry with that prefix is `unknown command`, one is that entry, and several are
  `ambiguous command` with the matching names listed in table order. `lookup_prefix`,
  `lookup_unknown`, `lookup_ambiguous` and `lookup_precedence` are its cases, and
  `lookup_name`, `lookup_alias`, `lookup_sound`, `lookup_unique` the earlier, weaker facts. In the
  pinned table no alias equals another entry's name (`table_alias_ne_name`), and the alias rule
  does change a result: `display` (`table_alias_prefix_changes_lookup`).
- `parse_flat`, `parse_lines`, `parse_nested`: over a replayed token list, the grammar returns
  exactly the commands of a line, of several lines, and of nested `{ ... }` blocks.
- `lex_plain_word`, `lex_single_quoted`, `lexNext_eof` and a progress statement for the lexer.
- `buildVerbose_result`: the builder that also collects what verbose mode prints returns the
  same commands as `build`, so the theorems about `build` apply to sourced files too.
- `assignment_after_semicolon_drops`, and three theorems in `RoundCounter.lean` that parse a
  text, print the result and parse again to a different list: `optional_flag_print_loses_value`,
  `double_dash_print_loses_separator`, `single_quote_print_doubles_backslash`. None of the three
  lists is `Printable`.

None of these uses `sorry`, and `#print axioms` on each lists only `propext`,
`Classical.choice` and `Quot.sound`.

## What is not proved

- That the Lean definitions say what the C says. That rests on reading the source, on a second
  reading of each of the three parts against the C by another model, which found no difference
  that survived a test, and on the runs below. The runs found three, since fixed: an escaped NUL
  did not cut the word, a byte 0xff did not end the input, and `\U` stopped at 0x10FFFF.
- The round trip for a sourced file beyond one printed line (`sourceFile_printList` below).
- Anything about `%if`, assignments or `$NAME` beyond the theorems named above.

## Comparison with tmux 3.8

Run on 2026-11-28 against a build of commit `7f2a35ad`.

| Run | Inputs compared | Mismatches |
| --- | --- | --- |
| 200,000 random inputs, seed 1000 | 200,000 | 0 |
| 200,000 random inputs, seed 5000000 | 200,000 | 0 |
| Every command line of the corpus's 283 scenario files, as a string and as an argv, and the 71 command lines of tmux's `example_tmux.conf` | 7,601 | 0 |
| 250,000 random files through `source-file -n -v`, seeds 9000 and 77 | 250,000 | 0 |
| The corpus's 283 scenario files, each parsed whole as a file | 283 | 0 |
| 60,000 random inputs with NUL bytes and `%hidden` assignments, a later run with `--nul --hidden` | 60,000 | 0 |
| The 13 `parse.` entries of `compat/quirks.json` | 13 replay | |

The parser line protocol is handled in [Tmuxspec/Parse/Exe.lean](../Tmuxspec/Parse/Exe.lean).
`step_bad_request` proves that a line rejected by the decoder leaves the parser session unchanged
and returns the fatal diagnostic with the original line.

What tmux parsed is read without running it. A string goes in through
`set-option -s default-client-command` and comes back through `show-options -sv`, which calls the
string parser and prints the result with `cmd_list_print`. An argv goes in through `bind-key` and
comes back through `list-keys`, the one path to the argv parser that does not execute. Each input
compares the printed commands when both sides accept, the error text when both refuse, and
acceptance against refusal. Before each input both sides get the same environment, home directory
and aliases. `source-file -n -v` is no substitute for these two: it prints alias expansions twice, prints blocks on
lines of their own, and skips assignments.

A file is fed to `source-file -n -v -` on standard input and everything tmux writes to standard
output is compared with `sourceFile`'s bytes: the verbose lines, and the error line when parsing
fails. tmux's example configuration is left out as a whole file because its `%if #{TMUX}` needs
format expansion; its lines are still compared one by one as strings.

Six inputs in ten are strings and four are argvs. The generator draws from valid commands with
flags that fit their template, argument and flag errors, quoting and every escape, the forms of
`;`, comments and continuation lines, nested blocks, assignments, `%if` chains, and byte-level
mutations of all of these. The runs above the last two rows never draw a NUL byte; the run
with `--nul --hidden` does. tmux accepted about 61% of the random inputs and
refused the rest. No input ended the tmux server.
