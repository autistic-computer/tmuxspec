<picture>
<source media="(prefers-color-scheme: dark)" srcset=".github/bird-dark.svg">
<img align="left" src=".github/bird-light.svg" width="152" height="168" alt="">
</picture>

<table>
<tr>
<td>
<samp>
---<br>
name: tmuxspec<br>
description: formal tmux core<br>
status: alpha<br>
license: mit<br>
version: 0.1.0<br>
---
</samp>
</td>
</tr>
</table>

<br clear="left">

tmuxspec is an executable Lean 4 model of tmux 3.8a, with machine-checked proofs and harnesses that compare it against the real program.

- It models tmux's deterministic command core: layouts, the command parser, target resolution, options, formats, stores, and a server interpreter with hooks, waits, and control-mode output.
- Each part builds a standalone program that answers requests over stdin/stdout, so harnesses run it side by side with tmux 3.8a, or run another tmux implementation in its place.
- Machine-checked proofs cover key invariants across every part, audited down to Lean's three standard axioms with no `sorry`, `axiom`, or `unsafe`.
- Differential harnesses compare the model against the pinned tmux 3.8a binary across random sequences, corpora, and fixtures with 0 mismatches, and track 159 pinned tmux quirks with runnable replays.
- Terminal emulation, pane processes, shell execution, wall-clock time, and interactive modes stay outside the model. Anything out of scope returns `outside` instead of guessing.

## <samp>model</samp>

Each part is modelled in Lean 4 under `Tmuxspec/` and documented in `docs/`:

| Part | What it models | Docs |
| --- | --- | --- |
| Layouts | Pane geometry, splits, resizes, presets, focus, classic and JSON layout strings | [docs/layout.md](docs/layout.md) |
| Parser | Lexing, aliases, flags, nested blocks, and command printing | [docs/parse.md](docs/parse.md) |
| Target resolution | Session, window, and pane lookup, including patterns, marks, and geometry | [docs/find.md](docs/find.md) |
| Options | Typed values, arrays, hooks, and scoped inheritance | [docs/options.md](docs/options.md) |
| Formats | Byte templates, conditionals, modifiers, loops, regexes, and server variables | [docs/formats.md](docs/formats.md) |
| Stores | Environment tables, paste buffers, and key bindings | [docs/stores.md](docs/stores.md) |
| Server | Shared state for sessions, windows, panes, and clients, with command queue, hooks, waits, and control output | [docs/server.md](docs/server.md) |

Of the 92 commands in tmux 3.8a's command table, 10 are fully modelled, 67 are partly modelled (supported forms run, unsupported flags or modes answer `outside`), and 15 are outside the model (interactive modes such as `copy-mode` and `choose-tree`, prompts, `capture-pane`, `pipe-pane`, and `clock-mode`). See [docs/verification.md#coverage](docs/verification.md#coverage) for the breakdown by reason and [docs/server.md#command-coverage](docs/server.md#command-coverage) for all 92 commands.

## <samp>proofs</samp>

The Lean kernel checks invariants across the model: layout tiling and classic/JSON round-trips, parser round-trips and command lookup, non-fatal target resolution, total option lookup, format evaluation, store invariants, server state preservation, queue scheduling and termination, and control-mode transcript framing.

Only Lean's kernel and the three standard axioms (`propext`, `Classical.choice`, `Quot.sound`) are trusted. `lake build Audit` checks every declaration under `Tmuxspec/`, and `sorry`, `axiom`, `native_decide`, `bv_decide`, and `unsafe` are banned. Witness files show that headline theorem hypotheses are satisfiable.

Proofs stop at the Lean definitions. The model restates tmux's C code by hand, so its link to real tmux rests on differential testing and a line-by-line source audit. Read [docs/verification.md](docs/verification.md) for the full trust base, headline theorem catalog, reading guide, and what is not proved, plus [docs/server.md#what-is-not-proved](docs/server.md#what-is-not-proved) and [docs/audit.md](docs/audit.md).

## <samp>checks</samp>

Differential harnesses under [compat/](compat/) compare the Lean executables against the pinned tmux 3.8a commit ([tmux-pin](tmux-pin), [NOTICE.md](NOTICE.md)) over random sequences, corpora, and fixtures. Across all suites (layouts, parser, targets, `fnmatch`, options, formats, stores, and server), every run shows 0 mismatches. Out-of-scope inputs answer `outside` and are counted separately, and 4 pointer-reuse cases use documented skip rules.

Pinned tmux bugs and edge cases are recorded as quirks with replay inputs and expected output: 159 open quirks across all parts, plus 3 fixed in 3.8a that the replay script verifies stay fixed. See [docs/verification.md#checks](docs/verification.md#checks) for the full check matrix and seeds, [docs/quirks.md](docs/quirks.md) for the quirk tables, and [docs/differences.md](docs/differences.md) for skip rules, pin moves, and every `outside` reason.

## <samp>run</samp>

You need the Lean version in [lean-toolchain](lean-toolchain) and a `tmux` 3.8a built from the commit in [tmux-pin](tmux-pin) on `PATH`. [box/setup-local.sh](box/setup-local.sh) installs both into `~/.cache/tmuxspec/toolchain` without touching your system; [box/setup.sh](box/setup.sh) installs system-wide on Debian or Ubuntu.

```bash
lake build                  # build the model, proofs, and executables
lake build Audit            # check that only standard Lean axioms are used
python3 compat/quirks.py    # replay all recorded tmux quirks against tmux
python3 compat/servertest.py --random 100 --seed 1 --steps 60 --skip-known compat/server_known.json
```

Case modules under `Tmuxspec/Server/` take 2 to 3 GB each during parallel builds. On an 8 GB machine a worker can hit the memory limit; rerun `lake build` to resume from what already built. See [docs/verification.md#run](docs/verification.md#run) for every harness command and [AGENTS.md](AGENTS.md) for the full pre-commit gate list.

## <samp>docs</samp>

- [docs/verification.md](docs/verification.md): formal claim, trust base, coverage tables, headline theorems, differential check results, and full harness commands.
- [docs/differences.md](docs/differences.md): recorded quirks, pin moves, harness skip rules, and every `outside` reason.
- [docs/quirks.md](docs/quirks.md): generated tables of all 159 quirks (and 3 resolved in 3.8a) from [compat/quirks.json](compat/quirks.json).
- [docs/audit.md](docs/audit.md): line-by-line source audit comparing Lean definitions with tmux's C code.
- [docs/spec/](docs/spec/): C source readings and test cases behind each part.
- [NOTICE.md](NOTICE.md): pinned upstream tmux commit and module attribution.

<a href="https://autistic.computer"><kbd> /{&gt; autistic.computer </kbd></a>
