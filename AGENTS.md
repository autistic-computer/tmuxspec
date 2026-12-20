# AGENTS.md

tmuxspec is a Lean 4 model of the deterministic command surface of tmux 3.8a: tiled layouts, the
command parser, target resolution, options, the format language, and a server state with its
commands, queue, events and stores under one interpreter. It carries proofs about the model and
harnesses that compare it with a real tmux 3.8a. The README gives the overview,
`docs/verification.md` says what is claimed, proved and checked, and `docs/` has one document per part.

## Rules

- `sorry`, `axiom`, `native_decide`, `bv_decide` and `unsafe` are banned. `lake build Audit` catches
  the first four through the axioms they bring in; a search of the source covers `unsafe`.
  A proof that will not go through becomes a weaker theorem, and `docs/verification.md` says what it leaves out.
- `lake build Audit` checks the claim that declarations named `Tmuxspec.*`, in the modules `Tmuxspec.lean` imports, use only `propext`, `Classical.choice` and `Quot.sound`. Every file under `Tmuxspec/` must be imported there. The executables' `*Main.lean` are outside it; keep them thin.
- The model does what tmux does, wrong or not. A disagreement with tmux is a model bug to fix, or a
  quirk to record in `compat/quirks.json` with commands that replay.
- The pinned source is the truth, not memory of older releases: 3.8a has floating panes and a JSON
  layout form. `tmux-pin` holds the pinned version and commit on one line, and the setup scripts and
  harnesses read them from there. `python3 compat/pin.py` copies them into `compat/quirks.json` and
  `Tmuxspec/Pin.lean`; a harness stops when a copy is behind.
- To move the pin: change `tmux-pin`, run `python3 compat/pin.py`, build that tmux
  (`box/setup-local.sh`), rerun the extract scripts against its source and commit
  what they change, then run every gate below and make the model follow. A quirk the new version
  fixes moves from `quirks` to `resolved` in `compat/quirks.json` with the fixing version and
  upstream commit; `compat/quirks.py` fails if its old result returns.
- The scenario corpus is a directory of scenario files kept outside this repo. `TMUXSPEC_CORPUS`
  names it for a bare `--corpus`. It is read in place and never changed from here.
- Ask the user before reporting anything upstream.
- A model module that restates upstream code is named in `NOTICE.md`. `Tmuxspec/Parse/Table.lean`
  is generated: change `compat/extract_table.py`, not the table. `Table.lean`, `ColourNames.lean`
  and `KeyNames.lean` under `Tmuxspec/Options` are generated from the configured build:
  change `compat/extract_options.py`, not the tables.
- The options executable answers `outside` to a command the model does not cover (formats,
  monitors, a hook being run). A harness counts such a step and ends the sequence there.
- A new `Cmd` constructor goes at the end of `Cmd`, with its case in `exec_spec` and in the
  harness's random generator in the same commit.

## Gates

Run all of them before a commit that touches the model or a harness:

```bash
lake build
lake build Audit
python3 compat/difftest.py --random 2000 --steps 40 --seed 1000 --out /tmp/tmuxspec-gate
python3 compat/difftest.py --random 300 --steps 40 --seed 1 --json --out /tmp/tmuxspec-gate
python3 compat/difftest.py --corpus "$TMUXSPEC_CORPUS" --out /tmp/tmuxspec-gate
python3 compat/parsetest.py --random 5000 --seed 1 --out /tmp/tmuxspec-gate
python3 compat/parsetest.py --corpus --out /tmp/tmuxspec-gate
python3 compat/findtest.py --random 50 --seed 1 --targets 100 --out /tmp/tmuxspec-gate
python3 compat/findtest.py --fnmatch 100000 --seed 1 --out /tmp/tmuxspec-gate
python3 compat/optionstest.py --random 50 --seed 1 --steps 60 --out /tmp/tmuxspec-gate
python3 compat/optionstest.py --corpus --out /tmp/tmuxspec-gate
python3 compat/formattest.py --fixture --out /tmp/tmuxspec-gate
python3 compat/formattest.py --random 10 --seed 1 --formats 200 --out /tmp/tmuxspec-gate
python3 compat/storestest.py --env --random 60 --seed 1 --steps 60 --model .lake/build/bin/tmuxspec-env --out /tmp/tmuxspec-gate/env.json
python3 compat/storestest.py --buffers --random 60 --seed 1 --steps 60 --model .lake/build/bin/tmuxspec-buffers --out /tmp/tmuxspec-gate/buffers.json
python3 compat/storestest.py --keys --random 60 --seed 1 --steps 60 --model .lake/build/bin/tmuxspec-keys --out /tmp/tmuxspec-gate/keys.json
python3 compat/servertest.py --random 100 --seed 1 --steps 60 --skip-known compat/server_known.json --out /tmp/tmuxspec-gate
python3 compat/servertest.py --random 100 --seed 3 --steps 60 --skip-known compat/server_known.json --out /tmp/tmuxspec-gate
python3 compat/servertest.py --corpus --skip-known compat/server_known.json --out /tmp/tmuxspec-gate
python3 compat/servertest.py --surface wide --random 100 --seed 1 --steps 60 --skip-known compat/server_known.json --out /tmp/tmuxspec-gate
python3 compat/servertest.py --replay compat/server_notification_replays.json --skip-known compat/server_known.json --out /tmp/tmuxspec-gate
python3 compat/varstest.py --out /tmp/tmuxspec-gate
python3 compat/quirks.py
lake exe tmuxspec-replay-access
lake exe tmuxspec-replay-groups
lake exe tmuxspec-replay-sizes
```

They need Lean (elan reads `lean-toolchain`) and a `tmux` built from the pinned commit that reports
`tmux 3.8a`. For harnesses that write results, pass `--out` a directory outside the checkout.
`storestest.py` takes a file path there. Seeds 1 and 3 and the corpus must show 0 mismatches; a new
seed or the wide surface can show differences in paths not compared before, which are recorded as
open items rather than added to the skip list. A skip rule is for something the model decides not
to follow (timing, memory addresses, a terminal), never for a model bug.

Memory: a module should elaborate in under 3 GB alone (`/usr/bin/time -v` with
`LEAN_NUM_THREADS=1`); a heavier one is split, one case or a few per file. The heaviest left are
pane example modules near 8 GB. If lake reports `Lean exited with code 137`, run the same build
again with `LEAN_NUM_THREADS=3`: it continues from what is built. `formattest.py --fixture` needs
12 GB because the C library's `regcomp` of `a{0,32767}` does. A replay that runs tmux is an
executable of its own (`Replay*Main.lean`), never a `main` inside the library.

## Tools

`box/setup-local.sh` puts Lean and the pinned tmux in `~/.cache/tmuxspec/toolchain`
(`TMUXSPEC_TOOLS` moves it) and touches nothing else: no sudo, no shell profile. It needs a C
compiler, autoconf, automake, bison, pkg-config and the libevent and ncurses headers. Remove the
directory to undo it. `box/setup.sh` does the same on a fresh Debian or Ubuntu machine, with
`sudo`, into `/usr/local`.

`box/run '<command>'` runs a command in the checkout with those tools first on `PATH` and `TMUX`
unset, niced, with three Lean threads a build. It is Linux only. Builds share two slots across all
checkouts on the machine and each waits until 7 GB of memory is free; harnesses under `compat/`
share two more. A command that holds more memory than its limit is stopped (`TMUXSPEC_MEMORY_MB`
and `TMUXSPEC_MEMORY` move the limits, `BX_TIMEOUT` the time limit in seconds).

```bash
box/run 'lake build 2>&1 | tail -20'
box/run 'python3 compat/difftest.py --corpus "$TMUXSPEC_CORPUS" --out /tmp/tmuxspec-gate | tail -5'
```

tmux is configured there with `ac_cv_prog_found_vlock=no`: its default `lock-command` depends on
whether `vlock` is installed, and the options table was generated from a build without it. The C
library differs between machines (the `fnmatch` model restates glibc 2.39), so a difference in
`findtest.py --fnmatch` on another glibc is the library's. A harness run from a checkout writes
`compat/results`: pass `--out` a temporary directory, or restore the files afterwards.

A clean build with four Lean threads takes about 45 minutes on 8 cores and 16 GB. Run one build at
a time on a machine with that much memory.
