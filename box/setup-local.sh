#!/usr/bin/env bash
set -euo pipefail
tools="${TMUXSPEC_TOOLS:-$HOME/.cache/tmuxspec/toolchain}"
read -r version pin < "$(dirname "${BASH_SOURCE[0]}")/../tmux-pin"
mkdir -p "$tools"
tools="$(cd "$tools" && pwd)"
if [ ! -x "$tools/elan/bin/lean" ]; then
  curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -o "$tools/elan-init.sh"
  ELAN_HOME="$tools/elan" sh "$tools/elan-init.sh" -y --no-modify-path --default-toolchain leanprover/lean4:v4.36.0
fi
ELAN_HOME="$tools/elan" "$tools/elan/bin/lean" --version
binary="$tools/tmux/bin/tmux"
record="$binary.commit"
if [ ! -f "$record" ] || [ "$(cat "$record")" != "$pin" ] ||
    ! env -u TMUX -u TMUX_PANE "$binary" -V 2>/dev/null | grep -qx "tmux $version"; then
  if [ ! -d "$tools/tmux-src/.git" ]; then
    git clone https://github.com/tmux/tmux "$tools/tmux-src"
  fi
  cd "$tools/tmux-src"
  if ! git checkout --detach "$pin"; then
    git fetch origin "$pin"
    git checkout --detach "$pin"
  fi
  git diff --exit-code HEAD --
  sh autogen.sh
  ac_cv_prog_found_vlock=no ./configure --prefix="$tools/tmux"
  make clean
  make -j4
  rm -f "$record"
  make install
  env -u TMUX -u TMUX_PANE "$binary" -V | grep -qx "tmux $version"
  git rev-parse HEAD > "$record"
fi
env -u TMUX -u TMUX_PANE "$binary" -V
echo SETUP_OK
