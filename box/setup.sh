#!/usr/bin/env bash
set -euxo pipefail
if [ -z "${TMUXSPEC_TMUX_PIN:-}" ]; then
  TMUXSPEC_TMUX_PIN="$(cat "$(dirname "${BASH_SOURCE[0]}")/../tmux-pin")"
fi
read -r version pin <<<"$TMUXSPEC_TMUX_PIN"
export DEBIAN_FRONTEND=noninteractive
sudo apt-get update -y || true
sudo apt-get install -y build-essential git curl python3 libevent-dev libncurses-dev bison autoconf automake pkg-config rsync
if [ ! -x "$HOME/.elan/bin/lean" ]; then
  curl -sSf https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y --default-toolchain leanprover/lean4:v4.36.0
fi
"$HOME/.elan/bin/lean" --version
binary=/usr/local/bin/tmux
record="$binary.commit"
if [ ! -f "$record" ] || [ "$(cat "$record")" != "$pin" ] ||
    ! "$binary" -V 2>/dev/null | grep -qx "tmux $version"; then
  mkdir -p "$HOME/src"
  if [ ! -d "$HOME/src/tmux/.git" ]; then
    git clone https://github.com/tmux/tmux "$HOME/src/tmux"
  fi
  cd "$HOME/src/tmux"
  if ! git checkout --detach "$pin"; then
    git fetch origin "$pin"
    git checkout --detach "$pin"
  fi
  git diff --exit-code HEAD --
  sh autogen.sh
  ./configure --prefix=/usr/local
  make clean
  make -j"$(nproc)"
  sudo rm -f "$record"
  sudo make install
  "$binary" -V | grep -qx "tmux $version"
  git rev-parse HEAD | sudo tee "$record" >/dev/null
fi
"$binary" -V
echo SETUP_OK
