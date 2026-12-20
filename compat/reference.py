import filecmp
import os
from pathlib import Path
import re
import shutil
import subprocess

import pin as pinned


REPO = Path(__file__).resolve().parent.parent


def git_head(path):
    result = subprocess.run(
        ["git", "-C", path, "rev-parse", "--verify", "HEAD"], capture_output=True, text=True
    )
    return result.stdout.strip() if result.returncode == 0 else None


def check_reference(binary):
    found = shutil.which(binary or "tmux")
    if found is None:
        raise SystemExit(f"tmux executable not found: {binary or 'tmux'}")
    invocation = Path(found).absolute()
    executable = invocation.resolve()
    pinned.check()
    wanted, pin = pinned.read_pin()
    result = subprocess.run([invocation, "-V"], capture_output=True, text=True)
    version = result.stdout.strip()
    if result.returncode or version != f"tmux {wanted}":
        raise SystemExit(f"{executable} reports {version!r}, expected {'tmux ' + wanted!r}")

    record = executable.with_name(executable.name + ".commit")
    try:
        commit = record.read_text().strip()
    except FileNotFoundError:
        tree = Path.home() / "src/tmux"
        built = tree / "tmux"
        commit = git_head(tree) if built.is_file() and filecmp.cmp(executable, built, shallow=False) else None
    if commit != pin:
        raise SystemExit(f"{executable}: tmux commit {commit or 'unknown'}, expected {pin} (record: {record})")

    repo_commit = git_head(REPO) if (REPO / ".git").exists() else os.environ.get("TMUXSPEC_REPO_COMMIT", "")
    if not re.fullmatch(r"[0-9a-f]{40}", repo_commit or ""):
        raise SystemExit("tmuxspec commit unknown: set TMUXSPEC_REPO_COMMIT when running a source copy without .git")
    return str(invocation), {"tmux": version, "tmux_commit": commit, "repo_commit": repo_commit}
