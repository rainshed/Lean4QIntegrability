"""Run a command without network access, and optionally without write access outside given directories.

Two things in the benchmark run code that is not trusted.  A solution is Lean
source, and compiling Lean runs what the source holds.  A prover is someone's
agent, and the benchmark requires it to work without network access.

macOS has `sandbox-exec`.  Linux needs `bwrap` (bubblewrap) and user namespaces.
"""

import os
import shutil
import subprocess
import sys
from pathlib import Path


def tool():
    """The sandbox tool of this system, or None."""
    if sys.platform == "darwin":
        return shutil.which("sandbox-exec")
    return shutil.which("bwrap")


def profile(writable, network):
    """A `sandbox-exec` profile.  A later rule overrides an earlier one."""
    rules = ["(version 1)", "(allow default)"]
    if not network:
        rules.append("(deny network*)")
    if writable is not None:
        quoted = " ".join(
            '(subpath "{}")'.format(str(path).replace("\\", "\\\\").replace('"', '\\"'))
            for path in ("/dev", *writable)
        )
        rules.append("(deny file-write*)")
        rules.append(f"(allow file-write* {quoted})")
    return "\n".join(rules)


def wrap(command, *, writable=None, network=False):
    """The command that runs `command` in the sandbox.

    `writable` lists the only directories it may write to; None leaves writing
    unrestricted.  Paths are resolved, because the sandbox sees through symbolic
    links.
    """
    found = tool()
    if not found:
        raise RuntimeError(
            "no sandbox on this system: macOS needs sandbox-exec, Linux needs bwrap"
        )
    if writable is not None:
        writable = [Path(os.path.realpath(path)) for path in writable]
    if sys.platform == "darwin":
        return [found, "-p", profile(writable, network), *map(str, command)]
    args = [found, "--die-with-parent"]
    if writable is None:
        args += ["--dev-bind", "/", "/"]
    else:
        args += ["--ro-bind", "/", "/", "--dev", "/dev", "--proc", "/proc"]
        for path in writable:
            args += ["--bind", str(path), str(path)]
    if not network:
        args.append("--unshare-net")
    return [*args, "--", *map(str, command)]


def works():
    """Whether the sandbox of this system can run a command at all."""
    try:
        return subprocess.run(wrap(["true"]), check=False, capture_output=True).returncode == 0
    except (RuntimeError, OSError):
        return False
