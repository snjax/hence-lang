"""Read an exact Checked DSL byte string with the Lean frontend."""
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from scripts import lake_build

ROOT = Path(__file__).resolve().parents[1]


def describe(source, *, solver=False):
    with TemporaryDirectory() as folder:
        f = Path(folder) / "source.hence"
        f.write_bytes(source)
        command = ["lean", "--run", "scripts/CheckedSource.lean", f]
        if solver:
            command.append("solver")
        env = dict(os.environ, LEAN_PATH=str(ROOT / ".lake/build/lib/lean"))
        return json.loads(lake_build.read(command, cwd=ROOT, env=env,
                                          check=True, stdout=subprocess.PIPE).stdout)
