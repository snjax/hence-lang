"""Check the shared build lock across processes without starting Lean."""
import os
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
from unittest.mock import patch

import lake_build
import verify_fixed

sys.path.insert(0, str(lake_build.ROOT))
from backend import fixed


def main():
    with TemporaryDirectory() as tmp:
        root = Path(tmp)
        other = root / "other"
        other.mkdir()
        lake = root / "lake"
        # A real child tries the lock while the Python driver is waiting.
        # No timing thresholds or concurrent writes to the actual checkout.
        lake.write_text(f"""#!{sys.executable}
import fcntl, sys
from pathlib import Path
def status(directory):
    with (directory / ".lake/fem-build.lock").open("a") as handle:
        try:
            fcntl.flock(handle, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            return "locked"
        return "free"
print(status(Path.cwd()), status(Path(__file__).parent))
if "fail" in sys.argv:
    sys.exit(1)
""")
        lake.chmod(0o755)
        with patch.dict(os.environ, PATH=tmp), patch.object(fixed, "ROOT", root):
            assert fixed._lake("build", "Module") == "locked locked\n"
            assert verify_fixed.run(root, "build", "Another") == "locked locked\n"
            failed = lake_build.run(other, "build", "fail", capture_output=True)
            assert failed.returncode == 1 and failed.stdout == b"locked free\n"
            assert verify_fixed.run(other, "env", "lean") == "free free\n"
            assert fixed._lake("env", "lean", "--stdin", source="") == "free free\n"


if __name__ == "__main__":
    main()
