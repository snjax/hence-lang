"""Exercise cache locks in real processes without starting Lean."""
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
import fcntl
import os
from pathlib import Path
import socket
import sys
from tempfile import TemporaryDirectory
from threading import Event
from unittest.mock import patch

import lake_build
import verify_fixed

sys.path.insert(0, str(lake_build.ROOT))
from backend import fixed


def concurrency(root):
    # Each child signals when running and then waits for its own release.
    reader = "import os, sys; fd=int(sys.argv[1]); os.write(fd,b'r'); os.read(fd,1)"
    blocked = Event()
    flock = fcntl.flock

    def observe(lock, mode):
        if mode == fcntl.LOCK_EX:
            try:
                flock(lock, mode | fcntl.LOCK_NB)
            except BlockingIOError:
                blocked.set()
            else:
                raise AssertionError("writer started while both readers were running")
        flock(lock, mode)

    with ThreadPoolExecutor(max_workers=3) as pool, patch.object(fcntl, "flock", observe):
        a, b = socket.socketpair()
        with a, b:
            a.settimeout(15)
            fd = b.fileno()
            readers = [pool.submit(lake_build.read, [sys.executable, "-c", reader, str(fd)],
                                   pass_fds=(fd,), cwd=root, check=True) for _ in range(2)]
            try:
                assert a.recv(1) == a.recv(1) == b"r"
                writer = pool.submit(lake_build.run, root, "build", "Module", capture_output=True)
                assert blocked.wait(15)
                a.sendall(b"1")
                done, pending = wait(readers, timeout=15, return_when=FIRST_COMPLETED)
                assert len(done) == 1 and not writer.done()
                done.pop().result()
                a.sendall(b"2")
                pending.pop().result(timeout=15)
                assert writer.result(timeout=15).returncode == 0
            finally:
                a.shutdown(socket.SHUT_WR)


def main():
    with TemporaryDirectory() as tmp:
        root = Path(tmp)
        other = root / "other"
        other.mkdir()
        lake = root / "lake"
        # Probe from a separate process while the driver is waiting.
        lake.write_text(f"""#!{sys.executable}
import fcntl, sys
from pathlib import Path
def status(directory):
    with (directory / ".lake/fem-build.lock").open("a") as handle:
        for mode, state in [(fcntl.LOCK_SH, "writer"), (fcntl.LOCK_EX, "reader")]:
            try:
                fcntl.flock(handle, mode | fcntl.LOCK_NB)
            except BlockingIOError:
                return state
        return "free"
print(status(Path.cwd()), status(Path(__file__).parent))
if "fail" in sys.argv:
    sys.exit(1)
""")
        lake.chmod(0o755)
        with patch.dict(os.environ, PATH=tmp), patch.object(fixed, "ROOT", root), \
                patch.object(verify_fixed, "ROOT", root):
            assert fixed._lake("build", "Module") == "writer writer\n"
            assert verify_fixed.run(root, "build", "Another") == "writer writer\n"
            failed = lake_build.run(other, "build", "fail", capture_output=True)
            assert failed.returncode == 1 and failed.stdout == b"writer free\n"
            assert lake_build.run(other, "env", capture_output=True).stdout == b"free free\n"
            assert verify_fixed.run(other, "env", "leanchecker") == "reader reader\n"
            assert fixed._lake("env", "lean", "--stdin", source="") == "reader reader\n"
            concurrency(root)


if __name__ == "__main__":
    main()
