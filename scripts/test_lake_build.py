"""Exercise cache locks in real processes without starting Lean."""
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
import fcntl
import os
from pathlib import Path
import socket
import sys
from tempfile import TemporaryDirectory
from threading import Event
from unittest import TestCase
from unittest.mock import patch

import lake_build
import link_proof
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


def frozen_controls(root):
    import check
    import check_fixed
    import compiler_regressions

    case = TestCase()
    names = ("conformance series payouts calls kernel queries mixed_queries choice_queries indexed_pair "
             "indexed_payout product_plan liquidity payout exchange imbalance deposit").split()
    with patch.object(check, "run") as run:
        check.fixed_suite()
    case.assertCountEqual([c.args for c in run.call_args_list],
                          [(sys.executable, "-B", "scripts/check_fixed.py", n) for n in names])

    typed = "errors error_bounds indexed_errors move_guards send_errors send_error_links".split()
    with patch.object(check, "run") as run, patch.object(compiler_regressions.lake_build, "build") as build:
        compiler_regressions.typed_error_suite()
    build.assert_called_once_with("Hence")
    case.assertCountEqual([c.args for c in run.call_args_list],
                          [(sys.executable, "-B", "scripts/check_fixed.py", n) for n in typed])
    with patch.object(check, "run") as run, \
            patch.object(compiler_regressions.lake_build, "build", side_effect=RuntimeError), \
            case.assertRaises(RuntimeError):
        compiler_regressions.typed_error_suite()
    run.assert_not_called()

    lib = root / ".lake/build/lib/lean"
    mod = lib / "Hence/Pool.olean"
    mod.parent.mkdir(parents=True)
    lake = fixed.lake_build

    def probe(path, *, run_name):
        assert run_name == "__main__" and Path(path).is_file()
        flags = ["--linked"] if name in names and name != "liquidity" else []
        if name == "send_errors":
            flags = ["--liquidity"]
        assert sys.argv == [path, *flags]
        assert Path(path).name == f"test_fixed_{name}.py"
        assert fixed._lake("build", "Hence.Pool") == ""

    with patch.object(lake, "ROOT", root), \
            patch.object(lake, "lean_environment", return_value={"LEAN_PATH": str(lib)}), \
            patch.object(check_fixed.runpy, "run_path", probe):
        # The CLI and backend import the same file under different names.
        # Reuse one worker inside and outside the batch in both directions.
        with lake_build.ReplayPool(max_workers=1) as pool:
            with lake.prebuilt_imports():
                assert not lake_build.using_prebuilt_imports()  # another ROOT
                with patch.object(lake_build, "ROOT", root), case.assertRaises(FileNotFoundError):
                    pool.submit(lake_build.build, "Hence.Pool").result()
            assert not pool.submit(lake.using_prebuilt_imports).result()
            with patch.object(lake_build, "ROOT", root), \
                    patch.object(lake_build, "lean_environment", return_value={"LEAN_PATH": str(lib)}), \
                    lake_build.prebuilt_imports(), case.assertRaises(FileNotFoundError):
                pool.submit(fixed._lake, "build", "Hence.Pool").result()
            assert not pool.submit(lake.using_prebuilt_imports).result()
        name = names[0]
        with patch.object(sys, "argv", ["check_fixed.py", name]), case.assertRaises(FileNotFoundError):
            check_fixed.main()
        mod.touch()
        for name in names + typed:
            with patch.object(sys, "argv", ["check_fixed.py", name]):
                check_fixed.main()
        # A standalone build after the worker must still invoke Lake.
        assert fixed._lake("build", "Hence.Pool") == "writer writer\n"

    source = root / "Pool.lean"
    (root / "lakefile.toml").write_text('[[input_file]]\nname = "spec"\npath = "Pool.hence"\n')
    inputs = [source, root / "Pool.hence", root / "lean-toolchain", root / "lake-manifest.json"]
    for path in inputs:
        path.touch()
    with patch.object(check, "ROOT", root):
        for path in [*inputs, root / "lakefile.toml"]:
            before = check.build_inputs([source])
            check.unchanged(before)
            path.write_bytes(path.read_bytes() + b" ")
            with case.assertRaisesRegex(SystemExit, "changed during checks"):
                check.unchanged(before)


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
    with (directory / ".lake/hence-build.lock").open("a") as handle:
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
            with patch.object(link_proof, "ROOT", root):
                assert link_proof.run(root, "build", "Module") == "writer writer\n"
                assert link_proof.run(other, "--rehash", "--no-cache", "build") == "writer writer\n"
                assert link_proof.run(other, "env", "leanchecker", "StableLink") == "reader reader\n"
                assert link_proof.run(other, "env", "lean", "--trust=0") == "reader reader\n"
            assert fixed._lake("env", "lean", "--stdin", source="") == "reader reader\n"
            concurrency(root)
            frozen_controls(root)


if __name__ == "__main__":
    main()
