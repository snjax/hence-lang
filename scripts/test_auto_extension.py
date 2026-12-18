"""Require calldata extension invariance and exercise the actual bytecode checks."""
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

import auto
import auto_extension
import auto_proof
import lake_build
import verify_auto as check
from test_auto_uniform import ODD


COPY = b"""contract Echo {
  external pure echo(value: Nat) = value
}"""


def replay(folder, raw, data, image, *, reject=False):
    # Isolate the suffix certificate. A negative test must fail here even
    # when every ordinary postcondition and deployment proof is omitted.
    image.replay = None
    closed = "decide +kernel"
    parts = [*auto_proof.header(raw, data, image, closed),
             *auto_extension.certificate(data, image, closed), "end FormalEVM.Generated"]
    path = folder / "CheckSuffix.lean"
    path.write_text("\n".join(parts) + "\n")
    proc = lake_build.run(check.ROOT, "env", "lean", "--trust=0", str(path),
                          text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if reject:
        if proc.returncode != 1 or "TailCheck.check" not in proc.stdout or "decide" not in proc.stdout:
            raise AssertionError("expected Lean to reject calldata read\n" + proc.stdout)
    elif proc.returncode:
        raise AssertionError(proc.stdout)


def main():
    check.WORK.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=check.WORK) as tmp:
        root = Path(tmp)
        data = check.parse(COPY)
        auto.prepare(root, COPY, data)
        image = check.checked_image(root, data)
        # Exercise the mandatory Delivery binding for a successful request.
        check.audit(root, COPY, data, create=True)
        pc = image.starts[0]
        runtime = image.runtime
        assert runtime[pc:pc+3] == bytes.fromhex("600435")
        # PUSH1 5; CALLDATALOAD now reads just one byte too far.
        # PUSH0; POP; CALLDATASIZE can distinguish even an all-zero suffix.
        for instructions in ("600535", "5f5036"):
            image.runtime = runtime[:pc] + bytes.fromhex(instructions) + runtime[pc+3:]
            replay(root, COPY, data, image, reject=True)
        print("Rejected reads of the first extra byte and the actual length", flush=True)

        data = check.parse(ODD)
        for router in (None, "precheck"):
            auto.prepare(root, ODD, data, router=router)
            image = check.checked_image(root, data)
            assert image.preload and image.precheck == bool(router)
            replay(root, ODD, data, image)
        print("Proved both orders of the shared argument load and size check", flush=True)


if __name__ == "__main__":
    main()
