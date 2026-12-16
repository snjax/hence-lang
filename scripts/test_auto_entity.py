"""Compile indexed Nat fields from .fem and reject a getter reading another field."""
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

import auto
import verify_auto as check
from test_auto_branches import ops


LOCKER = b"""contract Locker {
  entity Wallet(owner: address) {
    points: Nat
    locked: Nat
  }

  external view pointsOf(user: Wallet) = user.points
  external view lockedOf(user: Wallet) = user.locked

  external setPoints(amount: Nat) {
    let user = Wallet(msg.sender)
    user.points = amount
  }

  external lock(amount: Nat) {
    let user = Wallet(msg.sender)
    require amount <= user.points
    require amount <= (2^256 - 1) - user.locked
    user.points -= amount
    user.locked += amount
  }
}
"""


def wrong_bank(package, raw, data):
    # Change only the bank used for pointsOf. Keep the address argument,
    # dispatch and ABI checks intact. The other bank is a real field.
    image = check.checked_image(package, data)
    code = bytearray(image.runtime)
    start = image.starts[0]
    load = next(pc for pc, op in ops(code, start) if op == 0x54)
    key = b"\x60\x01\x60\xa0\x1b"  # 1 << 160
    pc, = [i for i, op in ops(code, start) if i < load and op == 0x60 and code.startswith(key, i)]
    code[pc+1] = 2

    # Rebuild the creation suffix and regenerate evidence from the modified
    # images. A stale proof, digest or installer must not explain the failure.
    init = check.literal(package, "creation.hex", 49152)
    assert init.endswith(image.runtime)
    for filename, buf in (("runtime.hex", code), ("creation.hex", init[:-len(code)] + code)):
        (package / filename).write_text(f"0x{buf.hex()}\n")
    check.evidence(package, raw, data, create=True)
    proc = subprocess.run(["lake", "env", "lean", "--trust=0", str(package / "AutoProof.lean")],
                          cwd=check.ROOT, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if proc.returncode != 1 or not any(s in proc.stdout for s in
                                      ("omega could not prove", "unsolved goals", "is not true")):
        raise AssertionError("expected Lean to reject an incorrect field key\n" + proc.stdout)


def main():
    check.WORK.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=check.WORK) as tmp:
        base = Path(tmp)
        points = check.ROOT / "examples/auto/Points.fem"
        locker = base / "Locker.fem"
        locker.write_bytes(LOCKER)
        for source, inputs in (
            (points, {"pointsOf": ["address"], "grant": ["address", "uint256"], "redeem": ["uint256"]}),
            (locker, {"pointsOf": ["address"], "lockedOf": ["address"],
                      "setPoints": ["uint256"], "lock": ["uint256"]}),
        ):
            package = auto.build(source, base / source.stem)
            check.verify(source, package)
            abi = json.loads((package / "abi.json").read_bytes())
            assert {m["name"]: [x["type"] for x in m["inputs"]] for m in abi} == inputs
        wrong_bank(base / "Locker", LOCKER, check.parse(LOCKER))
    print("Verified one and two Wallet fields, rejected pointsOf reading the locked bank")


if __name__ == "__main__":
    main()
