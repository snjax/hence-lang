"""Compile indexed Nat fields from .hence and reject a getter reading another field."""
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

import auto
import verify_auto as check
from test_auto import trial
from test_auto_branches import ops
from backend.auto import compile_ast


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


def wrong_store_key(image):
    # The last store in lock copies the older of two saved field keys.
    # Take the other bank instead, without changing any load or arithmetic.
    instructions = list(ops(image.runtime, image.starts[3]))
    stores = [i for i, (_, op) in enumerate(instructions) if op == 0x55]
    assert len(stores) == 2
    pc, op = instructions[stores[-1]-1]
    assert 0x81 <= op <= 0x8f
    image.runtime = image.runtime[:pc] + bytes([op-1]) + image.runtime[pc+1:]


def check_bank_plan(package, raw, data):
    path = package / "plan.json"
    plan = json.loads(path.read_bytes())
    assert plan["banks"] == ["points", "locked"]
    old = {k: v for k, v in plan.items() if k != "banks"}
    path.write_bytes(check.obj(old))
    assert auto.previous(package).banks == ("points", "locked")
    assert check.checked_image(package, data).banks == ("points", "locked")
    for invalid in (None, {}, [], ["points"], ["points", "points"], ["points", "other"],
                    ["points", []], ["locked", "points", "third"]):
        path.write_bytes(check.obj(dict(plan, banks=invalid)))
        try:
            check.checked_image(package, data)
        except ValueError as error:
            assert "bank" in str(error)
        else:
            raise AssertionError(f"accepted invalid bank plan {invalid!r}")
    # A permutation is a valid proposal. Its certificate must still match
    # the code for the supplied source, including the two distinct getters.
    path.write_bytes(check.obj(dict(plan, banks=["locked", "points"])))
    reject_key(package, raw, data)
    path.write_bytes(check.obj(plan))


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
    reject_key(package, raw, data)


def reject_key(package, raw, data):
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
        points = check.ROOT / "examples/auto/Points.hence"
        locker = base / "Locker.hence"
        locker.write_bytes(LOCKER)
        for source, inputs in (
            (points, {"pointsOf": ["address"], "grant": ["address", "uint256"], "redeem": ["uint256"]}),
            (locker, {"pointsOf": ["address"], "lockedOf": ["address"],
                      "setPoints": ["uint256"], "lock": ["uint256"]}),
        ):
            package = auto.build(source, base / source.stem)
            raw = source.read_bytes()
            data = check.parse(raw)
            check.audit(package, raw, data)
            image = check.checked_image(package, data)
            # Each field read/update should calculate its address once. The
            # direct mode remains a candidate for rejection-heavy workloads.
            direct = compile_ast(data, early_exits=True)
            assert len(image.runtime) < len(direct.runtime)
            for built in (image, direct):
                body = [op for _, op in ops(built.runtime, min(built.starts))]
                assert body.count(0x54) == (3 if source == points else 4)
                expected = body.count(0x55) if built is direct else int(source == locker)
                assert body.count(0x1b) == body.count(0x54) + expected
            abi = json.loads((package / "abi.json").read_bytes())
            assert {m["name"]: [x["type"] for x in m["inputs"]] for m in abi} == inputs
            if source == locker:
                check_bank_plan(package, raw, data)
                wrong_bank(package, raw, data)
        trial(base / "bad-key", "Incorrect saved store key", LOCKER,
              fault=wrong_store_key, reject=True, reason="unsolved goals")
    print("Verified one and two Wallet fields, rejected incorrect bank reads and cached writes")


if __name__ == "__main__":
    main()
