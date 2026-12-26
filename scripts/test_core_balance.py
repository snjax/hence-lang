"""The own balance: a package that verifies, and altered images that must not.

    python3 -B scripts/test_core_balance.py

The source is tests/core/small/Till.hence. `self.balance` is the balance at entry, with the payment.
Code that reads it again after a call gets another value, because the called contract may send ether
back. A test that pays an ordinary account does not notice this.

The payment is part of the balance at entry. The prover knows this, so a contract need not test it.
The images of tests/core/small/Tip.hence below are bytes of their own and not the output of the
compiler. They show that the prover uses the fact, and only for the balance at entry.

Code behind another version runs by DELEGATECALL and keeps the value of its caller. There the fact
holds because the first version spends nothing before it hands the call on. JarV2.hence uses this,
and a first version that sends the payment away before must not verify.
"""
import json
from pathlib import Path
import shutil
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "untrusted"))
from core_suite import DRIVER, accept, need, read_hex, reject, write_image

SOURCE = ROOT / "tests/core/small/Till.hence"
CONTROLS = {
    # SWAP1, SUB, PUSH0, SSTORE stores the old balance less the amount. SELFBALANCE, JUMPDEST, PUSH0,
    # SSTORE stores the balance after the call, for the same gas.
    "the balance read after the call": ("90035f55", "475b5f55", "take(address,uint256)"),
    # DUP2, SUB, PUSH0, MSTORE returns the balance without the payment.
    "the payment counted twice": ("81035f52", "81015f52", "put()"),
}

TIP = ROOT / "tests/core/small/Tip.hence"
# The code that copies the 78 bytes of the runtime, and the runtime. After the call it has the success of the call on the stack, and below that the
# balance at entry. {} decides whether it reverts. It stands for 4 bytes.
START = bytes.fromhex("34600d57604e8060115f395ff35b5f5ffd")
IMAGE = ("5f3560e01c630ed1db9f18604a576004358060a01c6044361017604a575f5c604a57476024358110604a57"
         "60015f5d5f5f5f5f602435865af115{}604a573490035f555f5f5d005b5f5ffd")
# None for an image that verifies, otherwise the reason why it must not.
PAID = {
    # Four times JUMPDEST: only a failed call reverts.
    "no test": ("5b5b5b5b", None),
    # CALLVALUE, DUP3, LT, OR: also a payment above the balance at entry, which cannot happen.
    "a test of the balance at entry": ("34821017", None),
    # JUMPDEST, JUMPDEST, SELFBALANCE, POP: the later balance is read, but decides nothing.
    "a balance after the call that is not used": ("5b5b4750", None),
    # JUMPDEST, ADDRESS, BALANCE, POP: older code reads its own balance in this way.
    "the own balance by its address": ("5b303150", None),
    # JUMPDEST, CALLER, BALANCE, POP: a specification has no word for the ether of others.
    "the balance of the caller": ("5b333150", "unsupported"),
    # CALLVALUE, SELFBALANCE, LT, OR: also a payment above the balance after the call. The call can
    # have spent the payment, so this can happen.
    "a test of the balance after the call": ("34471017", "condition"),
    # CALLVALUE, DUP3, GT, OR: right only if the payment is not below the balance at entry.
    "the test the wrong way round": ("34821117", "condition"),
}

JAR, JAR2 = (ROOT / f"tests/core/small/{name}.hence" for name in ("Jar", "JarV2"))


def spender(runtime):
    """The first version, but it returns the payment to the caller before it does anything else."""
    # The front reads the version up to 34, calls the next one up to 56 and returns its answer from there on.
    first, second, rest = runtime[:34], runtime[34:56], runtime[56:]
    # CALL(gas, caller, callvalue, 0, 0, 0, 0), POP
    code = bytes.fromhex("5f5f5f5f34335af150") + first + b"\x60" + bytes([len(runtime)]) + b"\x56"
    code = code.ljust(56, b"\0") + rest + b"\x5b" + second
    # keeper = caller, then return the code
    start = bytes.fromhex("34601057335f5560") + bytes([len(code)]) + bytes.fromhex("8060145f395ff35b5f5ffd")
    return {"runtime": code, "creation": start + code}


def undefined(report):
    return any(r["kind"] == "undefined" for m in report["methods"] for r in m["reverts"])


def main():
    (ROOT / ".work").mkdir(exist_ok=True)
    with TemporaryDirectory(dir=ROOT / ".work", prefix="balance-") as tmp:
        good = Path(tmp) / "good"
        accept(DRIVER, "build", SOURCE, good)
        for k, (name, (old, new, method)) in enumerate(CONTROLS.items()):
            old, new = bytes.fromhex(old), bytes.fromhex(new)
            bad = Path(tmp) / f"bad{k}"
            shutil.copytree(good, bad)
            images = {}
            for image in ("runtime", "creation"):
                code = read_hex(bad / f"{image}.hex")
                need(code.count(old) == 1, f"'{name}' does not alter one place of the {image} code")
                images[image] = code.replace(old, new)
            write_image(bad, **images)
            reject(DRIVER, name, "verify", SOURCE, bad, reasons={"condition"}, methods=[method])
        built = Path(tmp) / "tip"
        accept(DRIVER, "build", TIP, built)
        report = accept(DRIVER, "verify", TIP, built)
        need(not undefined(report) and not report["premises"], "the payment is part of the balance at entry")
        hints = json.loads((built / "hints.json").read_text())
        for row in hints["methods"]:
            row["gas"]["max"] += 2700      # the images may be dearer than the output of the compiler, BALANCE counts 2,600
        (built / "hints.json").write_text(json.dumps(hints))
        for k, (name, (test, reason)) in enumerate(PAID.items()):
            image = Path(tmp) / f"tip{k}"
            shutil.copytree(built, image)
            code = bytes.fromhex(IMAGE.format(test))
            write_image(image, runtime=code, creation=START + code)
            if reason is None:
                accept(DRIVER, "verify", TIP, image)
            else:
                reject(DRIVER, name, "verify", TIP, image, reasons={reason}, methods=["pass(address,uint256)"])
        one, two, spent = (Path(tmp) / name for name in ("one", "two", "spent"))
        need(not undefined(accept(DRIVER, "build", JAR, one)), "a first version has the payment")
        report = accept(DRIVER, "build", JAR2, two, "--callee", JAR, one)
        need(not undefined(report) and not report["premises"], "a second version has the payment")
        shutil.copytree(one, spent)
        write_image(spent, **spender(read_hex(one / "runtime.hex")))
        late = "a first version that spends the payment"
        reject(DRIVER, late, "verify", JAR, spent, reasons={"condition"}, methods=[None], goal="prologue")
        reject(DRIVER, f"a second version behind {late}", "verify", JAR2, two, "--callee", JAR, spent,
               reasons={"callee"}, methods=[None], goal="prologue")
    wrong = 2 + len(CONTROLS) + sum(reason is not None for _, reason in PAID.values())
    print(f"balance: {4 + sum(reason is None for _, reason in PAID.values())} packages verified, {wrong} altered images rejected")


if __name__ == "__main__":
    main()
