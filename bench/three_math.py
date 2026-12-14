"""Bind D and y to a test image in Lean, then check answers and exact gas in Cancun."""
import argparse
from pathlib import Path
import re
from random import Random
import subprocess
import sys
import tempfile

from run import MAX, chain, check_gas_schedule, execute, intrinsic, toolchain, word

sys.path.insert(0, str(toolchain.ROOT))
sys.path.insert(0, str(toolchain.ROOT / "scripts"))
import checked
import verify
from backend import three_math as image


def inputs():
    rng = Random(313)
    for mode in (0, 1):
        for args in [(0, 0, 0, 0), (1, 1, 1, 1), (1, 0, 1, 1), (0, 2, 1, 0),
                     (1, 2, 0, 12), (0, 3, 7, 8), (MAX, 0, 0, 1),
                     (100, 100, 100, 300), (10**18, 1, 10**9, 100)]:
            yield *args, mode
        for boundary in (MAX//3, 1 << 128, MAX-1):
            for n in (boundary-1, boundary, boundary+1):
                for k in range(4):
                    words = [1, 1, 1, 10]
                    words[k] = n
                    yield *words, mode
        for _ in range(28):
            yield *(rng.getrandbits(rng.randrange(1, 257)) for _ in range(4)), mode
        for _ in range(28):
            x, y, z = (rng.randrange(1, 10**27) for _ in range(3))
            amp = rng.randrange(1, 1_000_000)
            yield (x, y, z, amp, mode) if not mode else (x, z, amp, x+y+z, mode)


def check(n):
    if not 0 <= n <= MAX:
        raise ValueError(n)
    return n


def reference(a, b, c, d, mode):
    """Independent integer recurrences with all historical intermediate bounds."""
    try:
        if mode == 0:
            start = check(a+b+c)
            if not start:
                return 0
            gain = check(3*d)
            fixed = check(gain * start)
            slope = check(gain - 1)
            factors = [check(3*n) for n in (a, b, c)]

            def update(v):
                partial = v
                for divisor in factors:
                    partial = check(partial*v)//divisor
                top = check(check(fixed+check(3*partial))*v)
                return top//check(check(slope*v)+check(4*partial))
        else:
            start = d
            gain = check(3*c)
            constant = d
            for n in (a, b, gain):
                constant = check(constant*d)//check(3*n)
            linear = check(check(a+b) + d//gain)

            def update(v):
                return check(check(v*v)+constant)//check(check(check(2*v)+linear)-d)
        u = start
        for _ in range(255):
            v = update(u)
            if abs(v-u) <= 1:
                return v
            u = v
        return u
    except (ValueError, ZeroDivisionError):
        return None


def compile_updates():
    """Compile only the bounded updates. The full routines prepare their own coefficients."""
    checked.build()
    folder = toolchain.ROOT / "examples/checked/solvers"
    updates = []
    for name in ("Invariant", "Reserve"):
        raw = (folder / f"{name}.fem").read_bytes()
        desc = checked.describe(raw, solver=True)
        updates.append(image.Update.compile(raw, desc, invariant=name == "Invariant"))
    return updates


def lean(code, labels, vectors, updates=None):
    # The same binding helper also works when these blocks are part of a
    # larger contract. The kernel checks the bytes before the meter is read.
    scope = "FormalEVM.ThreePool.Smoke"
    source = image.binding(scope, labels, updates=updates, runtime=code)
    d_bill = y_bill = ""
    if updates:
        d_bill = " (Auto.bill invUpdate)"
        y_bill = " (Auto.bill outUpdate)"
        source += f"\n#print axioms {scope}.compiled\nopen {scope}\n"
    args = ",\n  ".join(f"({x},{y},{z},{a},{mode})" for x, y, z, a, mode in vectors)
    source += f"""
open FormalEVM.ThreePool.Math FormalEVM.DSL.ThreePool.Math
def vectors : List (Nat × Nat × Nat × Nat × Nat) := [{args}]
#eval show IO Unit from do
  for (x,y,z,a,mode) in vectors do
    let (value,gas) := if mode = 0 then
      (getD ⟨x,y,z⟩ a, gasD {labels['getD']} {labels['getD.init']} {labels['reject']} ⟨x,y,z⟩ a{d_bill})
    else
      (solveY x y z a,gasY {labels['solveY']} {labels['reject']} x y z a{y_bill})
    IO.println ("result " ++ (value.map toString).getD "-" ++ " " ++ toString gas)
"""
    root = toolchain.ROOT
    target = "FormalEVM.ThreePool.Math.Auto" if updates else "FormalEVM.ThreePool.Math"
    subprocess.run(["lake", "build", target, "FormalEVM.IR.Checked.Cursor"], cwd=root, check=True)
    (root/".work").mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=root/".work") as temp:
        file = Path(temp)/"Smoke.lean"
        file.write_text(source)
        env = verify.environment(temp)
        run = subprocess.run(["lean", "--trust=0", f"--root={temp}", "-o", file.with_suffix(".olean"), file],
                             cwd=root, env=env, capture_output=True, text=True)
        if run.returncode:
            raise RuntimeError(run.stdout + run.stderr)
        if updates:
            found = re.findall(r"^'FormalEVM.ThreePool.Smoke.compiled' depends on axioms: \[([^\]]*)\]$",
                               run.stdout, re.M)
            if len(found) != 1 or set(found[0].split(", ")) - verify.ALLOWED:
                raise RuntimeError("Unexpected dependencies in the linked certificate\n" + run.stdout[:1000])
            replay = subprocess.run(["leanchecker", "-v", "Smoke"], cwd=root, env=env,
                                    capture_output=True, text=True)
            if replay.returncode or "replaying Smoke" not in replay.stdout.splitlines():
                raise RuntimeError(replay.stdout + replay.stderr)
    rows = [line.split() for line in run.stdout.splitlines() if line.startswith("result ")]
    return [(None if n == "-" else int(n), int(gas)) for _, n, gas in rows]


def run(updates=None):
    code, labels = image.sample(updates)
    vectors = list(inputs())
    meter = lean(code, labels, vectors, updates)
    print("Anvil", toolchain.activate()["anvil"], "D and y fragment bytes",
          labels["solveY"]-labels["getD"], labels["reply"]-labels["solveY"])
    costs = {(m, good): [] for m in (0, 1) for good in (False, True)}
    with chain.anvil() as rpc:
        check_gas_schedule(rpc)
        target = "0x" + "00"*18 + "feed"
        sender = rpc.call("eth_accounts")[0]
        rpc.call("anvil_setCode", target, "0x"+code.hex())
        assert rpc.call("eth_getCode", target, "latest") == "0x"+code.hex()
        for args, (result, gas) in zip(vectors, meter, strict=True):
            assert result == reference(*args), (args, result)
            data = b"".join(word(n) for n in args)
            good = result is not None
            # The test wrapper costs 48 before the entry. After the solver,
            # it checks the preserved sentinel and returns a word or reverts.
            budget = intrinsic(data) + 48 + gas + (33 if good else 5)
            tx = {"from": sender, "to": target, "data": "0x"+data.hex(), "gas": hex(budget)}
            receipt = execute(rpc, tx, (good, "0x"+word(result).hex() if good else "0x"))
            assert int(receipt["gasUsed"], 16) == budget, (args, receipt)
            costs[args[-1], good].append(gas)
    for (mode, good), fees in costs.items():
        print("y" if mode else "D", len(fees), "successes" if good else "reverts",
              "fragment gas", min(fees), "..", max(fees))
    return costs


def compare():
    before = run()
    after = run(compile_updates())
    for mode, success in before:
        pairs = list(zip(before[mode, success], after[mode, success], strict=True))
        saved = [a-b for a, b in pairs]
        print("y" if mode else "D", "success" if success else "revert",
              "cheaper", sum(n > 0 for n in saved), "equal", saved.count(0),
              "dearer", sum(n < 0 for n in saved), "gas saved", min(saved), "..", max(saved))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("run without Python -O")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--auto", action="store_true", help="replay and compare the .fem replacements")
    if parser.parse_args().auto:
        compare()
    else:
        run()
