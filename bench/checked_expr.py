"""Replay two schedules per checked expression and measure real Cancun transactions."""
import argparse
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

from run import MAX, chain, check_gas_schedule, execute, intrinsic, isolated, toolchain, word

sys.path.insert(0, str(toolchain.ROOT / "scripts"))
import checked

RESULT = toolchain.ROOT / "bench/results/checked.tsv"
D = 3 * 10**18
H = 1 << 128


def fit(x):
    if not 0 <= x <= MAX:
        raise ArithmeticError
    return x


def next_d(a, b, c, u, v, d):
    p = d
    for scale in (a, b, c):
        p = fit(p * d) // scale
    return fit(fit(u + fit(3 * p)) * d) // fit(fit(v * d) + fit(4 * p))


def next_y(b, c, d, y):
    return fit(fit(y * y) + c) // fit(fit(fit(2 * y) + b) - d)


# References independent of the expression parser and scheduler.
CASES = {
    "NextD": (next_d, [
        (300, 300, 300, 90000, 299, 300), (D, D, D, 900*D, 899, D),
        (90, 300, 840, 246000, 599, 410), (0, 2, 3, 5, 7, 1),
        (2, 0, 3, 5, 7, 1), (2, 3, 0, 5, 7, 1), (1, 1, 1, 0, 0, 0),
        (1, 1, 1, 1, 1, H), (2, 2, 2, MAX, 1, 2), (2, 2, 2, 3, MAX, 2)]),
    "NextY": (next_y, [
        (200, 100, 300, 125), (D, D*D, D, D), (55, 17, 84, 37),
        (1, 0, 3, 1), (0, 1, 4, 1), (1, 1, 1, H),
        (1, MAX, 1, 2), (MAX, 1, 2, 1)]),
    "Split": (lambda q, bp: fit(q * bp) // 10000, [
        (1200, 333), (MAX, 1), (MAX, 0), (MAX // 10000, 10000),
        (MAX // 10000 + 1, 10000), (H, H)]),
    "Ratio": (lambda x, y, k: fit(fit(x*y) // fit(x+y) * k), [
        (9, 12, 3), (H-1, H, 1), (0, MAX, MAX), (0, 0, 1),
        (MAX, 1, 0), (MAX, 2, 0), (4, 4, MAX)]),
    "Spread": (lambda x, y: fit(fit(x-y)**2), [
        (29, 12), (MAX, MAX), (H-1, 0), (0, 1), (H, 0)]),
    "Square": (lambda x, y: fit(fit(x+y)**2), [
        (8, 9), (0, 0), (H-2, 1), (MAX, 1), (H-1, 1)]),
}


def requests(name, selector):
    ref, vectors = CASES[name]
    data = [selector + b"".join(map(word, args)) for args in vectors]
    for raw, args in zip(data, vectors):
        try:
            y = ref(*args)
        except ArithmeticError:
            yield "fault", raw, 0, None
        else:
            yield "success", raw, 0, y
    x = data[0]
    yield "success", x + bytes.fromhex("abcd00"), 0, ref(*vectors[0])
    for raw, value in [(x[:-1], 0), (b"", 0), (x[:3], 0), (x, 1),
                       (bytes([x[0] ^ 1]) + x[1:], 0)]:
        yield "abi", raw, value, None


def lean_bills(source, plan, requests, *, solver=False, prepared=False, pipeline=False):
    """Compute the exact bill used by Certified.source on every input."""
    cases = ",".join(f"⟨{list(data)},{n}⟩" for _, data, n, _ in requests)
    module = "Solver" if solver else "Contract"
    profile = "Checked.Solver" if solver else "Checked"
    parser, typ, hint = profile, "List IR.Checked.Step", checked.hint
    if prepared:
        module, profile = "Prepared.Contract", "Checked.Prepared"
        parser, typ, hint = "Source.Prepared", "IR.Checked.Prepared.Plan", checked.prepared_hint
    if pipeline:
        module, profile = "Pipeline.Contract", "Checked.Pipeline"
        parser, typ, hint = "Source.Pipeline", "IR.Checked.Pipeline.Plan", checked.pipeline_hint
    code = f"""import FormalEVM.IR.Checked.{module}
open FormalEVM
{checked.SETTINGS}
def inputs : List EVM.Input := [{cases}]
#eval show IO Unit from do
  let .ok s := DSL.{parser}.parse {list(source)} | throw (IO.userError "source")
  let plan : {typ} := {hint(plan)}
  for input in inputs do
    let b := IR.{profile}.bill s plan input
    IO.println (toString b.cost ++ " " ++ toString b.reverted ++ " " ++ toString (EVM.read 32 b.data))
"""
    with TemporaryDirectory(dir=checked.WORK) as tmp:
        path = Path(tmp) / "Bill.lean"
        path.write_text(code)
        result = subprocess.run(["lean", path], text=True, cwd=checked.ROOT,
                                env=checked.verify.environment(tmp), stdout=subprocess.PIPE)
        if result.returncode:
            raise ValueError(result.stdout)
        output = result.stdout
    bills = []
    for line, (_, _, _, expected) in zip(output.splitlines(), requests, strict=True):
        fee, revert, value = line.split()
        assert revert == str(expected is None).lower() and int(value) == (expected or 0), (line, expected, output)
        bills.append(int(fee))
    return bills


def prepare(path, mode, packages, *, solver=False):
    source = path.read_bytes()
    proposed = checked.propose(source, checked.describe(source, solver=solver), optimize=mode == "opt")
    if packages is None:
        return checked.check(source, proposed, solver=solver)
    folder = packages / mode / path.stem
    saved = {k: (folder / k).read_bytes().decode() for k in checked.FILES}
    assert all(v == saved[k] for k, v in proposed.items())
    assert saved["Certificate.lean"] == checked.documents(source, saved, solver=solver)[0]
    return saved


def measure(rpc, path, pkg, *, solver=False, prepared=False, pipeline=False, requests_for=requests):
    init, runtime = (bytes.fromhex(pkg[f"{k}.hex"]) for k in ("creation", "runtime"))
    meter = checked.loads(pkg["meter.json"])
    abi, = checked.loads(pkg["abi.json"])
    assert abi["stateMutability"] == "pure" and abi["type"] == "function"
    assert [x["type"] for x in abi["outputs"]] == ["uint256"]
    args = [x["type"] for x in abi["inputs"]]
    assert args and args == ["uint256"] * len(args)
    selector = rpc.keccak((abi["name"] + "(" + ",".join(args) + ")").encode())[:10]
    assert int(selector, 16) == meter["selector"]
    cases = list(requests_for(path.stem, bytes.fromhex(selector[2:])))
    assert len(cases[0][1]) == 4 + 32 * len(args)
    fees = lean_bills(path.read_bytes(), pkg["plan.json"], cases, solver=solver, prepared=prepared, pipeline=pipeline)
    base = {"from": rpc.call("eth_accounts")[0], "gas": hex(1_000_000)}
    create = dict(base, data="0x" + init.hex())
    failed = execute(rpc, dict(create, value="0x1"), (False, "0x"))
    assert int(failed["gasUsed"], 16) == meter["creationIntrinsic"] + 20
    deployed = execute(rpc, create, (True, "0x" + runtime.hex()))
    assert int(deployed["gasUsed"], 16) == meter["deployment"]
    target = deployed["contractAddress"]
    assert rpc.call("eth_getCode", target, "latest") == "0x" + runtime.hex()
    groups = {"fault": [], "success": [], "abi": []}
    for (kind, data, value, expected), fee in zip(cases, fees, strict=True):
        tx = dict(base, to=target, value=hex(value), data="0x" + data.hex())
        raw = "0x" if expected is None else "0x" + word(expected).hex()
        receipt = execute(rpc, tx, (expected is not None, raw))
        used = int(receipt["gasUsed"], 16)
        assert used == intrinsic(data) + fee, (path, tx, used, fee)
        if kind == "success" and not groups["success"]:
            for cap in (used-1, used):
                edge = rpc.send(dict(tx, gas=hex(cap)))
                assert edge["status"] == hex(int(cap == used)) and int(edge["gasUsed"], 16) == cap
        groups[kind].append(fee)
    assert set(groups["abi"]) == {54}
    if solver or prepared or pipeline:
        return [len(init), len(runtime), meter["deployment"]], cases, fees
    assert set(groups["success"]) == {meter["successFrame"]}
    faults = groups["fault"]
    return [len(init), len(runtime), meter["deployment"], len(groups["success"]),
            meter["successFrame"], len(faults), min(faults), max(faults), len(groups["abi"]), 54]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    action = parser.add_mutually_exclusive_group(required=True)
    action.add_argument("--check", action="store_true")
    action.add_argument("--write", action="store_true")
    parser.add_argument("--packages", type=Path,
                        help="use already replayed base/NAME, opt/NAME packages, skipping certificate replay")
    args = parser.parse_args()
    if not __debug__:
        parser.error("assertions must be enabled")
    toolchain.activate()
    checked.build()
    rows = [["example", "mode", "init_B", "runtime_B", "deploy_gas", "successes", "success_frame",
             "faults", "fault_min", "fault_max", "abi_rejects", "abi_frame"]]
    with chain.anvil() as rpc:
        check_gas_schedule(rpc)
        for name in sorted(CASES):
            path = toolchain.ROOT / "examples/checked" / (name + ".fem")
            for mode in ("base", "opt"):
                pkg = prepare(path, mode, args.packages)
                with isolated(rpc):
                    result = measure(rpc, path, pkg)
                rows.append([name, mode, *result])
                print(*rows[-1], flush=True)
    report = "".join("\t".join(map(str, row)) + "\n" for row in rows)
    if args.write:
        RESULT.write_text(report)
    elif RESULT.read_text() != report:
        raise SystemExit(f"measurement differs from {RESULT}")


if __name__ == "__main__":
    main()
