"""Replay parameterized, certified Flash borrower creations and complete loan histories."""
import argparse
import json
import subprocess
import sys

import flash_grant
from flash_compare import Replay
from run import intrinsic, isolated, toolchain
from v1 import POOL, SUPPLY, amount, chain, check_gas_schedule, words

sys.path.insert(0, str(toolchain.ROOT / "scripts"))
import allowance

MAX = 2**256 - 1
CASES = [
    (0, 100, 5, [1, 0, MAX]),                           # no permission
    (1, 1, 1, [1]),                                     # principal only
    (31, 100, 5, [31, 10, 19, 1]),                       # legacy history
    (256, 500, 1, [255, 1]),                            # single nonzero byte, shifted
    (2**128 + 1, 2_000, 3, [999, 1_000, 1_001]),        # premium changes at 1,000
    (MAX - 1, SUPPLY - 1, 1, [SUPPLY - 1, 1, 1]),       # finite, low cash
    (MAX, 1_000, 4, [1_001, 1_000, 1_002, 1, MAX]),     # unlimited, changing liquidity
    (MAX, 0, 0, []),                                     # zero transfers, no loans
]


def inputs(cases):
    """Extract exact frames, including gas budgets, from the proved Lean definitions."""
    module = "FormalEVM.Flash.Allowance.Anvil"
    subprocess.run(["lake", "build", module], check=True, cwd=toolchain.ROOT)
    # Only validated integers are interpolated into this local Lean program.
    args = ",".join(f"({x},{y},{json.dumps(requests)})" for _, x, y, requests in cases)
    program = f"""import {module}
open FormalEVM
#eval IO.println (toString ([Flash.init, Flash.code, Token.init, Token.code, Flash.Client.code,
  EVM.write 20 Flash.Anvil.sender.val, EVM.write 20 (Flash.Anvil.third Flash.Anvil.sender).val].map (List.map UInt8.toNat)))
def samples : List (Nat × Nat × List Nat) := [{args}]
#eval IO.println (toString (samples.map fun (x,y,requests) =>
  (Flash.Allowance.frames x y requests).map fun (i : World.Execution.Invocation) =>
    let f := i.frame
    [f.sender.val, f.owner.val, f.codeAt.val, f.value, f.readOnly.toNat, f.gas]
      ++ f.data.map UInt8.toNat))
"""
    run = subprocess.run(["lake", "env", "lean", "--stdin"], input=program,
                         text=True, stdout=subprocess.PIPE, cwd=toolchain.ROOT)
    if run.returncode:
        raise RuntimeError(f"Unable to extract Lean frames. {run.stdout}")
    raw = run.stdout
    binaries, frames = map(json.loads, raw.splitlines())
    return tuple(map(bytes, binaries)), frames


def create(c, image, runtime, cost, n, offset=54, limit=60_000):
    """Use a real nonce-2 creation, checking gas before and after the token call."""
    assert image[offset:] == runtime + n.to_bytes(32, "big")
    base = intrinsic(image) + 32_000 + 2 * ((len(image) + 31) // 32)
    addr, rc = flash_grant.deploy(c, image, runtime, cost, base + limit)
    trace = c.rpc.call("debug_traceTransaction", rc["transactionHash"],
                       {"tracer": "callTracer", "tracerConfig": {"withLog": True}})
    assert trace["type"] == "CREATE" and trace["to"] == addr
    assert trace["output"] == "0x" + runtime.hex()
    payment, = trace["calls"]
    assert (payment["type"], payment["from"], payment["to"]) == ("CALL", addr, c.asset)
    assert payment["input"] == c.data("approve", c.lender, n) and payment["output"] == words(1)
    assert int(payment["gas"], 16) == 30_000 and amount(payment) == (24_168 if n else 4_268)
    assert chain.logs(payment) == chain.logs(rc) == [c.event(c.asset, "Approval", [addr, c.lender], n)]
    c.state(addr, 0, 0, n, 0)
    return addr


def check_state(c, addr, expected):
    """Compare both ABI reads and physical token slots with the Lean projection."""
    pool, cash, n, fees = [expected[k] for k in ("pool", "borrower", "allowance", "fees")]
    c.state(addr, pool, cash, n, fees)

    def key(*values):
        return c.rpc.keccak(bytes.fromhex(words(*values)[2:]))

    for slot, value in [(key(c.lender, 0), pool), (key(addr, 0), cash), (key(c.lender, key(addr, 1)), n)]:
        assert c.rpc.call("eth_getStorageAt", c.asset, slot, "latest") == words(value)


def loan(c, addr, i, principal, before, expected):
    ok = expected["success"]
    fee = 1 + principal // 1_000
    logs, calls = c.record(i, ok, words(fee) if ok else "0x", "loan", addr, principal)
    check_state(c, addr, expected)
    if principal == 0:
        assert not ok and not calls
        return
    assert (calls[0]["type"], calls[0]["to"], calls[0]["input"], calls[0]["output"]) == (
        "STATICCALL", c.asset, c.data("balanceOf", c.lender), words(before["pool"]))
    if principal > before["pool"]:
        assert not ok and len(calls) == 1
        return
    assert [f["type"] for f in calls] == ["STATICCALL", "CALL", "CALL"] + ["STATICCALL"] * ok
    assert (calls[1]["to"], calls[1]["input"], calls[1]["output"]) == (
        c.asset, c.data("transfer", addr, principal), words(1))
    hook = calls[2]
    assert hook["to"] == addr and hook["input"] == c.data("onFlash", principal, fee)
    probe, *repays = hook["calls"]
    assert probe["type"] == "STATICCALL" and probe["to"] == c.lender
    assert probe["input"] == c.data("feesPaid") and probe["error"] == "execution reverted"
    assert not probe.get("output") and len(repays) == 1 + (before["allowance"] >= principal)
    for index, frame in enumerate(repays):
        due = principal if index == 0 else fee
        assert frame["to"] == c.lender and frame["input"] == c.data("repay", due)
        pull, = frame["calls"]
        assert pull["to"] == c.asset and pull["input"] == c.data("transferFrom", addr, c.lender, due)
        assert ("error" in pull) == (not ok and index + 1 == len(repays))
    if ok:
        assert (calls[-1]["to"], calls[-1]["input"], calls[-1]["output"]) == (
            c.asset, c.data("balanceOf", c.lender), words(expected["pool"]))
        assert logs == [c.event(c.asset, "Transfer", [c.lender, addr], principal),
                        c.event(c.asset, "Transfer", [addr, c.lender], principal),
                        c.event(c.asset, "Transfer", [addr, c.lender], fee),
                        c.event(c.lender, "Settled", [addr], principal, fee)]


def replay(rpc, raw, frames, case, package):
    n, x, y, requests = case
    image, runtime = [bytes.fromhex(package[k]) for k in ("creation.hex", "runtime.hex")]
    record = json.loads(package["scenario.json"])
    assert (record["allowance"], record["pool"], record["borrower"], record["amounts"]) == case
    cost = record["gas"]
    c = Replay(rpc)
    assert c.owner == "0x" + raw[5].hex()
    assert runtime == raw[4]
    flash_grant.fixed_sites(c, *raw[:4])
    assert len(frames) == 2 + len(requests)
    c.script = frames.copy()
    assert len(image) == 208 and len(runtime) == 122
    addr = create(c, image, runtime, cost, n)
    assert addr == "0x" + raw[6].hex()
    c.provision(POOL, x)
    c.provision(addr, y)
    previous = dict(pool=x, borrower=y, allowance=n, fees=0)
    check_state(c, addr, previous)
    for i, (value, expected) in enumerate(zip(requests, record["receipts"], strict=True)):
        loan(c, addr, i, value, previous, expected)
        previous = expected
    assert not c.script
    print(json.dumps({"allowance": n, "pool": x, "borrower": y, "creationGas": cost,
                      "requests": requests, "loanGas": list(c.gas.values()),
                      "accepted": [r["success"] for r in record["receipts"]]}), flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--checked", action="store_true", help="also check each package certificate")
    parser.add_argument("values", type=int, nargs="*", metavar="NUMBER",
                        help="allowance pool borrower [amount ...]. Defaults to the boundary suite.")
    args = parser.parse_args()
    if args.values:
        if len(args.values) < 3 or any(v < 0 or v > MAX for v in args.values):
            parser.error("provide at least three uint256 values")
        n, x, y, *requests = args.values
        if x + y > SUPPLY:
            parser.error("initial balances exceed supply")
        cases = [(n, x, y, requests)]
    else:
        cases = [*CASES, allowance.inputs(toolchain.ROOT / "examples/flash/allowance.json")]
    toolchain.activate()
    raw, scripts = inputs(cases)
    build = allowance.checked if args.checked else allowance.package
    with chain.anvil() as rpc:
        check_gas_schedule(rpc)
        for case, frames in zip(cases, scripts, strict=True):
            with isolated(rpc):
                replay(rpc, raw, frames, case, build(*case))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run Python with assertions enabled.")
    main()
