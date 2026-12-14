"""Compare lender builds with identical token and borrower bytecode on Cancun."""
import argparse
import json

import flash_grant
from flash import BORROWER, Image, OPS, borrower
from run import intrinsic, isolated, toolchain
from v1 import A, BACKEND, POOL, SUPPLY, Chain, amount, chain, check_gas_schedule, digest, hexfile, words

HERE = toolchain.HERE
TABLE = HERE / "results/flash.tsv"
RAW = HERE / "results/flash-configs.json"
ABI = ["feesPaid()", "loan(address,uint256)", "repay(uint256)"]
FAMILIES = ["candidate", "solc", "solar", "lithe"]
SIZES = [999, 1000, 1001, 2000]
CASES = {
    "demo": ["loan31.denied", "loan10", "loan19", "loan1.denied"],
    "read": ["initial", "final"],
    "fee": list(map(str, SIZES)),
    "denied": ["idleRepay", "zero", "tooLarge", "zeroAddress", "underpaid", "refusal", "dirty"],
    "extra": ["surplus"],
}


def normalized(trace):
    """Compare all nested calls, including reverted ones. Gas varies by implementation."""
    return [{**{k: v for k, v in frame.items() if k not in ("gas", "gasUsed", "calls")},
             "calls": normalized(frame.get("calls", []))} for frame in trace]


class Trace(Chain):
    lender, asset = POOL, A

    def __init__(self, rpc):
        super().__init__(rpc)
        for sig in ABI + ["onFlash(uint256,uint256)", "Underpaid(uint256,uint256)"]:
            self.ids[sig.split("(")[0]] = rpc.keccak(sig.encode())[:10]
        for sig in ["Approval(address,address,uint256)", "Settled(address,uint256,uint256)"]:
            self.events[sig.split("(")[0]] = rpc.keccak(sig.encode())
        self.selectors = {sig: self.ids[sig.split("(")[0]][2:] for sig in ABI}
        self.gas, self.outputs = {}, {}
        self.script = []

    def transaction(self, target, data):
        raw = bytes.fromhex(data[2:])
        gas = 165_000
        if self.script:
            sender, owner, code, value, static, gas, *payload = self.script.pop(0)
            assert [sender, owner, code, value, static] == [
                int(self.owner, 16), int(target, 16), int(target, 16), 0, 0]
            assert bytes(payload) == raw
        return dict(self.tx(target, data), gas=hex(gas + intrinsic(raw)))

    def record(self, key, ok, reply, name, *args):
        assert key not in self.gas
        data = self.data(name, *args)
        tx = self.transaction(self.lender, data)
        assert self.rpc.query(tx) == (ok, reply), (key, self.rpc.query(tx))
        receipt = self.rpc.send(tx)
        assert receipt["status"] == hex(int(ok))
        trace = self.rpc.call("debug_traceTransaction", receipt["transactionHash"], {"tracer": "callTracer"})
        assert trace.get("output", "0x") == reply
        assert trace.get("error") == (None if ok else "execution reverted")
        logs, calls = chain.logs(receipt), trace.get("calls", [])
        if not ok or name == "feesPaid":
            assert not logs
        self.gas[key] = amount(receipt)
        self.outputs[key] = (logs, normalized(calls))
        return logs, calls

    def state(self, addr, cash, funds, allowance, fees):
        self.views([(self.asset, "allowance", [addr, self.lender], allowance), (self.asset, "balanceOf", [self.lender], cash),
                    (self.asset, "balanceOf", [addr], funds), (self.lender, "feesPaid", [], fees)])
        assert self.rpc.call("eth_getStorageAt", self.lender, words(0), "latest") == words(fees)

    def provision(self, addr, n):
        tx = self.transaction(self.asset, self.data("transfer", addr, n))
        receipt = self.rpc.send(tx)
        assert receipt["status"] == "0x1"
        trace = self.rpc.call("debug_traceTransaction", receipt["transactionHash"], {"tracer": "callTracer"})
        assert trace["output"] == words(1) and not trace.get("error") and not trace.get("calls")
        assert chain.logs(receipt) == [self.event(self.asset, "Transfer", [self.owner, addr], n)]


class Replay(Trace):
    def loan(self, key, addr, principal, ok):
        fee = 1 + principal // 1000
        logs, calls = self.record(key, ok, words(fee) if ok else "0x", "loan", addr, principal)
        assert [f["type"] for f in calls] == ["STATICCALL", "CALL", "CALL"] + ["STATICCALL"] * ok
        for frame in [calls[0]] + ([calls[-1]] if ok else []):
            assert frame["input"] == self.data("balanceOf", POOL) and frame["to"] == A
        assert calls[1]["to"] == A and calls[1]["input"] == self.data("transfer", addr, principal)
        hook = calls[2]
        assert hook["to"] == addr and hook["input"] == self.data("onFlash", principal, fee)
        probe, *repays = hook["calls"]
        assert probe["type"] == "STATICCALL" and probe["input"] == self.data("feesPaid")
        assert probe["error"] == "execution reverted" and not probe.get("output")
        assert len(repays) == (1 if key == "loan1.denied" else 2)
        for i, frame in enumerate(repays):
            n = principal if i == 0 else fee
            assert frame["to"] == POOL and frame["input"] == self.data("repay", n)
            pull, = frame["calls"]
            assert pull["to"] == A and pull["input"] == self.data("transferFrom", addr, POOL, n)
            assert ("error" in pull) == (not ok and i+1 == len(repays))
        if ok:
            assert logs == [self.event(A, "Transfer", [POOL, addr], principal),
                            self.event(A, "Transfer", [addr, POOL], principal),
                            self.event(A, "Transfer", [addr, POOL], fee),
                            self.event(POOL, "Settled", [addr], principal, fee)]

    def admission(self, addr):
        """Unmetered probes for the three entry points, idle and inside onFlash."""
        OPS.setdefault("STATICCALL", 0xfa)
        # CALLDATACOPY is a raw opcode, not a literal PUSH. Keep this wrapper
        # independent of the compiler by spelling its bytes directly.
        wrapper = "0x365f5f375f5f365f610100620186a0fa5000"

        def simulate(target, data, address, code):
            return self.rpc.call("debug_traceCall", self.tx(target, data), "latest",
                {"tracer": "callTracer", "stateOverrides": {address: {"code": code}}})

        for data, error in [(self.data("feesPaid"), None),
                            (self.data("loan", addr, 10), "StateChangeDuringStaticCall"),
                            (self.data("repay", 1), "execution reverted")]:
            call, = simulate(BORROWER, data, BORROWER, wrapper)["calls"]
            assert call["to"] == POOL and call["type"] == "STATICCALL" and not call.get("calls")
            assert call.get("error") == error, call
            assert call.get("output", "0x") == ("0x" if error else words(0))

        # An alternate client attempts both an ordinary and a static read,
        # a nested loan and a static repayment. Every visit must stop in the
        # lender. The alternate client then returns false to cancel the loan.
        client = Image()
        for method, size, op in [("feesPaid", 4, "CALL"), ("feesPaid", 4, "STATICCALL"),
                                 ("loan", 68, "CALL"), ("repay", 36, "STATICCALL")]:
            client.emit(f"{self.ids[method]} 0 STORE 20 32 STORE 1 64 STORE")
            value = "0" if op == "CALL" else ""
            client.emit(f"0 0 {size} 28 {value} 256 30000 {op} POP")
        client.emit("0 0 STORE 32 0 RETURN")
        trace = simulate(POOL, self.data("loan", BORROWER, 10), BORROWER, "0x"+client.link().hex())
        assert trace.get("error") == "execution reverted"
        hook = trace["calls"][2]
        assert hook["to"] == BORROWER and hook["output"] == words(0)
        assert [(visit["type"], visit.get("error")) for visit in hook["calls"]] == [
            ("CALL", "execution reverted"), ("STATICCALL", "execution reverted"),
            ("CALL", "execution reverted"), ("STATICCALL", "StateChangeDuringStaticCall")]
        for visit in hook["calls"]:
            assert visit["to"] == POOL and not visit.get("calls") and not visit.get("output")

    def demo(self, raw, frames):
        # Nonce 2 produces the actual borrower address proved by Anvil.address.
        addr = flash_grant.actual(self, raw[4], raw[5])
        assert addr == "0x" + raw[7].hex()
        self.script = frames.copy()
        self.provision(POOL, 100)
        self.provision(addr, 5)
        self.state(addr, 100, 5, 31, 0)
        self.admission(addr)
        # Exercise the overflow guard with all subcalls succeeding. This slot
        # is injected only for the probe. The measured history starts at zero.
        with isolated(self.rpc):
            high = 2**256 - 1
            self.rpc.call("anvil_setStorageAt", POOL, words(0), words(high))
            data = self.data("loan", addr, 10)
            tx = self.tx(POOL, data)
            trace = self.rpc.call("debug_traceCall", tx, "latest", {"tracer": "callTracer"})
            assert trace.get("error") == "execution reverted" and not trace.get("output")
            assert len(trace["calls"]) == 4 and all("error" not in f for f in trace["calls"])
            assert self.rpc.send(tx)["status"] == "0x0"
            self.state(addr, 100, 5, 31, high)
        self.state(addr, 100, 5, 31, 0)
        self.check_abi("feesPaid")
        self.check_abi("loan", addr, 10)
        dirty = self.data("loan", int(addr, 16)+(1 << 160), 10)
        assert self.rpc.query(self.tx(POOL, dirty)) == (False, "0x")
        for n, ok, limit, fees in [(31, False, 31, 0), (10, True, 20, 1),
                                    (19, True, 0, 2), (1, False, 0, 2)]:
            self.loan(f"loan{n}" + ("" if ok else ".denied"), addr, n, ok)
            self.state(addr, 100+fees, 5-fees, limit, fees)
        assert not self.script
        assert not self.record("final", True, words(2), "feesPaid")[1]

    def fee_steps(self, runtime):
        # Separate fixture for fee thresholds. Pre-approve exactly the sum.
        self.install(BORROWER, runtime)
        allowance = sum(n + 1 + n//1000 for n in SIZES)
        base = self.rpc.keccak(bytes.fromhex(words(BORROWER, 1)[2:]))
        slot = self.rpc.keccak(bytes.fromhex(words(POOL, base)[2:]))
        self.rpc.call("anvil_setStorageAt", A, slot, words(allowance))
        self.provision(POOL, 2000)
        self.provision(BORROWER, 10)
        self.state(BORROWER, 2000, 10, allowance, 0)
        fees = 0
        for n in SIZES:
            self.loan(str(n), BORROWER, n, True)
            fee = 1 + n//1000
            fees += fee
            allowance -= n + fee
            self.state(BORROWER, 2000+fees, 10-fees, allowance, fees)
        assert allowance == 0

    def alternate(self):
        self.provision(POOL, 100)
        self.provision(BORROWER, 5)
        for name, args in [("idleRepay", ("repay", 1)), ("zero", ("loan", BORROWER, 0)),
                           ("tooLarge", ("loan", BORROWER, 101)), ("zeroAddress", ("loan", 0, 1))]:
            _, calls = self.record(name, False, "0x", *args)
            expected = []
            if name in {"tooLarge", "zeroAddress"}:
                expected.append(("STATICCALL", A, self.data("balanceOf", POOL), False))
            if name == "zeroAddress":
                expected.append(("CALL", A, self.data("transfer", 0, 1), True))
            assert [(c["type"], c["to"], c["input"], "error" in c) for c in calls] == expected
            self.state(BORROWER, 100, 5, 0, 0)
        for name, payment, accepted in [("underpaid", 30, 1), ("refusal", 31, 0),
                                        ("dirty", 31, 2), ("surplus", 33, 1)]:
            self.install(BORROWER, bytes.fromhex(borrower(self, payment, accepted)[2:]))
            success = name == "surplus"
            reply = (self.data("Underpaid", 100, 101) if name == "underpaid" else
                     words(1) if success else "0x")
            logs, calls = self.record(name, success, reply, "loan", BORROWER, 30)
            probe, approve, left, right = calls[2]["calls"]
            assert probe["type"] == "STATICCALL" and probe["error"] == "execution reverted"
            assert approve["input"] == self.data("approve", POOL, payment)
            assert left["input"] == self.data("repay", payment//2)
            assert right["input"] == self.data("repay", payment-payment//2)
            if success:
                assert logs == [self.event(A, "Transfer", [POOL, BORROWER], 30),
                                self.event(A, "Approval", [BORROWER, POOL], 33),
                                self.event(A, "Transfer", [BORROWER, POOL], 16),
                                self.event(A, "Transfer", [BORROWER, POOL], 17),
                                self.event(POOL, "Settled", [BORROWER], 30, 1)]
                self.state(BORROWER, 103, 2, 0, 1)
            else:
                self.state(BORROWER, 100, 5, 0, 0)

    def measure(self, raw, frames, init, rt):
        _, deployment = self.deploy(init, rt)
        # One token deployment per variant. Replicate only its issuance slot.
        source, rc = flash_grant.deploy(self, *raw[2:4], 231_713, 231_713)
        assert chain.logs(rc) == [self.event(source, "Transfer", [0, self.owner], SUPPLY)]
        key = self.rpc.keccak(bytes.fromhex(words(self.owner, 0)[2:]))
        assert self.rpc.call("eth_getStorageAt", source, key, "latest") == words(SUPPLY)
        for address, code in [(POOL, rt), (A, raw[3])]:
            self.install(address, code)
            self.rpc.call("anvil_setNonce", address, "0x1")
        self.rpc.call("anvil_setStorageAt", A, key, words(SUPPLY))
        assert self.owner == "0x" + raw[6].hex()
        with isolated(self.rpc):
            self.demo(raw, frames)
        with isolated(self.rpc):
            self.fee_steps(raw[5])
        with isolated(self.rpc):
            assert not self.record("initial", True, words(0), "feesPaid")[1]
            self.alternate()
        return dict(deploy=deployment, init_bytes=len(init), runtime_bytes=len(rt),
                    init_sha256=digest(init), runtime_sha256=digest(rt), gas=self.gas)


def inputs():
    deps = [HERE / name for name in ["Flash.sol", "Flash.lithe", "flash_compare.py", "flash.py",
                                     "flash_grant.py", "v1.py", "run.py", "toolchain.py"]]
    deps += [BACKEND / name for name in ["flash.creation.hex", "flash.runtime.hex",
                                          "flash_client.runtime.hex", "token.runtime.hex",
                                          "token.creation.hex", "generate.py", "flash.py"]]
    deps += [toolchain.ROOT / "FormalEVM/Flash" / name for name in [
        "AnvilHistory.lean", "GrantCode.lean", "GrantAddress.lean", "GrantDemo.lean",
        "GrantPlay.lean", "GrantFunding.lean", "GrantSetup.lean", "Live.lean",
        "ClientCode.lean", "Code.lean", "LoanPaths.lean"]]
    deps += [toolchain.ROOT / "experiment/erc20/chain.py"]
    hashes = {str(p.relative_to(toolchain.ROOT)): digest(p.read_bytes()) for p in deps}
    return dict(hashes=hashes, fork="Cancun",
                tools={k: v[0] for k, v in toolchain.TOOLS.items()})


def benchmark():
    toolchain.activate()
    raw, frames = flash_grant.images()
    for code, name in zip([*raw[:4], raw[5]], ["flash.creation", "flash.runtime", "token.creation",
                                               "token.runtime", "flash_client.runtime"], strict=True):
        assert code == hexfile(BACKEND / (name + ".hex"))
    result = []
    with chain.anvil() as rpc:
        check_gas_schedule(rpc)
        builds = {raw[:2]: ["candidate"]}
        selectors = Replay(rpc).selectors
        for setting, (init, rt, ids) in toolchain.builds("Flash"):
            assert ids == selectors
            builds.setdefault((bytes.fromhex(init), bytes.fromhex(rt)), []).append(setting)
        reference = None
        for pair, settings in builds.items():
            with isolated(rpc):
                print("Checking", settings, flush=True)
                run = Replay(rpc)
                result.append(dict(settings=settings, **run.measure(raw, frames, *pair)))
                if reference is None:
                    reference = run.outputs
                for name in reference:
                    assert reference[name] == run.outputs[name], (name, reference[name], run.outputs[name])
                assert run.outputs.keys() == reference.keys()
    fingerprint = digest(json.dumps(reference, sort_keys=True).encode())
    return dict(inputs=inputs(), trace_sha256=fingerprint, builds=result,
                grant_init=raw[4].hex(), sender=raw[6].hex(), borrower=raw[7].hex(),
                history=[dict(gas=f[5], owner=f[1], data=bytes(f[6:]).hex()) for f in frames])


def report(snapshot):
    assert snapshot["inputs"] == inputs()
    assert len(bytes.fromhex(snapshot["trace_sha256"])) == 32
    assert snapshot["sender"] == "f39fd6e51aad88f6f4ce6ab8827279cfffb92266"
    assert snapshot["borrower"] == "9fe46736679d2d9a65f0992f2272de9f3c7fa6e0"
    addr = int(snapshot["borrower"], 16)
    client = hexfile(BACKEND / "flash_client.runtime.hex")
    init = bytes.fromhex(snapshot["grant_init"])
    assert len(init) == 174 and init.endswith(client)
    expected_history = [dict(gas=34500, owner=30, data="a9059cbb" + words(to, n)[2:])
                        for to, n in [(256, 100), (addr, 5)]]
    expected_history += [dict(gas=165000, owner=256, data="185cc751" + words(addr, n)[2:])
                         for n in (31, 10, 19, 1)]
    assert snapshot["history"] == expected_history
    builds = snapshot["builds"]
    expected = ["candidate", "lithe/prague"] + [f"{mode}/{n}"
        for mode in ("solc/legacy", "solc/viaIR", "solar/gas", "solar/size")
        for n in (1, 200, 10000, 1000000)]
    assert sorted(k for r in builds for k in r["settings"]) == sorted(expected)
    assert builds[0]["settings"] == ["candidate"] and builds[0]["deploy"] == 151_683
    for k, kind in [("init", "creation"), ("runtime", "runtime")]:
        code = hexfile(BACKEND / f"flash.{kind}.hex")
        assert builds[0][k + "_sha256"] == digest(code) and builds[0][k + "_bytes"] == len(code)
    for build in builds:
        for k in ("init", "runtime"):
            assert len(bytes.fromhex(build[k + "_sha256"])) == 32
        assert 0 < build["runtime_bytes"] < build["init_bytes"]
        assert build["deploy"] >= 53_000 + 200 * build["runtime_bytes"]
        assert len({s.split("/")[0] for s in build["settings"]}) == 1
        assert set(build["gas"]) == {name for group in CASES.values() for name in group}
        assert all(21000 < v < 190_000 for v in build["gas"].values())
    lines = [["group", "metric", *FAMILIES, "candidate_minus_best"]]

    def append(group, metric, fn):
        values = [min(fn(r) for r in builds if r["settings"][0].split("/")[0] == f) for f in FAMILIES]
        lines.append([group, metric, *values, values[0]-min(values[1:])])

    for metric in ("init_bytes", "runtime_bytes", "deploy"):
        append("lender", metric, lambda b: b[metric])
    for group, cases in CASES.items():
        if len(cases) > 1:
            append(group, "total", lambda b: sum(b["gas"][k] for k in cases))
        for name in cases:
            append(group, name, lambda b: b["gas"][name])
    return "".join("\t".join(map(str, row)) + "\n" for row in lines).encode()


def main():
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument("--offline", action="store_true", help="check numerical report without Anvil")
    modes.add_argument("--write", action="store_true", help="replace tables after a live run")
    args = parser.parse_args()
    source = json.loads(RAW.read_bytes()) if args.offline else benchmark()
    raw = (json.dumps(source, sort_keys=True, indent=2) + "\n").encode()
    table = report(json.loads(raw))
    if args.write:
        RAW.write_bytes(raw)
        TABLE.write_bytes(table)
    elif raw != RAW.read_bytes() or table != TABLE.read_bytes():
        raise SystemExit("Flash results differ from the checked-in snapshot.")
    print(table.decode(), end="")


if __name__ == "__main__":
    main()
