"""Plan-driven Inventory differential measurements on private Cancun Anvil."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
from tempfile import TemporaryDirectory

from run import MAX, chain, check_gas_schedule, execute, hexfile, isolated, toolchain, word


def raw(n):
    return "0x" + word(n).hex()


def selector(m):
    return m["selector"].to_bytes(4, "big")


def validate(plan, abi, rpc):
    slots = plan["slots"]
    layout = plan["layout"]
    assert slots and all(isinstance(k, str) for k in slots) and len(set(slots)) == len(slots)
    if "derived" in plan:
        assert "kept" not in plan and plan["derived"] in slots
        assert set(layout) == set(slots) - {plan["derived"]}
    elif plan.get("kept") is None:
        assert set(slots) == set(layout)
    else:
        assert len(slots) == 2 and plan["kept"] in slots and layout == {plan["kept"]: 0}
    assert all(type(k) is int and 0 <= k < 256 for k in layout.values())
    assert len(set(layout.values())) == len(layout)
    initial = dict(plan["initial"])
    assert len(initial) == len(plan["initial"]) and initial.keys() <= set(slots)
    assert all(type(n) is int for n in initial.values())
    assert plan["balances"] == [initial.get(k, 0) for k in slots]
    assert all(type(n) is int and 0 <= n <= MAX for n in plan["balances"])
    assert type(plan["total"]) is int and sum(plan["balances"]) == plan["total"] <= MAX
    specs = []
    methods = plan["methods"]
    assert methods and len(set(m["name"] for m in methods)) == len(methods)
    assert len(set(m["selector"] for m in methods)) == len(methods)
    assert sorted(plan["order"]) == sorted(m["name"] for m in methods)
    assert plan["router"] in ("standard", "guarded", "multiplied", "sized", "constant")
    for m in methods:
        assert re.fullmatch("[a-zA-Z_][a-zA-Z_0-9]*", m["name"]), m
        assert m["op"] in ("move", "read") and m["src"] in slots
        read = m["op"] == "read"
        assert read or (m["dst"] in slots and m["src"] != m["dst"])
        signature = m["name"] + ("()" if read else "(uint256)")
        assert m["signature"] == signature
        assert type(m["selector"]) is int
        assert int(rpc.keccak(signature.encode())[2:10], 16) == m["selector"]
        uint = [{"name": "", "type": "uint256"}]
        specs.append(dict(type="function", name=m["name"], inputs=[] if read else uint,
                          outputs=uint if read else [], stateMutability="view" if read else "nonpayable"))
    assert specs == plan["abi"] == abi


def sources(plan, layout):
    """Use the same physical slots or remove one and derive it from the fixed sum."""
    fields = {k: f"v{i}" for k, i in layout.items()}
    sol = ["// SPDX-License-Identifier: MIT", "pragma solidity >=0.8.34 <0.10.0;", "contract Reference {"]
    lithe = ['import "std/uint";', "storage is record {"]
    for i in range(max(layout.values(), default=-1) + 1):
        sol.append(f"  uint256 private v{i};")
        lithe.append(f"  v{i} : uint;")
    sol.append("  constructor() {")
    if layout:
        lithe.append("}")
    else:
        lithe.pop()
    lithe.append("deploy() is {")
    for k, n in plan["initial"]:
        if k in fields and n:
            sol.append(f"    {fields[k]} = {n};")
            lithe.append(f"  storage.{fields[k]} := {n};")
    sol.append("  }")
    lithe.append("}")
    total = str(plan["total"])
    s_derived, l_derived = total, total
    for field in fields.values():
        s_derived += " - " + field
        l_derived = f"Uint.wrappingSub({l_derived}, storage.{field})"
    for m in plan["methods"]:
        name, src = m["name"], m["src"]
        s_expr = fields.get(src, s_derived)
        l_expr = "storage." + fields[src] if src in fields else l_derived
        if m["op"] == "read":
            sol += [f"  function {name}() external view returns (uint256) {{",
                    f"    unchecked {{ return {s_expr}; }}", "  }"]
            lithe += [f"external view function {name}() : uint is {l_expr}"]
            continue
        dst = m["dst"]
        sol += [f"  function {name}(uint256 n) external {{", "    unchecked {",
                f"      uint256 x = {s_expr};", "      require(n <= x);"]
        lithe += [f"external function {name}(const n : uint) raises forwarded is {{",
                  f"  const x : uint := {l_expr};",
                  "  if n > x then { const reason : bytes := 0x; forward reason; }"]
        if src in fields:
            sol.append(f"      {fields[src]} = x - n;")
            lithe.append(f"  storage.{fields[src]} := Uint.wrappingSub(x, n);")
        if dst in fields:
            v = fields[dst]
            sol.append(f"      {v} += n;")
            lithe.append(f"  storage.{v} := Uint.wrappingAdd(storage.{v}, n);")
        sol += ["    }", "  }"]
        lithe.append("}")
    sol.append("}")
    return {"Reference.sol": "\n".join(sol) + "\n", "Reference.lithe": "\n".join(lithe) + "\n"}


def cases(plan):
    """Construct a feasible history, then decode each raw call against the Nat model."""
    methods = {selector(m): m for m in plan["methods"]}
    state = dict(zip(plan["slots"], plan["balances"]))
    history = []

    def call(tag, data, value=0):
        m = methods.get(data[:4])
        ok = not value and m is not None and (m["op"] == "read" or len(data) >= 36)
        output = "0x"
        group = "invalid"
        if ok:
            src = m["src"]
            if m["op"] == "read":
                group, output = "read", raw(state[src])
            else:
                amount = int.from_bytes(data[4:36], "big")
                ok = amount <= state[src]
                group = ("move" if amount else "zero") if ok else "insufficient"
                if ok:
                    state[src] -= amount
                    state[m["dst"]] += amount
        assert sum(state.values()) == plan["total"] and min(state.values()) >= 0
        history.append(dict(tag=tag, group=group, data="0x"+data.hex(), value=value,
                            ok=ok, output=output, balances=state.copy()))

    first = next(iter(methods))
    for n in range(4):
        call(f"short.{n}", first[:n])
    unknown = next(i.to_bytes(4, "big") for i in range(len(methods)+1)
                   if i.to_bytes(4, "big") not in methods)
    call("unknown", unknown + word(1))
    pending = []
    for sel, m in methods.items():
        name = m["name"]
        read = m["op"] == "read"
        call(name+".value", sel if read else sel+word(0), 1)
        if read:
            call(name+".initial", sel)
            call(name+".tail", sel+b"\xff")
            call(name+".wordTail", sel+word(MAX))
        else:
            call(name+".missing", sel)
            call(name+".truncated", sel+word(0)[:31])
            call(name+".zero", sel+word(0))
            call(name+".tail", sel+word(0)+b"\xff")
            if state[m["src"]] < MAX:
                call(name+".excess", sel+word(state[m["src"]]+1))
                if state[m["src"]] + 1 < MAX:
                    call(name+".max", sel+word(MAX))
            pending.append(m)
    funded = []
    while pending:
        m = next((m for m in pending if state[m["src"]]), None)
        if m is None:
            break
        pending.remove(m)
        funded.append(m)
        call(m["name"]+".part", selector(m)+word(max(1, state[m["src"]]//3)))
    for m in funded:
        if state[m["src"]]:
            call(m["name"]+".all", selector(m)+word(state[m["src"]]))
            call(m["name"]+".empty", selector(m)+word(1))
    for sel, m in methods.items():
        if m["op"] == "read":
            call(m["name"]+".final", sel)
    return history, [m["name"] for m in pending]


def static(rpc, tx, helper, case):
    # A temporary caller solely for debug_traceCall. No change to deployed state.
    code = "0x365f5f375f5f365f73" + tx["to"][2:] + "620f4240fa5000"
    wrapper = dict(tx, to=tx["from"])
    wrapper["from"] = helper
    trace = rpc.call("debug_traceCall", wrapper, "latest",
                     {"tracer": "callTracer", "stateOverrides": {tx["from"]: {"code": code}}})
    child, = trace["calls"]
    error = "execution reverted" if not case["ok"] else (
        None if case["group"] == "read" else "StateChangeDuringStaticCall")
    assert child["type"] == "STATICCALL" and child["to"] == tx["to"] and not child.get("calls")
    assert child["from"] == tx["from"] and child["input"] == tx["data"]
    assert child.get("error") == error and child.get("output", "0x") == case["output"], child


def measure(rpc, plan, layout, history, init, runtime):
    users = rpc.call("eth_accounts")
    launch = {"from": users[0], "gas": hex(10_000_000), "data": "0x"+init.hex()}
    bad = execute(rpc, dict(launch, value="0x1"), (False, "0x"))
    good = execute(rpc, launch, (True, "0x"+runtime.hex()))
    address = good["contractAddress"]
    assert rpc.call("eth_getCode", address, "latest") == "0x"+runtime.hex()

    def check(state):
        reads = [("eth_getStorageAt", [address, raw(i), "latest"], raw(state[k])) for k, i in layout.items()]
        for m in plan["methods"]:
            if m["op"] == "read":
                tx = {"to": address, "data": "0x"+selector(m).hex()}
                reads.append(("eth_call", [tx, "latest"], raw(state[m["src"]])))
        rpc.check(reads, "balances and views")

    check(dict(zip(plan["slots"], plan["balances"])))
    metrics = {"init.bytes": len(init), "runtime.bytes": len(runtime),
               "deploy": int(good["gasUsed"], 16), "deploy.value": int(bad["gasUsed"], 16)}
    totals = {}
    for index, case in enumerate(history):
        tx = {"to": address, "from": users[index % 2], "gas": hex(2_000_000),
              "data": case["data"], "value": hex(case["value"])}
        if not case["value"]:
            static(rpc, tx, users[2], case)
        receipt = execute(rpc, tx, (case["ok"], case["output"]))
        check(case["balances"])
        metric = case["group"]+"."+case["tag"]
        assert metric not in metrics
        amount = metrics[metric] = int(receipt["gasUsed"], 16)
        k = "total."+case["group"]
        totals[k] = totals.get(k, 0) + amount
    totals["total.calls"] = sum(totals.values())
    totals["total.deploy+calls"] = metrics["deploy"] + totals["total.calls"]
    return dict(metrics=metrics | totals, runtime=sha256(runtime).hexdigest(), creation=sha256(init).hexdigest())


def check_manifest(pkg, source, init, runtime):
    """Bind benchmark inputs to the package without compiling or running its Lean text."""
    names = {"InventoryBundle.lean", "abi.json", "plan.json", "creation.hex", "runtime.hex", "source.hence"}
    assert not pkg.is_symlink()
    assert {f.name for f in pkg.iterdir()} == names | {"manifest.json"}
    assert all(not f.is_symlink() and f.is_file() for f in pkg.iterdir())
    digests = {name: sha256((pkg / name).read_bytes()).hexdigest() for name in names}
    manifest = (pkg / "manifest.json").read_bytes()
    assert manifest == (json.dumps(digests, sort_keys=True, indent=2) + "\n").encode(), pkg
    proof = (pkg / "InventoryBundle.lean").read_text().splitlines()
    for key, kind, data in [("sourceBytes", "List Nat", source),
                            ("runtime", "Bytes", runtime), ("creation", "Bytes", init)]:
        if key != "sourceBytes":
            assert (pkg / f"{key}.hex").read_bytes() == f"0x{data.hex()}\n".encode()
        prefix = f"def {key} : {kind} := "
        assert [s for s in proof if s.startswith(prefix)] == [prefix + str(list(data))], key


def run(pkg, omit, only, *, draft=False):
    tools = toolchain.activate()
    plan = json.loads((pkg/"plan.json").read_bytes())
    abi = json.loads((pkg/"abi.json").read_bytes())
    init, runtime = (hexfile(pkg/f"{k}.hex") for k in ("creation", "runtime"))
    source = (pkg / "source.hence").read_bytes()
    if not draft:
        check_manifest(pkg, source, init, runtime)
    layout = plan["layout"]
    if omit is not None:
        if len(layout) < 2 or len(layout) != len(plan["slots"]) or omit not in layout or only:
            raise ValueError("--omit requires comparators and at least two direct slots")
        kept = sorted((k for k in layout if k != omit), key=layout.get)
        layout = {k: i for i, k in enumerate(kept)}
    with chain.anvil() as rpc:
        check_gas_schedule(rpc)
        validate(plan, abi, rpc)
        history, skipped = cases(plan)
        variants = {(init, runtime, False): ["candidate"]}
        code = {} if only else sources(plan, layout)
        if not only:
            expected = {m["signature"]: selector(m).hex() for m in plan["methods"]}
            with TemporaryDirectory() as tmp:
                for path, content in code.items():
                    (Path(tmp)/path).write_text(content)
                for label, (deploy, rt, selectors) in toolchain.builds("Reference", directory=Path(tmp)):
                    assert expected == selectors, (label, selectors)
                    key = bytes.fromhex(deploy), bytes.fromhex(rt), True
                    variants.setdefault(key, []).append(label)
        rows = []
        for (init, runtime, reference), settings in variants.items():
            with isolated(rpc):
                result = measure(rpc, plan, layout if reference else plan["layout"], history, init, runtime)
                rows.append(dict(settings=settings, **result))
    return dict(tools=tools, plan=plan, source=sha256(source).hexdigest(),
                referenceLayout=layout, referenceSources=code, history=history, unexercisedPositive=skipped,
                rows=rows)


def report(data):
    candidate, *others = data["rows"]
    families = ("solc", "solar", "lithe") if others else ()
    lines = ["\t".join(("metric", "candidate", *families, *(("delta", "best") if others else ())))]
    for name, value in candidate["metrics"].items():
        cells = [name, str(value)]
        if others:
            costs = {s: row["metrics"][name] for row in others for s in row["settings"]}
            assert len(costs) == 17
            best = min(costs, key=costs.get)
            for family in families:
                cells.append(str(min(v for s, v in costs.items() if s.startswith(family+"/"))))
            cells += [str(value - costs[best]), best]
        lines.append("\t".join(cells))
    return "\n".join(lines)+"\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("package", type=Path)
    parser.add_argument("--omit", help="derive this slot from total in reference implementations only")
    parser.add_argument("--candidate-only", action="store_true")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--write", type=Path, help="save JSON and TSV under a new prefix")
    mode.add_argument("--check", type=Path, help="compare JSON and TSV to an existing prefix")
    args = parser.parse_args()
    if not __debug__:
        parser.error("run with Python assertions enabled")
    data = run(args.package, args.omit, args.candidate_only)
    text = report(data)
    print(text, end="")
    if data["unexercisedPositive"]:
        print("No funded positive movement for", data["unexercisedPositive"])
    prefix = args.write or args.check
    if prefix:
        for ext, contents in [("json", json.dumps(data, sort_keys=True, indent=2)+"\n"), ("tsv", text)]:
            file = Path(f"{prefix}.{ext}")
            if args.write:
                file.parent.mkdir(parents=True, exist_ok=True)
                file.write_text(contents)
            else:
                assert file.read_text() == contents, file


if __name__ == "__main__":
    main()
