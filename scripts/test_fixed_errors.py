"""Compile guarded transitions and check typed error bytes and precedence."""
from dataclasses import replace
import json
from pathlib import Path
import re
from tempfile import TemporaryDirectory
from unittest.mock import patch

from allowance_fixture import ROOT, chain, execute, hexfile, word
import fixed_pair_link
import fixed_project_history
import fixed_project_replay
import fixed_upgrade
import fixed_views as compiler
from fixed_gas import decode_revert
from test_fixed_funding import bound_transaction
from test_fixed_views import priced


def exercise(rpc, package, report, *, ack):
    assert rpc.call("anvil_nodeInfo")["hardFork"] == "Cancun"
    bounds = {m["signature"]: m["frame"] for m in report["methods"]}
    sender = rpc.call("eth_accounts")[1]
    init, runtime = (hexfile(package / f"{k}.hex").hex() for k in ("creation", "runtime"))
    base = {"from": sender, "gas": hex(500_000)}
    receipt = execute(rpc, dict(base, data="0x" + init + word(12)), (True, "0x" + runtime))
    base["to"] = receipt["contractAddress"]
    tag = lambda sig: rpc.keccak(sig.encode())[:10]
    spend, remaining = tag("spend(uint256)"), tag("remaining()")
    bound = bounds["spend(uint256)"]
    read = bound_transaction(sender, base["to"], remaining, bounds["remaining()"])
    frames = []
    success = "0x" + word(1) if ack else "0x"
    finish = "RETURN" if ack else "STOP"
    costs, rows = [], []

    def record(result, data, output, ok, gas):
        costs.append(int(result["gasUsed"], 16))
        block = rpc.call("eth_getBlockByNumber", result["blockNumber"], False)
        # execute verified output, status, logs and absence of child calls.
        rows.append({"index": len(costs), "role": "client", "gasLimit": int(gas, 16),
                     "timestamp": int(block["timestamp"], 16), "value": 0, "from": sender, "to": base["to"],
                     "type": "CREATE" if output == "runtime" else "CALL", "input": data,
                     "output": output, "ok": ok, "error": None if ok else "execution reverted",
                     "logs": result["logs"], "children": []})

    record(receipt, "0x" + word(12), "runtime", True, base["gas"])

    def check(data, balance, fault=None, *args):
        # Malformed calldata and unknown selectors are outside the bound.
        tx = (dict(base, data=data) if fault == "" else
              bound_transaction(sender, base["to"], data, bound))
        raw = success if fault is None else tag(fault) + "".join(map(word, args)) if fault else "0x"
        trace = rpc.call("debug_traceCall", tx, "latest", {"disableStorage": True})
        result = execute(rpc, tx, (fault is None, raw))
        steps = trace["structLogs"]
        if fault != "":
            assert int(str(steps[0]["gas"]), 0) == bound
            assert steps[-1]["op"] == (finish if fault is None else "REVERT")
            frames.append(bound - int(str(steps[-1]["gas"]), 0))
        if fault is not None:
            expected = (fault, [int(word(a), 16) for a in args]) if fault else None
            assert decode_revert(report, bytes.fromhex(trace["returnValue"].removeprefix("0x"))) == expected
        record(result, data, raw, fault is None, tx["gas"])
        assert rpc.query(read) == (True, "0x" + word(balance))

    insufficient = "Insufficient(address,uint256,uint256)"
    check(spend + word(0), 12, "Zero()")
    check(spend + word(11), 12, "AboveLimit(uint256)", 11)
    check(spend + word(13), 12, insufficient, sender, 12, 13)  # both guards fail
    check(spend + word(10) + "abcd", 2)  # trailing bytes are allowed
    check(spend + word(3), 2, insufficient, sender, 2, 3)
    check(spend + word(2), 0)
    check(spend + "00" * 8, 0, "")
    check(tag("Zero()"), 0, "")
    # A 35-byte truncated input hits the pinned Anvil calldata gas floor,
    # even on Cancun. Check its mined receipt separately from the gas replay.
    execute(rpc, dict(base, data=spend + word(1)[:-2]), (False, "0x"))
    assert rpc.query(dict(base, data=remaining)) == (True, "0x" + word(0))
    print("SpendingLimit Cancun gas", costs, "frame bound", bound, "gross", frames, flush=True)

    def reject(book, data):
        try:
            decode_revert(book, bytes.fromhex(data[2:]))
        except ValueError:
            return
        raise AssertionError("accepted malformed or ambiguous REVERT")

    zero = tag("Zero()")
    reject(report, zero[:-2])
    reject(report, zero + word(0))
    reject(report, remaining)
    reject(report, tag(insufficient) + word(2**160) + word(1) + word(2))
    # A matching payload length cannot disambiguate colliding selectors.
    errors = report["errors"]
    reject(dict(report, errors=[*errors, dict(errors[0], selector=zero)]), zero)
    return rows, costs


def compare_baseline(src, package, rows, costs):
    """Replay identical transactions with pre-caching code generation."""
    source = compiler.prelude(src)
    plans = compiler.propose(source, src.stem)
    plans[2].cache_typed = plans[2].reuse_bounds = False
    old = compiler.generate_package("build", src, None, "native", src.read_text(),
                                    proposal=compiler.Proposal(src.stem, source, plans))
    assert old["abi.json"] == (package / "abi.json").read_text()
    assert old["runtime.hex"] != (package / "runtime.hex").read_text()
    compiler.replay(old, "native")
    with chain.anvil() as rpc:
        observed = []
        for row, cost in zip(rows, costs, strict=True):
            tx = {"from": row["from"], "gas": hex(row["gasLimit"]), "data": row["input"]}
            expect = row["output"]
            if row["type"] == "CREATE":
                tx["data"] = "0x" + old["creation.hex"].strip() + row["input"][2:]
                expect = "0x" + old["runtime.hex"].strip()
            else:
                tx["to"] = row["to"]
            mined = execute(rpc, tx, (row["ok"], expect))
            if row["type"] == "CREATE":
                assert mined["contractAddress"].lower() == row["to"].lower()
            baseline = int(mined["gasUsed"], 16)
            observed.append(baseline)
            if row["ok"]:
                assert cost < baseline, (cost, baseline)
    print("Unoptimized Cancun gas", observed, flush=True)


def false_ack(compile_runtime):
    # Tamper before lifting. The executable, constructor and trace agree on false.
    def build(*args, **kwargs):
        out = compile_runtime(*args, **kwargs)
        done = bytes.fromhex("60015f5260205f5f5f5df3")
        assert out.code.count(done) == 1
        return replace(out, code=out.code.replace(done, b"\x60\x00" + done[2:]))
    return build


def mutate(src, package, attacks):
    source = compiler.prelude(src)
    changed = []
    for attack in attacks:
        plans = compiler.propose(source, src.stem)
        row = plans[2].rows["spend"]
        if attack == "selector":
            row["errors"]["1"]["selector"] ^= 1
        elif attack == "value":
            row["errors"]["1"]["args"][-1] = ["slot", 0]
        elif attack == "order":
            for key, i, j in (("tests", 1, 2), ("errors", "1", "2")):
                row[key][i], row[key][j] = row[key][j], row[key][i]
        image = compiler.fixed_update_image
        build = false_ack(image.compile_runtime) if attack == "answer" else image.compile_runtime
        with patch.object(image, "compile_runtime", build):
            wrong = compiler.generate_package("build", src, None, "native", src.read_text(),
                                              proposal=compiler.Proposal(src.stem, source, plans))
        assert wrong["runtime.hex"] != (package / "runtime.hex").read_text()
        assert wrong["abi.json"] == (package / "abi.json").read_text()
        try:
            compiler.replay(wrong, "native")
        except SystemExit as exc:
            errors = re.findall(r"(\w+\.lean):(\d+):\d+: error", str(exc))
            lines = wrong["Certificate.lean"].splitlines()
            if not errors or any(module != "Certificate.lean" or "replay_sequence_errors" not in lines[int(n)-1]
                                 for module, n in errors):
                raise
        else:
            raise AssertionError("accepted a changed " + attack)
        print("Rejected typed error mutation", attack, flush=True)
        changed.append(tuple(list(bytes.fromhex(wrong[name + ".hex"])) for name in ("creation", "runtime")))
    return changed


def replay(tmp, src, package, rows, costs, changed, reason):
    """Compare Anvil with both replay paths, then supply machine-consistent bad receipts."""
    history, gas = tmp / "trace.jsonl", tmp / "gas.tsv"
    history.write_text("".join(json.dumps(t) + "\n" for t in rows))
    gas.write_text("index\tgas\n" + "".join(f"{i}\t{g}\n" for i, g in enumerate(costs, 1)))
    trace = fixed_project_replay.Replay(fixed_project_history.read(history, "client", [], []), gas, "gas")
    modules = ("IR.Auto.Batch.JournalReplay", "IR.Auto.Batch.ProjectExecution")
    compiler.fixed._lake("build", *("FormalEVM." + name for name in modules))
    files = {name: (package / name).read_text() for name in ("abi.json", "creation.hex", "runtime.hex")}
    items = [(src.read_text(), src.stem, {**files, "Certificate.lean": ""})]
    imports, parts, _, specs, names, abi = fixed_upgrade.scope(items, ["Client"], modules)
    typed, interfaces = fixed_pair_link.catalogues(items, ["Client"], names)
    client = "_root_." + names[0]
    definition, _, proof, _ = trace.render(0, [], [], client, "native_decide", typed_errors=typed)
    model = fixed_project_replay.model(client, "Client.slots", typed_errors=typed)
    _, _, boot, runtime, _ = specs[0]
    program = "\n".join([*imports, *parts, fixed_pair_link.REQUEST_HEAD, f"""
#eval IO.println ("ABI " ++ (Lean.toJson [{", ".join(interfaces)}]).compress)
def init0 : Bytes := {boot}
def image0 : Bytes := {runtime}
def targets (_ : {client}.State) : List Nat := []
{definition}
{proof}

open ProjectReplay
def checkedModel : Model {client}.State := {model}
def journal (images : Images) (m : Model {client}.State) (ts : List Transaction) :=
  JournalReplay.divergence m (fun _ => []) (JournalReplay.deploy images ts [])
    (JournalReplay.inputs ts.tail)
example : journal [(init0,image0)] checkedModel trace0 = none := by native_decide
def forged := trace0.modify 1 fun t => {{t with result := .reverted []}}
example : firstDivergence [(init0,image0)] checkedModel forged = some (2,"exit differs") := by native_decide
def missing := {{checkedModel with errors := []}}
example : firstDivergence [(init0,image0)] missing trace0 = some (2,"undeclared DSL error") := by native_decide
example : journal [(init0,image0)] missing trace0 = some "undeclared DSL error" := by native_decide

-- Recompute all receipts and gas from the modified bytecode. Only the
-- independent DSL check should reject the resulting output or revert payloads.
def actions : List ProjectReplay.Action := trace0.map fun t =>
  if t.deploy.isSome then .create ⟨0,t.sender,t.target,t.input,t.limit,t.now,t.access⟩
  else .call t.sender t.target t.input t.limit t.now t.access
def rejected (image : Bytes × Bytes) : Bool :=
  (ProjectReplay.execute [image] actions).any fun ts =>
    (firstDivergence [image] checkedModel ts).any (fun f => f.2 == "{reason}") &&
    journal [image] checkedModel ts == some "{reason}"
example : ({changed} : Images).all rejected = true := by native_decide
end FormalEVM.Request"""])
    out = compiler.fixed._lake("env", "lean", "--trust=0", "--stdin", source=program)
    assert json.loads(next(line[4:] for line in out.splitlines() if line.startswith("ABI "))) == abi
    print("Verified scoped error ABI, receipt and journal replay", flush=True)


def check(tmp, *, ack=False):
    src = ROOT / "examples/fixed/SpendingLimit.lean"
    if ack:
        text = src.read_text().replace("spend(n : uint256) =>", "spend(n : uint256) : bool =>")
        src = tmp / src.name
        src.write_text(text)
    package = tmp / ("ack" if ack else "replay")
    methods = {"remaining()", "spend(uint256)"}
    report = priced("build", src, package, methods, "native")
    assert "FormalEVM.FixedGas.localSequences" in report["basis"]["tables"]
    assert priced("verify", src, package, methods, "native") == report
    assert not (package / "assumptions.json").exists()
    expected = (package / "Expected.lean").read_text()
    assert "Timed.Total " in expected and "TotalWithPeers" not in expected
    abi = json.loads((package / "abi.json").read_text())
    assert [(e["name"], [i["type"] for i in e["inputs"]]) for e in abi if e["type"] == "error"] == [
        ("Insufficient", ["address", "uint256", "uint256"]), ("AboveLimit", ["uint256"]), ("Zero", [])]
    spend = next(e for e in abi if e.get("name") == "spend")
    assert [e["type"] for e in spend["outputs"]] == (["bool"] if ack else [])
    with chain.anvil() as rpc:
        rows, costs = exercise(rpc, package, report, ack=ack)
    if not ack:
        compare_baseline(src, package, rows, costs)
    attacks = ("answer",) if ack else ("selector", "value", "order")
    replay(tmp, src, package, rows, costs, mutate(src, package, attacks),
           "DSL output differs" if ack else "DSL revert differs")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("assertions must be enabled")
    with TemporaryDirectory() as folder:
        check(Path(folder))
        check(Path(folder), ack=True)
