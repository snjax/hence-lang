"""Positive, byte-specific entry witnesses. Search is outside the checker."""
import hashlib
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from auto_spec import model, seq
import auto_trust
import lake_build
from verify_fixed import ROOT, unique
from verify_inventory import WORK, obj

MODULE = "Hence.IR.Auto.Reach"


def propose(raw, init, runtime, d):
    addresses = [int(x.split("$")[-1]) for x in d["fields"] if "$" in x]
    with TemporaryDirectory(dir=WORK) as tmp:
        folder = Path(tmp)
        for name, content in (("source.hence", raw), ("creation", init), ("runtime", runtime)):
            (folder / name).write_bytes(content)
        (folder / "addresses").write_text(" ".join(map(str, dict.fromkeys(addresses))))
        try:
            result = lake_build.read(["lean", "-M1100", "--run", "scripts/FindPaths.lean", tmp],
                                     cwd=ROOT, env=lake_build.lean_environment(ROOT),
                                     timeout=60, check=True, text=True, capture_output=True)
        except (subprocess.CalledProcessError, subprocess.TimeoutExpired) as err:
            raise ValueError("Entry search inconclusive. Supply witnesses with --paths JSON.") from err
    return named(d, json.loads(result.stdout))


def named(d, result):
    names = [m["name"] for m in d["methods"]]
    if not result:
        raise ValueError("No successful deployment found. Search inconclusive. Try --paths JSON.")
    creator, (args, rows) = result
    missing = [n for n, row in zip(names, rows, strict=True) if not row]
    if missing:
        raise ValueError(f"No successful path found for {', '.join(missing)}. "
                         "Search inconclusive. Try --paths JSON.")
    paths = {n: [[names[i], who, xs] for i, (who, xs) in row]
             for n, row in zip(names, rows, strict=True)}
    return dict(creator=creator, constructor=args, paths=paths)


def number(x, bits):
    if type(x) is not int or x < 0 or x >= 1 << bits:
        raise ValueError(f"expected an unsigned {bits}-bit number in entry paths")
    return x


def inputs(xs, types):
    if not isinstance(xs, list) or len(xs) != len(types):
        raise ValueError("expected one input word per ABI word in entry paths")
    return seq(number(x, 256) for x in xs)


def checked(data, witness):
    """Only bounded decimal integers from a path proposal enter the proof."""
    methods = data["ast"]["contract"]["methods"]
    indices = {m["name"]: j for j, m in enumerate(methods)}
    if (not isinstance(witness, dict) or set(witness) != {"creator", "constructor", "paths"}
            or not isinstance(witness["paths"], dict) or not methods
            or len(indices) != len(methods) or set(witness["paths"]) != set(indices)):
        raise ValueError("expected creator, constructor and exactly one path per method")
    creator = number(witness["creator"], 160)
    args = inputs(witness["constructor"], data.get("constructor", {}).get("inputs", []))
    rows = []
    for n in indices:
        path = witness["paths"][n]
        if not isinstance(path, list) or not 1 <= len(path) <= 32:
            raise ValueError(f"{n} needs 1..32 calls")
        calls = []
        for call in path:
            if (not isinstance(call, list) or len(call) != 3 or not isinstance(call[0], str)
                    or call[0] not in indices):
                raise ValueError("expected [method, caller, input words] for each call")
            j = indices[call[0]]
            xs = inputs(call[2], methods[j]["inputs"])
            calls.append(f"({j}, {number(call[1], 160)}, {xs})")
        if path[-1][0] != n:
            raise ValueError(f"path for {n} must end with that method")
        rows.append(seq(calls))
    return creator, args, rows


def statements(raw, init, runtime, data, witness, trust):
    creator, args, rows = checked(data, witness)
    factory = "constructor" in data
    if factory:
        parser = "DSL.Source.Factory"
        source = "∃ d entry, DSL.Source.Factory.Translation raw ⟨⟨d,[]⟩,entry⟩"
        entry, ctor, bind = "entry", "ctor", "Generated.ctor, "
    else:
        parser = "DSL.Source"
        source = "∃ d, DSL.Source.Translation raw ⟨d,[]⟩"
        entry, ctor, bind = "d.initializer", "spec.initializer", ""
    expected = f"""import {MODULE}
import Hence.DSL.Source.Factory
import Hence.DSL.Source.Json
namespace Hence.Request
set_option maxRecDepth 32000
def raw : List Nat := {list(raw)}
def Delivery : Prop :=
  {source} ∧
    IR.Auto.Reach.Covers d {entry} {list(init)} {list(runtime)} {creator} {args} {seq(rows)}
def exportABI : IO Unit := match {parser}.parse raw with
  | .error _ => throw (IO.userError "invalid DSL")
  | .ok p => IO.println ("ABI " ++ p.abiJson.compress)
#eval exportABI
end Hence.Request
"""
    tactic = auto_trust.Tactics(trust).closed
    contract = data["ast"]["contract"]
    decl = "\n".join(model(contract, data.get("constructor"), closed=tactic,
                           indexed=bool(contract.get("relations"))))
    proof = f"""import Expected
namespace Hence.Generated
open DSL
set_option maxRecDepth 32000
set_option maxHeartbeats 8000000
set_option Elab.async false
def source := Request.raw
{decl}
def trial := IR.Auto.Reach.sample spec {ctor} {list(init)} {list(runtime)} {creator} {args}
"""
    for j, row in enumerate(rows):
        name = data["ast"]["contract"]["methods"][j]["name"]
        proof += (f"theorem path{j} : trial {j} {row} = true := by\n"
                  f'  first | {tactic} | fail "could not certify entry path for {name}"\n')
    proof += "end Hence.Generated\n"
    cases = ", ".join(f"Generated.path{j}" for j in range(len(rows)))
    binding = f"""import Certificate
namespace Hence.Request
set_option maxRecDepth 32000
set_option maxHeartbeats 8000000
theorem delivered : Delivery :=
  ⟨Generated.spec, {bind}Generated.parsed, by decide, {cases}, True.intro⟩
#print axioms delivered
end Hence.Request
"""
    return expected, proof, binding


def verify(raw, init, runtime, data, request, trust):
    lake_build.build(MODULE, stdout=subprocess.DEVNULL)
    if request is True:
        witness = propose(raw, init, runtime, data["ast"]["contract"])
    else:
        with Path(request).open("rb") as f:
            contents = f.read(65537)
        if len(contents) > 65536:
            raise ValueError("entry paths exceed 64 KiB")
        witness = json.loads(contents, object_pairs_hook=unique)
    expected, proof, binding = statements(raw, init, runtime, data, witness, trust)
    with TemporaryDirectory(dir=WORK) as tmp:
        audit = auto_trust.check({"Certificate.lean": proof, "abi.json": obj(data["abi"])},
                                 Path(tmp), expected, binding, trust, ("Generated",),
                                 inventory="paths-factory" if "constructor" in data else "paths")
    hashes = {name+"Sha256": hashlib.sha256(value).hexdigest() for name, value in
              (("source", raw), ("creation", init), ("runtime", runtime))}
    record = dict(**hashes, trust=audit or "kernel", witness=witness)
    print("Entry coverage  " + json.dumps(record, sort_keys=True), flush=True)
    return record
