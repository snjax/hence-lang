"""Check account issuance, optional packaged executions and their self-contained exports."""
import argparse
import json
import re
import shutil
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import time

from test_source_book import SOURCE, ROOT, with_errors
from test_hence import run


def check_input(folder):
    import book_property
    import fixed_pair_scope
    import pair_requests
    calls = folder / "requests.json"
    query = "prove", SOURCE, "--conserves-supply", "--requests", calls
    native = "--package", folder / "unused", "--trust", "native"
    for flags in ((), native[:2], native[2:]):
        run(folder, *query, *flags, success=False, contains="--requests requires")
    calls.write_text("[]")
    assert pair_requests.history(calls) == []
    try:
        fixed_pair_scope.read(calls)
    except ValueError as e:
        assert "nonempty" in str(e)
    else:
        raise AssertionError("--pair-scope must still reject an empty sample")
    q = {"from": "0x" + "00" * 20, "data": "0x"}
    for invalid, message in (({}, "list of calls"), ([dict(q, result="0x")], "optionally value"),
                             ([dict(q, data="0x0")], "hex calldata"), ([dict(q, value=True)], "uint256"),
                             ([dict(q, value=2**256)], "uint256"), ([{**q, "from": "0x00"}], "20-byte")):
        calls.write_text(json.dumps(invalid))
        run(folder, *query, *native, success=False, contains=message)
    calls.write_text('[{"data":"0x","data":"0x12"}]')
    run(folder, *query, *native, success=False, contains="duplicate request field")
    second = {"from": "0x" + "ff" * 20, "data": "0x00aA", "value": "0x3"}
    calls.write_text(json.dumps([q, second, q]))
    parsed = pair_requests.history(calls)
    assert parsed == [(0, 0, b""), (2**160 - 1, 3, b"\x00\xaa"), (0, 0, b"")]
    claim = book_property.history_claim(parsed, "false")
    assert f"⟨0, 0, []⟩,\n  ⟨{2**160 - 1}, 3, EVM.write 2 0x00aa⟩,\n  ⟨0, 0, []⟩" in claim
    for changed in (parsed[:-1], parsed[1:] + parsed[:1], [], [*parsed, *parsed]):
        assert book_property.history_claim(changed, "false") != claim
    # A second fact, a substituted fact or a new namespace must fail closed.
    extra = dict(name="Hence.Request.checkedKeys._native.native_decide.ax_1", provider="native_decide")
    original = dict(additional=[dict(name="Hence.FixedRequest.fake")])
    book_property.check_facts(original, dict(additional=[*original["additional"], extra]), True)
    base = original["additional"]
    for bad in (base, [extra], [*base, extra, extra], [*base, dict(extra, provider="cvc5")],
                [*base, dict(extra, name="Hence.Request.other._native.native_decide.ax_1")]):
        try:
            book_property.check_facts(original, dict(additional=bad), True)
        except ValueError:
            pass
        else:
            raise AssertionError(bad)
    print("Rejected supplied answers, malformed requests and changed trust reports", flush=True)


def check_sparse(folder, count, output=None):
    """Exercise the actual native key check separately from the runtime proof."""
    import fixed_source
    import pair_requests

    def call(sender, selector, *words, value=0, tail=b""):
        data = bytes.fromhex(selector) + b"".join(w.to_bytes(32, "big") for w in words) + tail
        return {"from": f"0x{sender:040x}", "data": "0x" + data.hex(), "value": value}

    # One outgoing allowance per owner, plus a self approval, a getter
    # outside that ring and a failing delegated transfer on a fresh pair.
    a = 2**160 - 1
    extra = [call(1, "095ea7b3", 2, 1), call(1, "095ea7b3", 1, 0),
             call(2, "dd62ed3e", a, 1, tail=bytes(range(256)) + bytes(257)),
             call(2, "23b872dd", a, 3, 7), call(1, "095ea7b3", a, 1, value=1),
             call(a, "095ea7b3", a + 1, 4), call(2, "70a08231", a),
             call(a, ""), call(a, "0000ff00", value=2**256 - 1)]
    owners = count - len(extra)
    if owners < 2:
        raise ValueError(f"--sparse-calls needs at least {len(extra) + 2} calls")
    ring = [call(i, "095ea7b3", i % owners + 1, i) for i in range(1, owners + 1)]
    path = folder / "ring.json"
    path.write_text(json.dumps(ring + extra))
    rows = pair_requests.history(path)
    program = "import Hence.IR.Auto.Batch.PairReplay\n" + fixed_source.declarations(
        SOURCE.read_bytes(), model_only=True)
    program += f"""
open Hence IR.Auto IR.Auto.Batch HenceSourceBook
set_option maxRecDepth 64000
def inputs : List PairScope.Request := [
  {pair_requests.literals(rows, compact=True)}]
def literalTail : List PairScope.Request := [
  {pair_requests.literals(rows[owners:])}]
def rawCall (q : PairScope.Request) := (q.sender, q.value, q.data)
#guard (inputs.drop {owners}).map rawCall == literalTail.map rawCall
def keys := PairScope.collect methods [2] [4,5] (inputs.map PairScope.probe)
#guard keys == (List.range {owners}).map (fun i => (i+1, (i+1) % {owners} + 1))
  ++ [(1,2), (1,1), ({a},1), ({a},2)]
#guard (SlotIndex.unique keys).length == {owners + 3}
example : PairScope.check (fun k => LP.limit k.1 k.2) keys = true := by native_decide
"""
    witness = folder / "Sparse.lean"
    witness.write_text(program)
    start = time.monotonic()
    subprocess.run(["lake", "env", "lean", "--trust=0", witness], cwd=ROOT, check=True)
    elapsed = time.monotonic() - start
    if output is not None:
        with output.open("xb") as f:
            f.write(path.read_bytes())
    print(f"Checked {len(rows)} inputs, {owners + 3} distinct pairs and exact calldata "
          f"in {elapsed:.2f}s (Lean wall time, no package replay)", flush=True)


def test(folder, name, text, *, rejection=None):
    path, out = folder / (name + ".hence"), folder / (name + ".lean")
    path.write_text(text)
    proc = subprocess.run([sys.executable, "-B", "scripts/hence_alpha.py", "prove", path,
                           "--conserves-supply", "--out", out], cwd=ROOT, text=True,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if rejection:
        if not proc.returncode or out.exists() or rejection not in proc.stdout or "Proved for" in proc.stdout:
            raise AssertionError(proc.stdout)
        print(f"Rejected {name}", flush=True)
        return
    if proc.returncode or "Hence.SourceClaim.issuedSupply" not in proc.stdout:
        raise AssertionError(proc.stdout)
    proof = out.read_text()
    # check.check_imports also rejects transitive backend imports from DSL modules.
    imports = re.findall(r"^import (Hence[.\w]+)", proof, re.MULTILINE)
    if (f"def raw : List Nat := {list(path.read_bytes())}" not in proof
            or not imports or not all(m.startswith("Hence.DSL.") for m in imports)):
        raise AssertionError("unbound or bytecode-dependent claim")
    print(f"Checked {name}", flush=True)


def check_reuse(folder, *, linked=False):
    source, proof = folder / "Token.hence", folder / "Token.lean"
    raw = source.read_bytes()
    saved = proof.read_bytes(), proof.stat().st_mtime_ns
    cmd = "prove", source, "--conserves-supply", "--check"
    replay = *cmd, "--out", proof
    run(folder, *cmd, success=False, contains="--check requires --out")
    run(folder, *replay, contains="Verified existing supply property proof with strict replay")
    # A finite allowance at the maximum changes economics but preserves issuance.
    edited = raw.replace(b"if limit(owner, spender) != 2^256 - 1 {\n      limit(owner, spender) -= amount\n    }",
                         b"limit(owner, spender) -= amount")
    assert edited != raw
    test(folder, "Finite", edited.decode())
    source.write_bytes(edited)
    run(folder, *replay, success=False, contains="proof differs")
    source.write_bytes(raw)
    sidecar = proof.with_name(proof.name + ".trust.json")
    sidecar.write_text("{}")
    run(folder, *replay, "--package", folder / "unused", "--trust", "native",
        success=False, contains="unexpected trust report")
    sidecar.unlink()
    marker = folder / "executed"
    extra = f'\n#eval IO.FS.writeFile "{marker}" "supplied code"\n'.encode()
    edited_proof = folder / "Other.lean"
    edited_proof.write_bytes(saved[0] + extra)
    run(folder, *cmd, "--out", edited_proof, success=False, contains="proof differs")
    alias = folder / "Alias.lean"
    alias.symlink_to(proof)
    run(folder, *cmd, "--out", alias, success=False, contains="expected a regular file")
    assert not marker.exists()
    print("Rejected stale economics, extra trust report and appended Lean code", flush=True)
    if linked:
        direct, guarded = folder / "direct", folder / "guarded"
        sample = json.loads((ROOT / "examples/fixed/Token.scope.json").read_bytes())
        calls = folder / "history.json"
        first = sample[0]
        rows = [*sample, dict(first, value=1), dict(first, data="0x"), dict(first, data="0xdeadbeef"), first]
        calls.write_text(json.dumps(rows))
        for package, flags in ((direct, ()), (guarded, ("--guarded",))):
            run(folder, "build", source, package, "--trust", "native", *flags)
            history = ("--requests", calls) if package == direct else ()
            result = run(folder, *replay, "--package", package, "--trust", "native", *history,
                         contains="StoredSupply verified")
            assert "Verified existing supply property proof with strict replay" in result
            if history:
                assert f"RequestedHistory verified for {len(rows)} direct calls in order" in result
                assert "One extra native check" in result
            else:
                assert "Verified package using native replay. No extra trusted facts." in result
            assert "LP.Separate and PairHistory.Covers" in result
        assert (direct / "abi.json").read_bytes() == (guarded / "abi.json").read_bytes()
        assert (direct / "runtime.hex").read_bytes() != (guarded / "runtime.hex").read_bytes()
        # The same model proof cannot excuse an implementation substitution.
        shutil.copyfile(guarded / "creation.hex", direct / "creation.hex")
        run(folder, *replay, "--package", direct, "--trust", "native", success=False,
            contains="creation.hex differs")
        print("Transferred one proof to direct and guarded code and rejected mixed images", flush=True)
    assert (proof.read_bytes(), proof.stat().st_mtime_ns) == saved and not sidecar.exists()


def check_delivery(folder, package, model, requests):
    import hashlib
    import pair_requests
    path, out = folder / "Update.hence", folder / "Delivered.lean"
    args = [sys.executable, "-B", "scripts/hence_alpha.py", "prove", path, "--conserves-supply",
            "--package", package, "--trust", "native", "--out", out]
    if requests is not None:
        args.extend(["--requests", requests])
    path.write_bytes(SOURCE.read_bytes() + b"\n")
    sidecar = out.with_name(out.name + ".trust.json")
    bad = subprocess.run(args, cwd=ROOT, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if not bad.returncode or "differs" not in bad.stdout or out.exists() or sidecar.exists():
        raise AssertionError(bad.stdout)
    path.write_bytes(SOURCE.read_bytes())
    proc = subprocess.run(args, cwd=ROOT, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if proc.returncode or "StoredSupply verified" not in proc.stdout:
        raise AssertionError(proc.stdout)
    trust = json.loads(sidecar.read_bytes())
    assert trust["sourceProofSHA256"] == hashlib.sha256(out.read_bytes()).hexdigest()
    assert trust["theorem"] == "Hence.Request.delivered"
    original = json.loads((package / "trust.json").read_bytes())
    text = out.read_text()
    if requests is not None:
        rows = pair_requests.history(requests)
        assert f"RequestedHistory verified for {len(rows)} direct calls in order" in proc.stdout
        assert "∧ StoredSupply ∧ RequestedHistory" in text
        assert f"def requests : List PairScope.Request := [\n  {pair_requests.literals(rows, compact=True)}]" in text
        assert len(trust["additional"]) == len(original["additional"]) + 1
        assert trust["additional"][:-1] == original["additional"]
        assert trust["additional"][-1]["name"].startswith("Hence.Request.checkedKeys.")
    else:
        assert "Full account book histories still require LP.Separate and PairHistory.Covers" in proc.stdout
        assert original["additional"] == trust["additional"]
    assert model.read_text() in text
    assert "∧ SupplyDelivery ∧ StoredSupply" in text
    stored = text.split("def StoredSupply : Prop :=", 1)[1].split("theorem", 1)[0]
    assert "storage 0 = EVM.read 32 data" in stored and "storage (1 + k)" in stored
    assert "IR.Auto.Coverage.Direct request.addr" in stored
    for premise in ("LP.Separate", "PairHistory.Covers", "LP.Scope", "SupportedSeries"):
        assert premise not in stored
    result = subprocess.run(["lake", "env", "lean", "--trust=0", out], cwd=ROOT, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if result.returncode or "sorryAx" in result.stdout or "Hence.Request.delivered" not in result.stdout:
        raise AssertionError(result.stdout)
    for entry in trust["additional"]:
        # The export prints from inside the Hence.Request namespace.
        name = entry["name"].removeprefix("Hence.").removeprefix("Request.")
        assert name in result.stdout, entry
    print(f"Checked deployment, trust export and stale-source rejection for {package}", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linked", action="store_true",
                        help="transfer one strict proof to two fresh native implementations")
    parser.add_argument("--package", action="append", type=Path, default=[],
                        help="also replay a Token.hence package built with --trust native")
    parser.add_argument("--requests", type=Path, help="also test an exact history in each packaged export")
    parser.add_argument("--sparse-calls", type=int, default=13,
                        help="sparse history size including nine control calls (minimum 11)")
    parser.add_argument("--measure-sparse", type=Path, metavar="CALLS.json",
                        help="only measure the sparse check and save those inputs for --requests")
    args = parser.parse_args()
    if args.requests is not None and not args.package:
        parser.error("--requests requires --package")
    if args.measure_sparse and (args.package or args.linked):
        parser.error("--measure-sparse cannot be combined with package verification")
    if not __debug__:
        parser.error("assertions are required")
    with TemporaryDirectory() as tmp:
        folder = Path(tmp)
        # The projection tactic must fail for a measure, ordinary slot or
        # invariant that changes under replacement of the paired table.
        import fixed_source
        import lake_build
        modules = [fixed_source.MODEL_MODULE, "Hence.IR.Auto.Batch.PairReplay"]
        if args.measure_sparse:
            lake_build.build(*modules, stdout=subprocess.DEVNULL)
            check_sparse(folder, args.sparse_calls, args.measure_sparse)
            sys.exit(0)
        check_input(folder)
        lake_build.build("Hence.IR.Auto.Batch.PairProjection", *modules, stdout=subprocess.DEVNULL)
        check_sparse(folder, args.sparse_calls)
        for target in ("FixedPairProjection", "PairScope"):
            subprocess.run(["lake", "env", "lean", "--trust=0", f"tests/{target}.lean"],
                           cwd=ROOT, check=True)
        source = SOURCE.read_text()
        test(folder, "Token", source)
        check_reuse(folder, linked=args.linked)
        test(folder, "Fees", with_errors(source).replace("Account", "Holder")
             .replace("external transfer(", "external send("))
        test(folder, "Unissued", source.replace("creator.balance = initial", "creator.balance = 0"),
             rejection="expected the entire initial supply to be issued to msg.sender")
        test(folder, "ExtraMint", source.replace("    dst.balance = ?", "    dst.balance += amount\n"
                                                "    supply += amount"), rejection="transfer is outside the conserved account book profile")
        for package in args.package:
            with TemporaryDirectory() as target:
                check_delivery(Path(target), package.resolve(), folder / "Token.lean", args.requests)
