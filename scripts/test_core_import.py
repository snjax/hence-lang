#!/usr/bin/env python3
"""The drafts of the compiled contracts against their bytes, by `hence import`, and wrong drafts that it has to notice.

    test_core_import.py [PATTERN]       three builds of each contract, about a minute
    test_core_import.py --weth          prove WETH9 directly from cached bytes and ABI, after compiled_projects.py fetch WETH9
    test_core_import.py --all           every build, --jobs 14 for a large machine
    test_core_import.py --all --write   stores the list again
    test_core_import.py --prove ...     lets the checker prove each complete draft, a quarter to one minute for each build

tests/compiled/compared.json has what is left for each build: the methods without a draft and the differences. A build
without any is missing there. tests/forms has small sources with forms that real projects use, one build of each, and the
draft that it gives. tests/compiled/proved.json names the builds whose draft is proved as it comes out, without anybody's help.
--prove fails if one of these is not proved any more, and with --write it adds new ones."""
import argparse
import collections
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory
from types import SimpleNamespace

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT), str(ROOT/"scripts")]
from backend.core import chain  # noqa: E402
import core_compare  # noqa: E402
import core_prove  # noqa: E402
import compiled_projects  # noqa: E402
FOLDER, FORMS = ROOT/"tests/compiled", ROOT/"tests/forms"
STORED, PROVED = FOLDER/"compared.json", FOLDER/"proved.json"
OUTSIDE = (("Token/solc-0.8.36-legacy-off", 1000), ("Vault/solc-0.8.13-ir-200", 0xC0C0), ("Vault/vyper-0.4.3-venom-gas", 0xC0C0))
SOME = ("solc-0.8.13-ir-200", "solc-0.8.36-legacy-off", "vyper-0.4.3-venom-gas")


def compare(*args):
    run = subprocess.run([sys.executable, "scripts/core_import.py", *map(str, args), "--json"], cwd=ROOT, capture_output=True, text=True, timeout=600)
    try:
        return json.loads(run.stdout)
    except ValueError:
        return {"verdict": "failed", "error": run.stderr.strip()[-300:]}


def left(report):
    """What the report says in a few words that do not depend on random calls."""
    if "error" in report:
        return [f"{report['verdict']}: {report['error'].splitlines()[-1][:120]}"]
    name = lambda x: x.partition("(")[0].split()[-1]
    return sorted({f"open: {name(x['method'])}" for x in report.get("open", [])} | {f"{x['kind']}: "+(x["draft"] if x["kind"] == "calldata" else name(x["method"]) if x["method"][0] != "(" else x["method"]) for x in report["differences"]}
                  | {f"never succeeds: {name(n)}" for n, x in report["methods"].items() if x.startswith("never")})


def build(folder, prove=False):
    with TemporaryDirectory(prefix="hence-import-") as tmp:
        report = compare(folder, Path(tmp)/"work", *["--prove", "--jobs", "1"]*prove)
        if not prove:
            draft = folder/"draft.hence"
            other = draft.is_file() and draft.read_text() != next((Path(tmp)/"work").glob("*.hence")).read_text()
            return left(report)+["the draft is not the stored one"]*other
        proof = report.get("proof", {"status": report["verdict"]})
        first = next(iter(proof.get("open", [])), {})
        why = proof.get("why") or first and f"{first['method']}, {first['path']}: {first['goal']}"
        print(f"{folder.parent.name}/{folder.name}: {proof['status']}, {proof.get('seconds', 0)} s, {len(proof.get('open', []))} open"+(f", {why}"[:260] if why else ""), flush=True)
        return [proof["status"]]


def wrong(folder):
    """Change one statement of a complete draft at a time. Each change has to be found or to stand in a line that the report calls untried."""
    missed = []
    with TemporaryDirectory(prefix="hence-import-") as tmp:
        work = Path(tmp)/"work"
        before = compare(folder, work)
        file = work/f"{before['contract']}.hence"
        lines = file.read_text().split("\n")
        tried = 0
        for i, x in enumerate(lines):
            for old, new in ((" += ", " -= "), (" -= ", " += "), (" >= ", " > "), (" = ", None), ("emit ", None), ("return true", "return false")):
                if not x.startswith("    ") or old not in x or "let " in x:
                    continue
                file.write_text("\n".join([*lines[:i], x.replace(old, new, 1) if new else "", *lines[i+1:]]))
                after, tried = compare(work), tried+1
                if after["verdict"] in ("same", "partly", "open") and not any(u["line"] == i+1 for u in before.get("untried", [])):
                    missed.append(f"{folder.name}, line {i+1}: {x.strip()} -> {new or 'nothing'}")
        file.write_text("\n".join(lines))
    print(f"{folder.parent.name}/{folder.name}: {tried} wrong drafts, {len(missed)} missed")
    return missed


def outside(folder, arguments):
    """A contract on a chain, of which only the creating transaction and the ABI are known. Its draft has to be the one that the
    output of the compiler gives, and the bytes have to agree with it. The same from a folder with the two codes and the ABI."""
    bad, name = [], f"{folder.parent.name}/{folder.name}"
    build = json.loads((folder/"build.json").read_text())
    creation = "0x"+(folder/"creation.hex").read_text().strip().removeprefix("0x")+"".join(f"{x:064x}" for x in arguments)
    with TemporaryDirectory(prefix="hence-import-") as tmp, chain.anvil() as node:
        tmp = Path(tmp)
        node.rpc("anvil_impersonateAccount", chain.address(0xCAFE))
        made = node.rpc("eth_sendTransaction", {"from": chain.address(0xCAFE), "data": creation, "gas": hex(10**7), "gasPrice": "0x0"})
        code = node.rpc("eth_getCode", node.receipt(made)["contractAddress"], "latest")
        (tmp/"codes").mkdir()
        (tmp/"abi.json").write_text(json.dumps({"status": "1", "message": "OK", "result": json.dumps(build["abi"])}))
        for n, x in (("runtime.hex", code), ("creation.hex", creation), ("abi.json", json.dumps(build["abi"]))):
            (tmp/"codes"/n).write_text(x)
        compare(folder, tmp/"whole", "--calls", 1)
        want = (tmp/"whole"/f"{build['contract']}.hence").read_text()
        for way, given in (("transaction", (made, "--rpc", f"http://127.0.0.1:{node.conn.port}", "--abi", tmp/"abi.json")), ("codes", (tmp/"codes",))):
            work = tmp/f"by {way}"
            if x := left(compare(given[0], work, *given[1:], "--name", build["contract"])):
                bad.append(f"{name} by {way}: {x}")
            elif (work/f"{build['contract']}.hence").read_text() != want:
                bad.append(f"{name} by {way}: another draft")
            elif int(json.loads((work/"build.json").read_text()).get("arguments", "0"), 16) != int("0"+"".join(f"{x:064x}" for x in arguments), 16):
                bad.append(f"{name} by {way}: other arguments")
    print(name, "from outside:", bad or "the same draft")
    return bad


def once():
    """One creation with its arguments as a part of the code, for solc, which copies all bytes up to the end, and for Vyper. The
    supply is a constant then, and the constructor takes nothing."""
    bad = []
    for name in ("Token/solc-0.8.36-legacy-200", "Token/vyper-0.4.3-venom-gas"):
        with TemporaryDirectory(prefix="hence-import-") as tmp:
            x = left(compare(FOLDER/name, Path(tmp)/"work", "--this-creation", "--args", "[1000003]"))
            text = "" if x else (Path(tmp)/"work"/"Token.hence").read_text()
            if x or "  constructor() {" not in text or "totalSupply = 1000003" not in text:
                bad.append(f"{name} as one creation: {x or text[:600]}")
    print("one creation:", bad or "its arguments are constants")
    return bad


def deposits():
    """Only one address ledger credited with paid qualifies. Ether arriving separately is allowed."""
    bad = []
    text = """contract Bank {
  relation credit(address): uint256
  constructor() {}
  receive() {
    credit(caller) += paid
  }
}"""
    rule = "invariant sum(credit) <= self.balance"
    spec, said, *_ = core_compare.described("Bank", text)
    if said:
        return [f"Bank: {said}"]
    states = [({("credit", (1,)): n, ("credit", (2,)): 1}, n+2) for n in range(1, 5)]
    for name, draft, samples, want in [
        ("extra ether", spec, states, [rule]),
        ("outstanding debt", spec, [*states, (states[-1][0], 4)], []),
        ("one state", spec, states[:1], []),
        ("unrelated table", spec | {"receive": None}, states, []),
        ("already specified", spec | {"owes": {"text": rule}}, states, []),
    ]:
        c = SimpleNamespace(spec=draft, states=samples)
        got = [x["line"] for x in core_compare.invariants(c, "Bank", text)]
        if got != want:
            bad.append(f"{name}: proposed {got}, expected {want}")
    who = next(iter(core_compare.PEOPLE))
    call = core_compare.Call({}, [], who, 0, 0)
    seen = SimpleNamespace(calls=[SimpleNamespace(to=who, data=b"")])
    if core_prove.partner(SimpleNamespace(spec=spec), call, seen)[1] is not None:
        bad.append("a payment to an ordinary account assigned code to that account")
    print("ether coverage and withdrawal:", bad or "ok")
    return bad


def weth():
    """No source, compiler metadata, storage layout or handwritten specification is available to this run."""
    folder = compiled_projects.PLACE/"WETH9"
    if not (folder/"build.json").exists():
        sys.exit("Run python3 scripts/compiled_projects.py fetch WETH9 first.")
    row = json.loads(compiled_projects.LIST.read_text())["contracts"]["WETH9"]
    build = json.loads((folder/"build.json").read_text())
    with TemporaryDirectory(prefix="hence-weth-") as tmp:
        raw, work = Path(tmp)/"input", Path(tmp)/"work"
        raw.mkdir()
        (raw/"abi.json").write_text(json.dumps(build["abi"]))
        codes = {file: (folder/file).read_text().strip().removeprefix("0x") for file in ("runtime.hex", "creation.hex")}
        if hashlib.sha256(bytes.fromhex(codes["runtime.hex"])).hexdigest() != row["runtimeSha256"]:
            sys.exit("The cached runtime differs from tests/compiled/projects.json")
        for file, code in codes.items():
            (raw/file).write_text(code)
        report = compare(raw, work, "--name", "WETH9", "--prove")
        proof = report.get("proof", {})
        if proof.get("status") != "verified" or proof.get("uncalled") or proof.get("open") or report["differences"]:
            sys.exit(json.dumps(report, indent=1))
        text = (work/"WETH9.hence").read_text()
        if "receive any()" not in text or "invariant sum(balanceOf) <= self.balance" not in proof.get("added", []):
            sys.exit("Missing fallback or ether coverage in the verified draft")
        for file, code in codes.items():
            if bytes.fromhex((work/"package"/file).read_text().strip().removeprefix("0x")) != bytes.fromhex(code):
                sys.exit(f"Package changed {file}")
        print(f"WETH9 verified with all examples, {report['calls']} calls and unchanged bytes")


def leftover():
    """The words behind a text of Vyper that has become shorter belong to its field. The one behind the longest text does not."""
    place = {"field": "text", "root": 5, "steps": [], "offset": 0, "shift": 0, "bits": 256}
    bad = []
    for flavour, want in (("Vyper", [8]), ("Solidity", [6, 7, 8])):
        got = core_compare.Store([place], flavour).read({"text": ["text", 64]}, {5: 0, 6: 1, 7: 2, 8: 3})[1]
        bad += [f"{flavour}: {got} are left over, not {want}"] if got != want else []
    store = core_compare.Store([place | {"root": 6, "steps": [{"hash": 1}]}], "Vyper")
    head = store.slot(store.places[0], ())
    if (got := store.read({"text": ["text", 64]}, {head: 3, head+1: int.from_bytes(b"abc".ljust(32, b"\0"), "big"), 6: 1}))[1] != [6] or [*got[0]] != [("text", ())]:
        bad.append(f"a text behind a hash: {got}")
    print("the end of an old text:", bad or "belongs to its field")
    return bad


def mistaken():
    """The likely mistakes in the input get a sentence that says what to do, and no secret of the node's address is in it."""
    bad, token = [], FOLDER/"Token/solc-0.8.36-legacy-200"
    with TemporaryDirectory(prefix="hence-import-") as tmp:
        tmp = Path(tmp)
        for n in ("runtime.hex", "creation.hex"):
            (tmp/n).write_text((token/n).read_text())
        (tmp/"abi.json").write_text(json.dumps(json.loads((FOLDER/"Loops/solc-0.8.36-legacy-200/build.json").read_text())["abi"]))
        for args, want in ((("0x"+"ab"*20,), "this is an address"), (("0x"+"cd"*32,), "a transaction also needs"),
                           (("0x"+"cd"*32, "--rpc", "http://127.0.0.1:9/secret", "--abi", tmp/"abi.json"), "the node at 127.0.0.1:9 does not answer"),
                           ((tmp,), "the code has none of the methods of this ABI"),
                           ((token, "--this-creation"), "--this-creation needs the arguments")):
            said = compare(args[0], tmp/"work", *args[1:])
            if want not in said.get("error", "") or "secret" in str(said):
                bad.append(f"{args[0]}: {said}")
    print("mistakes in the input:", bad or "all named")
    return bad


def counted():
    """The importer can try a counted loop without a cut. An unrelated head still needs one."""
    from unittest.mock import patch
    methods = ["auto()", "given()", "unknown()"]
    c = SimpleNamespace(spec={"methods": [{"signature": n} for n in methods]})
    heads = [{"method": n, "pc": pc} for pc, n in enumerate(methods, 1)]
    search = {"cuts": [], "counted": [1], "missing": []}
    with TemporaryDirectory(prefix="hence-import-") as folder, patch.object(core_prove.loops, "look", return_value=search), \
            patch.object(core_prove, "prove_some", return_value={"status": "partial"}) as verify:
        work = Path(folder)
        (work/"lift.json").write_text(json.dumps({"heads": heads, "problems": []}))
        (work/"link.json").write_text(json.dumps({"counted": [2]}))
        report = core_prove.proof(work, None, [], methods, True, {}, c, SimpleNamespace(jobs=1))
        if verify.call_args.args[2] != methods[:2] or [x["method"] for x in report["open"]] != methods[2:]:
            return [f"counted loops: {report}"]
    return []


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument("filter", nargs="?", default="", metavar="PATTERN")
    p.add_argument("--all", action="store_true")
    p.add_argument("--weth", action="store_true")
    p.add_argument("--write", action="store_true")
    p.add_argument("--prove", action="store_true")
    p.add_argument("--jobs", type=int, default=1)
    a = p.parse_args()
    if a.weth:
        return weth()
    folders = [f.parent for f in sorted([*FOLDER.glob("*/*/build.json"), *FORMS.glob("*/*/build.json")])
               if re.search(a.filter, str(f.parent)) and (a.all or f.parent.name in SOME or FORMS in f.parents)]
    if not folders:
        sys.exit("no build has this name")
    if a.prove:
        with ThreadPoolExecutor(a.jobs) as pool:
            known, count, lost = json.loads(PROVED.read_text()) if PROVED.is_file() else [], collections.Counter(), []
            for f, [x] in zip(folders, pool.map(lambda f: build(f, True), folders)):
                name, _ = f"{f.parent.name}/{f.name}", count.update([x])
                if x != "verified" and name in known:
                    lost.append(name)
                elif x == "verified" and name not in known and a.write:
                    known = sorted([*known, name])
                    PROVED.write_text(json.dumps(known, indent=1)+"\n")
        print(dict(count))
        for x in lost:
            print("FAIL", x, "was proved before")
        sys.exit(bool(lost))
    stored, found = json.loads(STORED.read_text()) if STORED.is_file() else {}, {}
    with ThreadPoolExecutor(a.jobs) as pool:
        for f, x in zip(folders, pool.map(build, folders)):
            found[f"{f.parent.name}/{f.name}"] = x
            if a.write:     # after each build, so that a run that is cut off is not lost
                rows = {n: x for n, x in sorted((stored | found).items()) if x}
                STORED.write_text("{\n"+",\n".join(f" {json.dumps(n)}: {json.dumps(x)}" for n, x in rows.items())+"\n}\n")
        bad = [m for ms in pool.map(wrong, [f for f in folders if not a.all and re.search("(Counter|Token)/solc-0.8.36-legacy-off" if a.filter else "Counter/solc-0.8.36-legacy-off", str(f))]) for m in ms]
    if not a.filter:
        bad += [x for row in OUTSIDE for x in outside(FOLDER/row[0], row[1:])]+once()+deposits()+leftover()+mistaken()+counted()
    for contract, rows in sorted(((c, [x for n, x in found.items() if n.startswith(c+"/")]) for c in {n.partition("/")[0] for n in found})):
        why = collections.Counter(w for x in rows for w in x)
        print(f"{contract}: {sum(not x for x in rows)} of {len(rows)} drafts agree with the bytes", *(f"  {n} {w}" for w, n in why.most_common()), sep="\n")
    print(f"{sum(not x for x in found.values())} of {len(found)}")
    if not a.write:
        bad += [f"{n}: now {x}, stored {stored.get(n, [])}" for n, x in found.items() if x != stored.get(n, [])]
    for x in bad:
        print("FAIL", x)
    sys.exit(bool(bad))


if __name__ == "__main__":
    main()
