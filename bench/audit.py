"""Offline numerical checks. Lean itself verifies the proofs in scripts/check.py."""
import hashlib
import json
import re

from fem import FORMULAS
from run import OPERATIONS, cases, hexfile, intrinsic, oracle
from toolchain import HERE, ROOT

WORK = ROOT / ".work"
LEAN = ROOT / "FormalEVM"
BINARY = {**OPERATIONS, **FORMULAS}
STATEFUL = {"token": "Token", "v1": "V1", "stable": "Stable", "liquidity": "Liquidity"}


def fields(text, pattern):
    matches = re.findall(pattern, text, re.M)
    assert len(matches) == 1, pattern
    return matches[0]


def check_source(name, proof, source):
    """Check the exact UTF-8 payload or a historical embedded DSL block."""
    if ".sourceBytes" in proof:
        literal = fields(proof, rf"^def {re.escape(name)}\.sourceBytes : List Nat := (\[[0-9, ]+\])$")
        assert bytes(json.loads(literal)) == source, name
    else:
        block = "open scoped FormalEVM.DSL.Syntax\n\n" + source.decode("utf-8").strip()
        assert block + "\n\nend FormalEVM.Examples" in proof, name


def check_bytes(row, creation, runtime):
    data = {}
    for kind, path in (("creation", creation), ("runtime", runtime)):
        raw = hexfile(path)
        assert len(raw) == row[kind + "_bytes"], path
        assert hashlib.sha256(raw).hexdigest() == row[kind + "_sha256"], path
        data[kind] = raw
    return data["creation"], data["runtime"]


def check_binary(name, report, init, runtime, folder):
    row = report["results"][0]
    if name in FORMULAS:
        contract, method = name, FORMULAS[name][1]
        proof = (folder / "Certificate.lean").read_text()
        source = (ROOT / "examples" / (name + ".fem")).read_bytes()
        assert source == report["source"].encode("utf-8"), name
        check_source(name, proof, source)
        prices = fields(proof, rf"^theorem deployment : Proof.Deployment.Price Examples\.{name} init rt (\d+) (\d+) :=")
    else:
        contract, method = name.capitalize(), name
        proof = (LEAN / "Certificates" / (contract + ".lean")).read_text()
        prices = fields((LEAN / "Proof/DemoPrices.lean").read_text(),
                        rf"^theorem {name} : Price Examples\.{contract} {contract}\.init {contract}\.rt (\d+) (\d+) :=")
    for kind, code in (("init", init), ("rt", runtime)):
        literal = fields(proof, rf"^def {kind} : Bytes := (\[[0-9, ]+\])$")
        assert bytes(json.loads(literal)) == code, (name, kind)
    selector, boot, success, revert = fields(proof,
        rf'^theorem certified : Binary Examples\.{contract} "{method}" 0x([0-9a-f]{{8}}) init rt (\d+) (\d+) (\d+) method where$')
    assert report["signature"] == method + "(uint256,uint256)" and selector == report["selector"], name
    assert int(prices[0]) + int(boot) + 200 * len(runtime) == int(prices[1]), name
    expected = {}
    spec = BINARY[name]
    sig = bytes.fromhex(selector)
    for group, data, value in cases(sig, spec):
        ok, _ = oracle(sig, data, value, spec)
        assert ok == (group in {spec[1], "trailing"}), (name, group)
        fee = int(success if ok else revert)
        expected.setdefault(group, []).append(intrinsic(data) + fee)
    assert {k: v["gas"] for k, v in row["calls"].items()} == expected, (name, "call price")
    return prices


def check_release(name, report, artifacts=None):
    row = report["results"][0]
    if name in FORMULAS:
        folder, stem = (artifacts or WORK) / name, ""
    else:
        folder, stem = artifacts or (WORK if name in OPERATIONS else ROOT / "backend"), name + "."
    init, runtime = check_bytes(row, folder / (stem + "creation.hex"), folder / (stem + "runtime.hex"))
    if artifacts:
        manifest = json.loads((artifacts / "manifest.json").read_text())["images"][name]
        for kind in ("creation", "runtime"):
            expected = {k: row[kind + "_" + k] for k in ("bytes", "sha256")}
            expected["file"] = (folder / (stem + kind + ".hex")).relative_to(artifacts).as_posix()
            assert manifest[kind] == expected, (name, kind, manifest[kind], expected)
    if name in BINARY:
        prices = check_binary(name, report, init, runtime, folder)
    else:
        meta = json.loads((ROOT / "backend" / (name + ".json")).read_text())
        for key in ("creation_sha256", "runtime_sha256"):
            assert row[key] == meta[key], name
        source = (LEAN / STATEFUL[name] / "Deployment.lean").read_text()
        if name == "token":
            prices = fields(source, r"install gas (\d+) (\d+) code \(installed sender addr \{\}\)")
        else:
            prices = fields(source, rf"Proof\.Deployment\.Price DSL\.Examples\.{STATEFUL[name]} init code (\d+) (\d+) :=")
    base = 32000 + intrinsic(init) + 2 * ((len(init) + 31) // 32)
    assert (base, row["deploy"]) == tuple(map(int, prices)), (name, "deployment price")
    if "deploy_with_value" in row:
        assert base + 20 == row["deploy_with_value"], (name, "creation revert")


def sources():
    contracts = [*(op.capitalize() for op in OPERATIONS), *FORMULAS, "FixedToken", "V1", "Stable", "Liquidity"]
    paths = [HERE / f"{name}.{suffix}" for name in contracts for suffix in ("sol", "lithe")]
    paths.append(HERE / "V1Registry.sol")
    return {p.name: hashlib.sha256(p.read_bytes()).hexdigest() for p in paths}
