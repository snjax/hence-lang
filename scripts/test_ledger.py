"""Ledger parser, assembler and independent validation regression checks."""
import argparse
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import ledger
import verify_ledger as checker
from verify_ledger import ROOT, WORK, run


def sample():
    return (ROOT / "examples/ledgers/Credits.fem").read_bytes()


def parser_tests(folder):
    raw = sample()
    marker = folder / "executed"
    tail = b"  external view name"
    head = raw.split(tail)[0]
    def add(lines):
        return head + lines + b"\n}\n"

    yes = [
        raw,
        (ROOT / "examples/historical/LiquidityToken.fem").read_bytes(),
        add(b"external view issued() = shares"),
        raw.replace(b"1000000", b"0"),
        raw.replace(b"1000000", str(2**256-1).encode()),
        raw.replace(b"creditsOf", b"points").replace(b"pay(", b"send("),
        raw.replace(b"external view decimals() = 0", b"external view decimals() = 17"),
        add(b"\n".join(f"external view v{i}() = {i}".encode() for i in range(18))),
    ]
    no = [
        raw + f'#eval IO.FS.writeFile "{marker}" "unexpected"'.encode(),
        raw.replace(b"creditsOf", b"balanceOf"),
        raw.replace(b"amount <= src.units", b"amount < src.units"),
        raw.replace(b"dst.units += amount", b"dst.units += 1"),
        raw.replace(b"limit(owner, spender) -= amount", b"limit(owner, spender) = amount"),
        raw.replace(b"emit Transfer(sender, to", b"emit Transfer(to, sender"),
        raw.replace(b"= shares\n", b"= 0\n", 1),
        raw.replace(b"1000000", b"5", 1),
        raw.replace(b"1000000", str(2**256).encode()),
        raw.replace(b"decimals() = 0", b"decimals() = " + str(2**256).encode()),
        add(b"\n".join(f"external view v{i}() = {i}".encode() for i in range(19))),
        # Keccak selector 0x869bea74 for both distinct signatures.
        add(b"external view view18087() = 1\nexternal view view19079() = 2"),
    ]
    paths = []
    for i, src in enumerate(yes + no):
        path = folder / f"s{i}.fem"
        path.write_bytes(src)
        paths.append(str(path))
    data = [json.loads(row) for row in run(ROOT, "env", "lean", "--run",
                                           "scripts/Ledger.lean", *paths).splitlines()]
    assert not marker.exists()
    assert len(data) == len(paths)
    assert all("error" not in x for x in data[:len(yes)]), data[:len(yes)]
    assert all("error" in x for x in data[len(yes):]), data[len(yes):]
    assert data[-1]["error"] == "duplicate ABI selector"
    assert data[1]["grant"] is None
    assert data[2]["methods"][0]["op"] == "total"
    assert [p["grant"] for p in data[3:5]] == [0, 2**256-1]
    assert data[5]["methods"][7]["name"] == "send"
    assert data[6]["methods"][2]["literal"] == 17
    assert len(data[7]["methods"]) == 18
    for p in data[:len(yes)]:
        plan, rt = ledger.assemble(p)
        init = ledger.creation(plan, rt)
        assert init.endswith(rt) and rt[plan["fail"]:plan["fail"]+4] == bytes.fromhex("5b5f5ffd")
        assert all(rt[plan["offsets"][m["name"]]] == 0x5b for m in p["methods"])
    print(f"Ledger accepted {len(yes)} forms and rejected {len(no)} unsupported sources")
    return data[0]


def rejection_tests(folder, parsed):
    raw = sample()
    bundle = folder / "bundle"
    bundle.mkdir()
    ledger.prepare(bundle, raw, parsed)
    (bundle / "LedgerBundle.lean").write_text("untrusted text")
    (bundle / "manifest.json").write_text("{}")
    for key, changed, expected in [
        ("source.fem", raw + b" ", "source mismatch"),
        ("abi.json", b"[]", "ABI differs"),
        ("plan.json", b"{}", "plan differs"),
        ("creation.hex", b"0xg1\n", "Invalid creation.hex"),
        ("runtime.hex", b"0xf\n", "Invalid runtime.hex"),
        ("LedgerBundle.lean", b"#eval IO.println 0", "proof differs"),
    ]:
        f = bundle / key
        before = f.read_bytes()
        f.write_bytes(changed)
        try:
            checker.audit(bundle, raw, parsed)
        except ValueError as err:
            assert expected in str(err), err
        else:
            raise AssertionError(f"accepted changed {key}")
        f.write_bytes(before)
    print("Ledger rejected substituted source, ABI, plan, images and proof")


def proof_test(parsed):
    # Change the target of pay, regenerating creation and the expected proof.
    # All envelope checks are bypassed. Only the Lean runtime check can reject.
    plan, rt = ledger.assemble(parsed)
    pc = plan["offsets"]["pay"] + 14
    bad = rt[:pc] + bytes([rt[pc] ^ 1]) + rt[pc+1:]
    cert = checker.certificate(sample(), plan, ledger.creation(plan, bad), bad)
    try:
        checker.replay(cert.encode())
    except SystemExit as err:
        if ("(kernel) application type mismatch" not in str(err)
                or "decide (table.check scheme client = true)" not in str(err)):
            raise
    else:
        raise AssertionError("kernel accepted altered pay jump")
    print("Lean rejected the modified pay jump with a matching new creation image")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--proof", action="store_true", help="also challenge the kernel with altered bytecode")
    args = parser.parse_args()
    WORK.mkdir(exist_ok=True)
    run(ROOT, "build", "FormalEVM.Proof.Ledger.Json")
    with TemporaryDirectory(dir=WORK) as tmp:
        parsed = parser_tests(Path(tmp))
        rejection_tests(Path(tmp), parsed)
    if args.proof:
        proof_test(parsed)
