"""Ledger parser, assembler and independent validation regression checks."""
import argparse
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import ledger
from package_replay import check_roots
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

    panel = (ROOT / "examples/ledgers/Panel.fem").read_bytes()
    split = (ROOT / "examples/ledgers/Split.fem").read_bytes()
    def change(rate):
        return split.replace(b"amount * 37 / 10000", rate)
    rewards = (ROOT / "examples/ledgers/Rewards.fem").read_bytes()
    def query(formula):
        return add(b"external view net(a: Provider, b: Provider) = " + formula)

    yes = [
        raw,
        (ROOT / "examples/historical/LiquidityToken.fem").read_bytes(),
        add(b"external view issued() = shares"),
        raw.replace(b"1000000", b"0"),
        raw.replace(b"1000000", str(2**256-1).encode()),
        raw.replace(b"creditsOf", b"points").replace(b"pay(", b"send("),
        raw.replace(b"external view decimals() = 0", b"external view decimals() = 17"),
        add(b"\n".join(f"external view v{i}() = {i}".encode() for i in range(18))),
        panel,
        panel.replace(b"b.units) / 4", b"b.units + 1) / 4"),
        add(b"external view half(a: Provider) = a.units / 2"),
        rewards,
        query(b"a.units - a.units"),
        query(b"b.units + a.units * 3 - (2 * a.units + a.units)"),
        query(b"a.units + b.units - (a.units - a.units / 2)"),
        query(b"3 * a.units + b.units - a.units / 2 * 2"),
        query(b"a.units * b.units + a.units - a.units * b.units"),
        split,
        change(b"amount - amount / 7"),
        change(b"amount / 9 * 7 / 10"),
        change(b"amount * 0 / 1"),
        change(b"amount"),
    ]
    no = [
        change(b"amount / 0"),
        change(b"amount * 11 / 10"),
        change(b"amount * 10 / 10").replace(b"1000000", str(2**255).encode()),
        split.replace(b"amount - fee", b"amount"),
        split.replace(b"collector.units += fee", b"collector.units += amount"),
        split.replace(b"sender, collector, fee", b"sender, to, fee"),
        split.replace(b"require amount <= sender.units", b""),
        split.replace(b"sender.units -= amount", b"sender.units -= fee"),
        query(b"a.units - b.units"),
        query(b"b.units + a.units * 3 - (2 * a.units + 2 * a.units)"),
        query(b"3 * a.units + b.units - (2 * b.units + a.units)"),
        query(b"a.units - b.units / 2"),
        query(b"a.units + b.units - (b.units + 1)"),
        panel.replace(b"b.units) / 4", b"b.units) / 0"),
        panel.replace(b"shares - a.units", b"a.units - shares"),
        # Non-disjoint ABI addresses can designate the same balance twice.
        add(b"external view combined(a: Provider, b: Provider) = a.units + b.units")
            .replace(b"1000000", str(2**256-1).encode()),
        panel.replace(b"1000000", str(2**255).encode()),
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
    assert data[8]["methods"][7]["expr"] == [
        "div", ["add", ["mul", ["lit", 3], ["units", False]], ["units", True]], ["lit", 4]]
    assert data[8]["methods"][8]["expr"] == ["sub", ["shares"], ["units", False]]
    for p in data[:len(yes)]:
        plan, rt = ledger.assemble(p)
        init = ledger.creation(plan, rt)
        assert init.endswith(rt) and rt[plan["fail"]:plan["fail"]+4] == bytes.fromhex("5b5f5ffd")
        assert all(rt[plan["offsets"][m["name"]]] == 0x5b for m in p["methods"])
    print(f"Ledger accepted {len(yes)} forms and rejected {len(no)} unsupported sources")
    return data[0], data[8], data[len(yes)-5]


def report_tests():
    def report(name, axioms="propext, Classical.choice, Quot.sound"):
        return f"'{name}' depends on axioms: [{axioms}]\n"

    first, second = checker.ROOTS
    check_roots(report(first), first)
    check_roots(report(first) + report(second), checker.ROOTS)
    for extra in ("", report(first), report(second, "sorryAx"),
                  report(second) + report("Additional"), report(second) + "warning: replay"):
        try:
            check_roots(report(first) + extra, checker.ROOTS)
        except ValueError:
            continue
        raise AssertionError("accepted missing, unexpected, or untrusted root")


def rejection_tests(folder, parsed):
    raw = sample()
    bundle = folder / "bundle"
    bundle.mkdir()
    ledger.prepare(bundle, raw, parsed)
    plan, rt = ledger.assemble(parsed)
    proof = checker.certificate(raw, plan, ledger.creation(plan, rt), rt)
    missing = proof.split("theorem observed :")[0] + "#print axioms delivered\nend LedgerBundle\n"
    assert len(missing) < len(proof)
    (bundle / "LedgerBundle.lean").write_text(proof)
    (bundle / "manifest.json").write_text("{}")
    for key, changed, expected in [
        ("source.fem", raw + b" ", "source mismatch"),
        ("abi.json", b"[]", "ABI differs"),
        ("plan.json", b"{}", "plan differs"),
        ("creation.hex", b"0xg1\n", "Invalid creation.hex"),
        ("runtime.hex", b"0xf\n", "Invalid runtime.hex"),
        ("LedgerBundle.lean", missing.encode(), "proof differs"),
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


def policy_tests(folder):
    raw = (ROOT / "examples/ledgers/Restricted.fem").read_bytes()
    window = (raw.replace(b"contract Restricted", b"contract Windowed")
              .replace(b"const cap = 100000", b"const cap = 25000")
              .replace(b"require amount <= cap", b"require 5 < amount && amount <= cap")
              .replace(b"require spender != msg.sender", b"require spender == msg.sender"))
    split = (ROOT / "examples/ledgers/Split.fem").read_bytes().replace(
        b"let sender =", b"require collector != to && amount <= 2^255\n    let sender =")
    yes = [raw, window, split]
    no = [
        raw.replace(b"require to != zero", b"require to != unknown"),
        raw.replace(b"require to != zero", b"require to != amount"),
        raw.replace(b"require to != zero", b"require to != zero else Undeclared"),
        raw.replace(b"require to != zero", b"require 0 < to.units"),
        raw.replace(b"require amount <= cap", b"require amount + 1 <= cap"),
        raw.replace(b"let sender = Provider(msg.sender)",
                    b"let sender = Provider(msg.sender)\n    require sender != to"),
        raw.replace(b"limit(owner, spender) = amount",
                    b"limit(owner, spender) = amount\n    require spender != owner"),
        raw.replace(b"const cap = 100000", b"const cap = 2^256"),
        raw.replace(b"require to != zero", b"require to != zero\n    " * 6),
    ]
    paths = []
    for i, src in enumerate(yes + no):
        path = folder / f"policy{i}.fem"
        path.write_bytes(src)
        paths.append(str(path))
    data = [json.loads(row) for row in run(ROOT, "env", "lean", "--run",
                                           "scripts/Ledger.lean", *paths).splitlines()]
    assert len(data) == len(paths)
    assert all("error" not in x for x in data[:len(yes)]), data[:len(yes)]
    assert all("error" in x for x in data[len(yes):]), data[len(yes):]
    assert "entry budget" in data[-1]["error"]
    assert data[0]["methods"][-1]["conditions"] == [
        ["ne", ["arg", 0], ["addr", 0]], ["ne", ["arg", 1], ["addr", 0]],
        ["le", ["arg", 2], ["lit", 100000]]]
    assert data[1]["methods"][-2]["conditions"][-1] == ["eq", ["arg", 0], ["sender"]]
    assert data[1]["methods"][-1]["conditions"][-2] == ["lt", ["lit", 5], ["arg", 2]]
    assert data[2]["methods"][-1]["conditions"][-1] == ["le", ["arg", 2], ["lit", 2**255]]
    artifacts = [(src, *ledger.assemble(p)) for src, p in zip(yes, data)]
    assert artifacts[0][2] != artifacts[1][2] and data[0]["abi"] == data[1]["abi"]
    print(f"Ledger policies accepted {len(yes)} forms and rejected {len(no)} unsupported sources")
    return artifacts


def policy_proofs(artifacts):
    for src, plan, rt in artifacts:
        proof = checker.certificate(src, plan, ledger.creation(plan, rt), rt)
        checker.replay(proof.encode(), "LedgerBundle", checker.ROOTS)
        print("Kernel checked policy of", plan["name"])
    src, plan, rt = artifacts[0]
    pc = plan["offsets"]["transferFrom"] + 11
    first, second, last = [ledger.guard(g, 9) for g in plan["methods"][-1]["conditions"]]
    assert rt[pc:].startswith(first + second + last)
    # Keep the same stack, jump destinations and total success price.
    reject_image(src, plan, rt[:pc] + second + first + rt[pc+len(first+second):], "policy order")
    reject_image(src, plan, rt[:pc] + second + rt[pc+len(first):], "policy ABI argument")
    cap = pc + len(first+second) + last.index((100000).to_bytes(3, "big"))
    reject_image(src, plan, rt[:cap] + (100001).to_bytes(3, "big") + rt[cap+3:], "policy limit")
    # Reuse the exact bytes under a modified declaration to test the source link.
    other = src.replace(b"const cap = 100000", b"const cap = 100001")
    reject_image(other, plan, rt, "policy source", check="(DSL.Source.parse sourceBytes).toOption = some scheme.program")


def reject_image(raw, plan, bad, label, check="decide (table.check scheme client = true)"):
    # Regenerate creation and the expected proof for the altered image.
    # Bypass the envelope so Lean checks the altered source or image directly.
    cert = checker.certificate(raw, plan, ledger.creation(plan, bad), bad)
    try:
        checker.replay(cert.encode(), "LedgerBundle", checker.ROOTS)
    except SystemExit as err:
        report = str(err)
        if check not in report or not ("(kernel) application type mismatch" in report or
                "Tactic `decide` proved that the proposition" in report and "is false" in report):
            raise
    else:
        raise AssertionError(f"kernel accepted altered {label}")
    print(f"Lean rejected the modified {label} with a matching new creation image")


def journal_test():
    run(ROOT, "build", "FormalEVM.Proof.Ledger.History", "FormalEVM.DSL.Ledger.Series")
    report = run(ROOT, "env", "lean", "--trust=0", "tests/LedgerJournal.lean")
    check_roots(report, (
        "FormalEVM.DSL.Ledger.Journal.explains",
        "FormalEVM.DSL.Ledger.Journal.Series.fromGenesis",
        "FormalEVM.Proof.Ledger.history",
        "FormalEVM.Proof.Ledger.Package.accounting",
        "FormalEVM.Proof.Ledger.Package.observed",
    ))
    print("Ledger balances checked against receipts without assuming disjoint allowance keys")


def proof_test(parsed, panel, split):
    plan, rt = ledger.assemble(parsed)
    pc = plan["offsets"]["pay"] + 14
    bad = rt[:pc] + bytes([rt[pc] ^ 1]) + rt[pc+1:]
    reject_image(sample(), plan, bad, "pay jump")

    plan, rt = ledger.assemble(panel)
    # Substitute ADD for MUL in weighted(), preserving stack height and byte length.
    pc = rt.index(bytes.fromhex("60 03 02 01 04"), plan["offsets"]["weighted"]) + 2
    bad = rt[:pc] + b"\x01" + rt[pc+1:]
    raw = (ROOT / "examples/ledgers/Panel.fem").read_bytes()
    reject_image(raw, plan, bad, "weighted arithmetic")

    plan, rt = ledger.assemble(split)
    # Preserve stack, ABI, logs and all jump destinations, but change the commission.
    pc = rt.index(bytes.fromhex("61 27 10 60 25"), plan["offsets"]["distribute"]) + 4
    bad = rt[:pc] + b"\x26" + rt[pc+1:]
    raw = (ROOT / "examples/ledgers/Split.fem").read_bytes()
    reject_image(raw, plan, bad, "distribution rate")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--proof", action="store_true", help="also challenge the kernel with altered bytecode")
    args = parser.parse_args()
    report_tests()
    WORK.mkdir(exist_ok=True)
    run(ROOT, "build", "FormalEVM.Proof.Ledger.Json")
    with TemporaryDirectory(dir=WORK) as tmp:
        parsed, panel, split = parser_tests(Path(tmp))
        rejection_tests(Path(tmp), parsed)
        policies = policy_tests(Path(tmp))
    if args.proof:
        journal_test()
        proof_test(parsed, panel, split)
        policy_proofs(policies)
