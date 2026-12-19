"""Recompute every cell charge and audit the measurements against exact proof artifacts."""
import argparse
import hashlib
import json
from pathlib import Path

from audit import check_bytes, check_source, fields
from cell import FORMULAS, digests
from report import FAMILIES, OUT, WORK, check_report, metrics, snapshot
from run import MAX, hexfile, intrinsic, word
from toolchain import ROOT

SNAPSHOT = OUT / "cells.json"


def store(x, n):
    if x == n:
        return 100
    return 2900 if x else 20_000


def check_calls(calc, row, meter):
    read = meter["readSelector"].to_bytes(4, "big")
    update = meter["updateSelector"].to_bytes(4, "big")
    read_fee = 61 + 2100
    pre = meter["inlineGas"] + (82 if meter["layout"] == "plain" else 95)
    expected = {"read": {"initial": intrinsic(read) + read_fee, "final": intrinsic(read) + read_fee,
                         "readTail": intrinsic(read + b"\xff") + read_fee},
                "write": {},
                "revert": {"unknown": intrinsic(bytes(36)) + 74, "valueRead": intrinsic(read) + 53,
                           "valueUpdate": intrinsic(update + word(1)) + 74}}
    for i in range(36):
        expected["revert"][f"short{i}"] = intrinsic((update + word(1))[:i]) + 74

    def put(key, x, y):
        entry = intrinsic(update + word(y) + (b"\xfe\xff" if key == "tail" else b""))
        n = calc(x, y)
        if n > MAX:
            expected["revert"][key] = entry + 2100 + pre
            return x
        gross = entry + 2100 + pre + store(x, n) + 13
        expected["write"][key] = gross - (min(4800, gross//5) if x and not n else 0)
        return n

    x = 0
    for i, y in enumerate((0, 2, 7, MAX, MAX, 0, 99)):
        x = put(f"sequence{i}", x, y)
    for key, x, y in (("maxZero", MAX, 0), ("zeroMax", 0, MAX), ("maxMax", MAX, MAX),
                      ("odd", MAX - 2, MAX - 4), ("oneMax", 1, MAX), ("oneZero", 1, 0),
                      ("half", 1 << 255, 1 << 255), ("exact", MAX - 1, 1), ("tail", 2, 3)):
        put(key, x, y)
    assert row["calls"] == expected, "receipt charges differ from contract model"

    limits = {}
    for temp, entry, load in (("cold", 0, 2100), ("warm", 4300, 100)):
        for key, x, y in (("read", 11, None), ("noop", 0, 0), ("create", 0, 2),
                          ("replace", 5, 7), ("reduce", 1, 0), ("maximum", MAX, 0)):
            n = x if y is None else calc(x, y)
            if y is None:
                need = charge = load + 61
                refund = 0
            else:
                charge = load + pre + store(x, n) + 13
                need = max(charge, load + pre + 2301)
                gross = intrinsic(update + word(y)) + entry + charge
                refund = min(4800, gross//5) if x and not n else 0
            reason = "out of gas" if need == charge else "out of gas: not enough gas for reentrancy sentry"
            limits[f"{temp}.{key}"] = {"x": x, "y": y, "return": n, "minimum": need,
                                       "charge": charge, "refund": refund, "oneLess": reason}
    assert row["admission"] == limits


def audit(name, report, artifacts):
    folder = (artifacts or WORK) / name
    check_report(report)
    assert report["sha256"] == digests(name, folder), "source, ABI or certificate changed"
    row = report["results"][0]
    init, runtime = check_bytes(row, folder / "creation.hex", folder / "runtime.hex")
    fragment = hexfile(folder / "inline.hex")
    if artifacts:
        manifest = json.loads((artifacts / "manifest.json").read_text())["images"][name]
        assert manifest["source"] == f"examples/cells/{name}.hence"
        for label in ("meter", "abi"):
            assert manifest[label] == f"{name}/{label}.json"
        for label, code in (("creation", init), ("runtime", runtime), ("inline", fragment)):
            assert manifest[label] == {"bytes": len(code), "file": f"{name}/{label}.hex",
                                       "sha256": hashlib.sha256(code).hexdigest()}
    proof = (folder / "Certificate.lean").read_text()
    source = (ROOT / "examples/cells" / (name + ".hence")).read_bytes()
    check_source(name, proof, source)
    meter = json.loads((folder / "meter.json").read_text())
    for label, code in (("init", init), ("rt", runtime), ("fragment", fragment)):
        literal = fields(proof, rf"^def {label} : Bytes := (\[[0-9, ]+\])$")
        assert bytes(json.loads(literal)) == code
    plain = meter["layout"] == "plain"
    assert meter["layout"] == ("plain" if name == "Sample" else "checked")
    inline = "InlinePlain" if plain else "Inline"
    costs = fields(proof, rf"^theorem inlined : {inline} method fragment (\d+) (\d+) where$")
    assert tuple(map(int, costs)) == (meter["inlineGas"], meter["inlinePeak"])
    base = 32000 + intrinsic(init) + 2*((len(init)+31)//32)
    assert base == meter["creationIntrinsic"] and base + 20 == row["deploy_with_value"]
    assert base + meter["creationFrame"] + 200*len(runtime) == row["deploy"] == meter["deployment"]
    assert f"Proof.Cell.Tight.Certified {str(plain).lower()} Examples.{name} init rt" in proof
    assert f'{base} {row["deploy"]} {meter["inlineGas"]} :=' in proof
    assert f'(readSelector := {meter["readSelector"]}) (updateSelector := {meter["updateSelector"]})' in proof
    check_calls(FORMULAS[name], row, meter)


def tables(reports, artifacts):
    assert reports.keys() == FORMULAS.keys()
    summary = [["contract", "metric", "n", "wins", "ties", "candidate", *FAMILIES]]
    calls = [["contract", "metric", "case", "candidate", *FAMILIES, "candidate_minus_best"]]
    limits = [["contract", "case", "minimum_frame_gas", "frame_charge", "refund", "one_less"]]
    for name, report in reports.items():
        audit(name, report, artifacts)
        candidate, *others = report["results"]
        for key, limit in candidate["admission"].items():
            limits.append([name, key, limit["minimum"], limit["charge"], limit["refund"], limit["oneLess"]])
        for key, group in metrics(name, candidate):
            families = [[dict(metrics(name, row))[key] for row in others
                         if any(label.startswith(f + "/") for label in row["settings"])] for f in FAMILIES]
            assert all(row.keys() == group.keys() for family in families for row in family)
            wins = ties = 0
            for case, n in group.items():
                best = [min(row[case] for row in family) for family in families]
                delta = n - min(best)
                wins += delta < 0
                ties += delta == 0
                if case:
                    calls.append([name, key, case, n, *best, delta])
            totals = [min(sum(row.values()) for row in family) for family in families]
            summary.append([name, key, len(group), wins, ties, sum(group.values()), *totals])
    return {"cells": summary, "cells.calls": calls, "cells.admission": limits}


def main():
    if not __debug__:
        raise RuntimeError("Run without -O, the input checks require assertions.")
    cli = argparse.ArgumentParser(description=__doc__)
    mode = cli.add_mutually_exclusive_group()
    mode.add_argument("--offline", action="store_true", help="audit the tracked measurement snapshot")
    mode.add_argument("--write", action="store_true", help="replace the snapshot with measured values")
    cli.add_argument("--artifacts", type=Path, help="audit a release directory, including manifest.json")
    args = cli.parse_args()
    path = SNAPSHOT if args.offline else WORK / "cell.json"
    data = json.loads(path.read_text())
    rendered = tables(data, args.artifacts)
    if args.write:
        SNAPSHOT.write_text(snapshot(data))
    elif not args.offline and json.loads(SNAPSHOT.read_text()) != data:
        raise ValueError("changed cell measurements or certificates")
    for name, rows in rendered.items():
        path = OUT / (name + ".tsv")
        body = "".join("\t".join(map(str, row)) + "\n" for row in rows)
        if args.write:
            path.write_text(body)
        elif path.read_text() != body:
            raise ValueError(f"changed measurements in {path}")
        print(f"{path.relative_to(ROOT)} ({len(rows)-1} rows)")


if __name__ == "__main__":
    main()
