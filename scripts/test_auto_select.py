"""Replay opt-in layout selection on synthetic sources and reject an incompatible upgrade."""
import argparse
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import auto
import auto_layouts
import auto_tune
import auto_upgrade
from test_auto_workload import score, rejected
import verify_auto as check


PAIR = b"""contract Measurements {
  state width, height: Nat
  invariant width <= 255
  invariant height <= 65535
  external put(w: Nat, h: Nat) {
    require w <= 255
    require h <= 65535
    width = w
    height = h
  }
  external view columns() = width
  external view rows() = height
}
"""

TRIPLE = b"""contract Sensor {
  state height, width, age: Nat
  invariant height <= 255
  invariant width <= 65535
  invariant age <= 999999
  external take(w: Nat, h: Nat) {
    require w <= 65535
    require h <= 255
    width = w
    height = h
  }
  external reset(a: Nat) {
    require a <= 999999
    age = a
  }
  external view tally() = height + width
}
"""

READS = check.obj(dict(version=1, calls=[
    dict(method="put", args=[1, 1]), dict(method="rows", weight=5000),
    dict(method="columns", weight=5000)]))


def run(base, label, raw, workload=None, *, auto_pack=True):
    folder = base / label
    folder.mkdir()
    ast = check.parse(raw)
    selected, report = auto_tune.select(folder, raw, ast, workload, auto_pack=auto_pack)
    best = score(report)
    image = check.checked_image(selected, ast)
    if auto_pack:
        assert report["version"] == 2 and report["generated"] == (workload is None)
        layouts = report["layouts"]
        assert len(layouts) <= 1 + auto_layouts.MAX_PACKED
        layout = layouts[best["layout"]]
        assert layout["slots"] == image.slots
        assert layout["packing"] == [vars(p) for p in image.packing]
        scores = {k: min(r["total"] for r in report["candidates"].values() if r["layout"] == k)
                  for k in layouts}
        print(f"{label}: {len(report['candidates'])} images, weighted gas {scores}, "
              f"winner {report['winner']}", flush=True)
    else:
        assert report["version"] == 1 and "layouts" not in report
        assert not image.packing
    return selected, ast, report


def artifact(path, raw, parsed):
    _, _, _, manifest = check.evidence(path, raw, parsed, create=True)
    (path / "manifest.json").write_bytes(manifest)
    return auto_upgrade.Artifact.read(path / "source.hence", path)


def scenarios(base):
    picked, ast, pair = run(base, "both", PAIR)
    image = check.checked_image(picked, ast)
    assert image.packing and score(pair)["total"] < pair["candidates"]["default"]["total"]
    observed = pair["observed"]["calls"]
    for key, state in zip(pair["sequence"], [0, 1, 1, 1], strict=True):
        row = observed[key]
        assert row["result"] == "success" and row["state"]["fields"] == {"width": state, "height": state}
    for key in pair["sequence"][-2:]:
        assert observed[key]["output"] == "0x" + f"{1:064x}"
    rejected(lambda: auto_tune.select(base, PAIR, ast, READS, pack=True, auto_pack=True),
             "mutually exclusive")

    normal, later, reads = run(base, "reads", PAIR, READS)
    assert score(reads)["layout"] == "default" and len(reads["layouts"]) == 3
    old, new = artifact(picked, PAIR, ast), artifact(normal, PAIR, later)
    rejected(lambda: auto_upgrade.assemble(old, new), "migration")
    rejected(lambda: auto_upgrade.assemble(new, old), "migration")
    # Changing input order must preserve both the lane split and the occupied key.
    edited = PAIR.replace(b"width, height", b"height, width")
    updated = check.parse(edited)
    restored = base / "updated"
    restored.mkdir()
    auto.prepare(restored, edited, updated, pinned=auto.previous(picked))
    same = check.checked_image(restored, updated)
    assert same.packing == image.packing and same.slots == image.slots

    _, _, triple = run(base, "triple", TRIPLE)
    best = score(triple)
    layout = triple["layouts"][best["layout"]]
    low_high, = layout["packing"]
    assert {low_high["low"], low_high["high"]} == {"height", "width"}
    assert best["total"] < min(v["total"] for v in triple["candidates"].values()
                               if v["layout"] in ("default", "packed1"))
    assert triple["observed"]["calls"][triple["sequence"][-1]]["output"] == "0x" + f"{2:064x}"

    unbounded = PAIR.replace(b"invariant height <= 65535", b"")
    _, _, report = run(base, "insufficient-bounds", unbounded)
    assert list(report["layouts"]) == ["default"]
    run(base, "unaltered", PAIR, auto_layouts.samples(PAIR, ast), auto_pack=False)

    edges = check.obj(dict(version=1, calls=[
        dict(method="put", args=[255, 65535], expect="success"),
        dict(method="put", args=[256, 1], expect="revert"),
        dict(method="put", args=[0, 2**256-1], expect="revert"),
        dict(input="0x01", expect="revert")]))
    _, _, bounded = run(base, "edges", PAIR, edges)
    assert score(bounded)["layout"] != "default"
    for tx in bounded["observed"]["calls"].values():
        assert tx["state"]["fields"] == {"width": 255, "height": 65535}


def linked(base):
    src, target = base / "test.hence", base / "package"
    src.write_bytes(TRIPLE)
    auto_tune.run(src, target, None, verify=False, auto_pack=True)

    def replay():
        auto_tune.run(src, target, None, verify=True, auto_pack=True)

    replay()
    path = target.with_suffix(".gas.json")
    raw = path.read_bytes()
    data = json.loads(raw)
    chosen = score(data)["layout"]
    data["layouts"][chosen]["packing"][0]["bits"] += 1
    path.write_bytes(check.obj(data))
    rejected(replay, "report differs")
    path.write_bytes(raw)
    (target / "runtime.hex").write_bytes(b"0x00\n")
    rejected(replay, "delivered runtime.hex")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linked", action="store_true", help="build, replay, mutate layout and runtime")
    args = parser.parse_args()
    check.WORK.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=check.WORK) as work:
        scenarios(Path(work))
        if args.linked:
            linked(Path(work))
    print("Scalar layout search passed")
