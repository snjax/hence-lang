"""Reproduce V1 path certificates and optionally replay a changed DSL in Lean."""
import argparse
import json
import subprocess

import segments
from segments import ROOT

SPECS = {"query": "Quote", "route": "Route", "route_entry": "RouteEntry", "liquidity": "Liquidity"}


def specs():
    for key, stem in SPECS.items():
        yield ROOT / "scripts" / f"market_{key}.json", ROOT / "Hence/Market" / f"{stem}Paths.lean"


def reference():
    for spec, output in specs():
        (_, text), = segments.generate(spec, output)
        assert text.encode() == output.read_bytes(), output
        assert text.count("IR.Region.scan_drop") == len(json.loads(spec.read_text())["fragments"]), output
        assert "native_decide" not in text, output
        # Preserve the goals of the independent per-step generator. In particular
        # a PUSH4 deposit threshold may change while its instruction stays put.
        plan = json.loads(spec.read_text())
        image = segments.read_code(spec.parent / plan["runtime"])
        labels = json.loads((spec.parent / plan["labels"]).read_text())
        for row in segments.resolve(image, labels, plan["fragments"]):
            goal = segments.segment(*row, code=image).split(" := by\n", 1)[0]
            assert goal + " := by\n" in text, row[0]

    # The smaller Exchange links the same four queries at different PCs and
    # has a different return stack in the shared continuation.
    rows = json.loads((ROOT / "scripts/market_query.json").read_text())["fragments"]
    queries = [(start.removesuffix(".body"), start, end, stack)
               for _, start, end, stack in rows[:-1]]
    queries += [("amount", rows[-1][1], rows[-1][2], "r"), ("selector", "query", "identity", "n r")]
    text = segments.render("Hence.Exchange.QueryPaths", queries,
                           code=segments.read_code(ROOT / "backend/exchange.runtime.hex"),
                           labels=json.loads((ROOT / "backend/exchange.json").read_text()),
                           imports=["Hence.Exchange.Code", "Hence.Proof.Blocks"])
    assert text.encode() == (ROOT / "Hence/Exchange/QueryPaths.lean").read_bytes()


def boundaries():
    # Neither byte of this PUSH2 payload is an instruction. Only the actual
    # SLOAD after it splits the region.
    code = bytes.fromhex("615754545f00")
    rows = [("a", "start", {"run": 0}, ""), ("b", "start", {"run": 1}, "")]
    assert list(segments.resolve(code, {"start": 0}, rows)) == [
        ("a", 0, 3, ""), ("b", 4, 5, "")]

    def reject(links, end, raw=code):
        try:
            list(segments.resolve(raw, links, [("bad", "start", end, "")]))
        except ValueError:
            return
        raise AssertionError((links, end, raw.hex()))

    reject({}, {"run": 0})
    reject({"start": 1}, {"run": 0})
    reject({"start": False}, {"run": 0})
    reject({"start": 3, "earlier": 0}, "earlier")
    for stop in ("missing", 3, {"run": -1}, {"run": 2}, {"run": True}):
        reject({"start": 0}, stop)
    reject({"start": 0}, {"run": 0}, bytes.fromhex("6100"))


def shifted():
    from market_replay import DEFAULT, check, lake_build, market

    source = DEFAULT.read_text()
    add = "amount <= maxTokens && minted >= minLiquidity"
    remove = "eth >= minEth && tokens >= minTokens"
    changed = source.replace(add, "minted > minLiquidity && amount <= maxTokens && amount < maxTokens")
    changed = changed.replace(remove, "tokens > minTokens")
    empty = source.replace(add + " && ", "").replace("require " + remove, "")
    original = json.loads((ROOT / "backend/market.json").read_text())
    plans = market.trade_plans([changed, empty])
    lake_build.build("Hence.Proof.Blocks", "Hence.Proof.MemOps", "Hence.IR.Scan",
                     "Hence.IR.Region.Steps", stdout=subprocess.DEVNULL)
    for plan, bare in zip(plans, [False, True], strict=True):
        code, labels, _ = market.link_runtime(plan)
        assert all(labels[k] != original[k] for k in ("issued", "refundShares", "routeOutput"))
        for name in ("addPriced", "removePriced"):
            assert (labels[name + ".checked"] == labels[name] + 1) == bare
        init = market.lp.creation({"slots": [], "initial": []}, {}, code)
        header = market.lean_module("Market", code, init, labels["reject"])
        header = header.replace("maxRecDepth 12000", "maxRecDepth 64000")
        header = header.replace("maxHeartbeats 3000000", "maxHeartbeats 16000000")
        parts = ["import Hence.IR.Scan\nimport Hence.IR.Region.Steps\nimport Hence.Proof.Blocks\nimport Hence.Proof.MemOps", header]
        # Render all certificates. Keep the linked regression small by replaying
        # both modified guards, their successors and one later route in Lean.
        replay = {"addLimit", "addFits", "removeLimit", "removeOwner", "maxima", "queryInput"}
        for spec, _ in specs():
            data = json.loads(spec.read_text())
            rows = data["fragments"]
            options = {k: data[k] for k in ("scan_region", "symbolic_wide") if k in data}
            segments.render(data["namespace"], rows, code=code, labels=labels, imports=[],
                            **options)
            selected = [row for row in rows if row[0] in replay]
            replay.difference_update(row[0] for row in selected)
            if selected:
                ns = data["namespace"]
                parts.append(f"namespace {ns}\nopen EVM\nset_option maxRecDepth 16000")
                for row in segments.resolve(code, labels, selected):
                    parts.append(segments.segment(*row, code=code, **options))
                parts.append(f"end {ns}")
        assert not replay, replay
        try:
            check("\n".join(parts))
        except subprocess.CalledProcessError as error:
            raise AssertionError(error.stdout + error.stderr) from error


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linked", action="store_true", help="recompile a variant and replay in Lean")
    args = parser.parse_args()
    reference()
    boundaries()
    print("Market and Exchange certificates reproduced, bad boundaries rejected")
    if args.linked:
        shifted()
        print("Shifted Market path certificates checked in Lean")
