"""Exercise live Lean evaluation, image binding and gas table coverage."""
from hashlib import sha256
import json
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch

import three_pool_gas as gas
from test_market import rejected


def main():
    # Run the actual replay once. Reuse its unmodified result for file controls.
    data, axioms = gas.evaluate()
    with TemporaryDirectory() as temp, patch.object(gas, "evaluate", return_value=(data, axioms)):
        report = gas.report()
        assert report["format"] == "hence-three-pool-gas-v3"
        assert report["basis"]["axioms"] == axioms
        assert report["basis"]["entryRule"] == gas.ENTRY_RULE
        assert report["profiles"]["local"]["rule"] == gas.LOCAL["rule"]
        images = {}
        for key, option in (("client", "runtime"), ("lp", "lp"), ("coin", "coin")):
            image = bytes(data[key])
            assert report["images"][key] == {"bytes": len(image), "sha256": sha256(image).hexdigest()}
            path = Path(temp) / (key + ".hex")
            images[option] = path
            changed = image[:-1] + bytes([image[-1] ^ 1])
            path.write_text("0x" + changed.hex() + "\n")
            rejected(lambda: gas.report(**images), f"{key} bytecode differs")
            path.write_text(image.hex())
        assert gas.report(**images) == report
        folder = Path(temp) / "gas"
        line = gas.publish(report, folder)
        path = folder / "report.json"
        assert json.loads(path.read_bytes()) == report
        assert line == "Replayed ThreePoolGas. SHA256 " + json.dumps({"report.json": sha256(path.read_bytes()).hexdigest()})
        assert gas.publish(report, folder) == line
        (folder / "extra").touch()
        rejected(lambda: gas.publish(report, folder), "report differs")
        (folder / "extra").unlink()
        path.write_bytes(b"{}")
        rejected(lambda: gas.publish(report, folder), "report differs")
        assert path.read_bytes() == b"{}"

    rows = report["methods"]
    assert len(rows) == len(data["methods"])
    expected = {i for profile in gas.PROFILES for i in data[profile]["indices"]}
    eligible = {i for i, h in enumerate(data["methods"]) if h["local"]}
    getters = set(data["getters"]["indices"])
    assert getters and getters <= eligible
    assert expected == set(range(len(rows)))
    local_views = {i for i in eligible if rows[i]["view"]}
    local_actions = eligible - local_views
    assert getters < local_views and local_actions
    paired = {h["signature"].split("(")[0] for h in rows
              if gas.PROFILES.get(h["profile"], {}).get("peers") == ["coin", "lp"]}
    assert paired == {"add_liquidity", "remove_liquidity", "remove_liquidity_imbalance",
                      "remove_liquidity_one_coin"}
    assert {rows[i]["staticLocal"] for i in eligible} == {True, False}
    for i, (method, row) in enumerate(zip(data["methods"], rows, strict=True)):
        assert row["signature"] == method["signature"]
        assert int(row["selector"], 16) == method["selector"]
        assert row["entryFee"] == method["entryFee"] > 0
        assert row["staticLocal"] == (i in eligible and method["view"])
        assert row["status"] == "conditional" and row["profile"] in gas.PROFILES
        assert row["body"] > 0
        assert row["frame"] == row["entryFee"] + row["body"] + (0 if row["view"] else 105)
        if i in eligible:
            assert "denialFrame" not in row
            assert row["reads"] is None
            assert gas.PROFILES[row["profile"]]["local"]
            assert (row["profile"] == "getters") == (i in getters)
        elif gas.PROFILES[row["profile"]].get("variablePaths"):
            assert row["reads"] is None and not method["view"]
            assert row["denialFrame"] == row["frame"]
        else:
            assert row["denialFrame"] == row["frame"] + 5
            assert row["reads"] and all(r["peerGas"] > 0 for r in row["reads"])

    # Presentation is independent of baseline prices and DSL row positions.
    # These controls exercise the formatter only, never a source of proof data.
    changed = dict(data, methods=list(reversed(data["methods"])))
    for key in gas.PROFILES:
        indices = [len(rows) - 1 - j for j in data[key]["indices"]]
        changed[key] = dict(data[key], indices=indices)
    assert gas.methods(changed) == list(reversed(rows))
    def rewrite(i, **patch):
        methods = data["methods"].copy()
        methods[i] = dict(methods[i], **patch)
        return gas.methods(dict(data, methods=methods))

    writable = next(iter(local_actions))
    rejected(lambda: rewrite(writable, staticLocal=True), "Invalid local eligibility")
    rejected(lambda: rewrite(writable, local=1), "Invalid local eligibility")
    rejected(lambda: rewrite(writable, view=0), "Invalid local eligibility")
    rejected(lambda: rewrite(writable, entryFee=0), "Invalid entry fee")
    rejected(lambda: rewrite(next(iter(expected - eligible)), local=True), "duplicate method index")
    rejected(lambda: rewrite(next(iter(getters)), staticLocal=False), "duplicate method index")
    rejected(lambda: rewrite(writable, local=False), "duplicate method index")
    rejected(lambda: rewrite(writable, view=True, staticLocal=True), "duplicate method index")

    for profile in gas.PROFILES:
        group = data[profile]
        i = group["indices"][0]
        first, *rest = group["rows"]
        if "denialFrame" in first:
            denied = dict(first, denialFrame=first["denialFrame"] - 1)
            wrong = dict(data, **{profile: dict(group, rows=[denied, *rest])})
            rejected(lambda: gas.methods(wrong), "Invalid client denial budget")
        altered = dict(first, frame=first["frame"] + 1)
        shifted = dict(data, **{profile: dict(group, rows=[altered, *rest])})
        rejected(lambda: gas.methods(shifted), "Frame must equal")
        short = dict(first, frame=first["frame"] - 1)
        low = dict(data, **{profile: dict(group, rows=[short, *rest])})
        rejected(lambda: gas.methods(low), "Frame must equal")
        missing = gas.methods(dict(data, **{profile: dict(group, rows=None)}))
        fallback = "existential" if i in eligible else "unknown"
        assert all(missing[j]["frame"] is None and missing[j]["status"] == fallback
                   for j in group["indices"])
        different = dict(first, signature="different()")
        wrong = dict(data, **{profile: dict(group, rows=[different, *rest])})
        rejected(lambda: gas.methods(wrong), "does not match")
    rejected(lambda: gas.parse("READ_GAS {}"), "axiom report")
    print(f"ThreePool gas: {len(rows)} entry fees, {len(expected)} numerical frame bounds, "
          f"{len(local_views)} local views, {len(local_actions)} local writes, "
          f"{len(expected - eligible)} methods with peers")


if __name__ == "__main__":
    main()
