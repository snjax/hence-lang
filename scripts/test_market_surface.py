"""The V1 router follows the ABI. Quote roles follow the elaborated bodies."""
import csv
import json

import lake_build

ROOT = lake_build.ROOT
EXAMPLES = ROOT / "examples/historical"


def export(profile, source, error=None):
    result = lake_build.run(ROOT, "env", "lean", "--run", "scripts/MarketSurface.lean",
                            profile, input=source, text=True, capture_output=True)
    if error:
        assert result.returncode and error in result.stderr and not result.stdout, result
        return
    assert result.returncode == 0, result
    plan = json.loads(result.stdout)
    assert plan["balanceOf"] == 0x70A08231
    for index, row in enumerate(plan["abi"]):
        assert row["index"] == index and row["canonical"].startswith(row["name"] + "(")
        args = row["canonical"].split("(")[1][:-1]
        assert row["size"] == 4 + 32 * (args.count(",") + 1 if args else 0)
    for q in plan["quotes"]:
        abi = plan["abi"][q["index"]]
        assert q == dict(abi, direction=q["direction"], exact=q["exact"])
    return plan


def main():
    lake_build.build("FormalEVM.DSL.Exchange.Actions", "FormalEVM.IR.Auto.MarketSurface")
    source = (EXAMPLES / "Exchange.fem").read_text()
    actions = (EXAMPLES / "ExchangeActions.fem").read_text()
    base = export("exchange", source)
    market = export("market", actions)
    with (ROOT / "bench/results/history/abi-current.tsv").open() as f:
        entries = list(csv.DictReader(f, delimiter="\t"))
    for profile, count, data in [("ExchangeSpec", 16, base), ("Market", 34, market)]:
        reference = {e["signature"]: int(e["selector_or_topic"], 16)
                     for e in entries if e["contract"] == profile and e["kind"] == "function"}
        assert len(data["abi"]) == count
        assert {e["canonical"]: e["tag"] for e in data["abi"]} == reference
    assert market["abi"][:16] == base["abi"] and market["quotes"] == base["quotes"]
    roles = [(d, e) for d in ("ethToToken", "tokenToEth") for e in ("input", "output")]
    assert [(q["direction"], q["exact"]) for q in base["quotes"]] == roles

    # Service declarations after the imported base must also follow the input.
    head, tail = actions.split("  external tokenToExchangeSwapInput", 1)
    swaps = ("tokenToExchangeSwapInput" + tail.removesuffix("}\n")).split("  external ")
    other = export("market", head + "".join("  external " + row for row in reversed(swaps)) + "}\n")
    assert other["abi"][:-4] == market["abi"][:-4] and other["quotes"] == market["quotes"]
    for i, original in enumerate(reversed(market["abi"][-4:]), 30):
        assert other["abi"][i] == dict(original, index=i)

    # Move an ordinary getter past the quotes and give each quote the name of
    # a different one. Neither positions nor names now indicate operation.
    head, tail = source.split("  external view getEthToTokenInputPrice", 1)
    blocks = ("  external view getEthToTokenInputPrice" + tail).removesuffix("}\n").split("\n\n")
    getter = "  external view decimals() = tokenDecimals\n"
    changed = head.replace(getter, "")
    order = [3, 2, 0, 1]
    for q, i in zip(base["quotes"], order, strict=True):
        changed += blocks[i].replace(base["quotes"][i]["name"], q["name"]) + "\n\n"
    moved = export("exchange", changed + getter + "}\n")
    assert moved["abi"][-1]["name"] == "decimals"
    for j, (q, i) in enumerate(zip(moved["quotes"], order, strict=True)):
        assert q["index"] == 11 + j and q["tag"] == base["quotes"][j]["tag"]
        assert (q["direction"], q["exact"]) == roles[i]

    export("exchange", source.replace("amount > 0", "amount > 1", 1), "expected all four")
    export("exchange", source.replace("997", "998"), "expected all four")
    export("exchange", source.replace("balanceOf(self)", "balanceOf(factory)", 1), "expected all four")
    export("exchange", source.replace("outputPrice(reserve", "inputPrice(reserve"),
           "duplicate quote tokenToEth input")
    # Independent signatures sharing selector zero (also in test_auto_routing).
    clash = source.replace("getEthToTokenInputPrice", "blockHashAddendsInexpansible")
    export("exchange", clash.replace("getEthToTokenOutputPrice", "buyAndFree22457070633"),
           "duplicate selector")
    print("Market and Exchange ABI, reordered and renamed quotes, five rejected variants passed")


if __name__ == "__main__":
    main()
