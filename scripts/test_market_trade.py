"""Regressions for the V1 compiler's guard lowering from Service.Program."""
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "backend"))
import market


def main():
    source = (ROOT / "examples/historical/ExchangeActions.fem").read_text()
    changed = source.replace("require recipient != self && recipient != zero",
                             "require recipient != self")
    changed = changed.replace("deadline >= block.timestamp && sold > 0 && minEth > 0",
                              "deadline > block.timestamp && sold > 0 && minEth > 0")
    changed = changed.replace("external tokenToEthSwapOutput", "external payable tokenToEthSwapOutput")
    changed = changed.replace("deadline >= block.timestamp && eth > 0",
                              "deadline >= block.timestamp && eth > 0 && maxTokens > 0")
    changed = changed.replace("let target = findExchange(asset)",
                              "require asset != zero\n    let target = findExchange(asset)", 1)
    changed = changed.replace("require recipient != self\n    return routeOutput",
                              "require recipient != zero\n    return routeOutput")
    changed = changed.replace("require target != self && target != zero", "require target != zero")
    changed = changed.replace("deadline >= block.timestamp && bought > 0 && maxEth > 0",
                              "deadline > block.timestamp && bought > 0 && maxEth > 0")
    changed = changed.replace("require eth >= minEth\n    require call token.transferFrom",
                              "require eth > minEth\n    require call token.transferFrom")
    changed = changed.replace("require sold <= maxTokens && eth <= maxEth",
                              "require eth < maxEth && sold <= maxTokens && sold < maxTokens")
    changed = changed.replace("event EthPurchase(indexed address, indexed Nat, indexed Nat)",
                              "event EthPurchase(indexed address, Nat, indexed Nat)")
    changed = changed.replace("event TokenPurchase(indexed address, indexed Nat, indexed Nat)",
                              "event TokenPurchase(address, Nat, Nat)")

    changed = changed.replace("event AddLiquidity(indexed address, indexed Nat, indexed Nat)",
                              "event AddLiquidity(indexed address, indexed Nat, Nat)")

    # Refuse to silently keep a shared block when the DSL no longer matches it.
    invalid = [
        ("require call token.transfer(recipient, tokens)",
         "require call token.transfer(msg.sender, tokens)", "unsupported settlement"),
        ("return tokenInput(sold, minEth, deadline, recipient)",
         "require sold > 0\n    return tokenInput(sold, minEth, deadline, recipient)",
         "inconsistent guards"),
        ("deadline >= block.timestamp && eth > 0",
         "deadline >= block.timestamp && eth > 1", "unsupported trade condition"),
        ("require sold <= maxTokens && eth <= maxEth",
         "require sold + 1 <= maxTokens && eth <= maxEth", "unsupported price expression"),
        ("let target = findExchange(asset)",
         "let target = findExchange(msg.sender)", "unexpected lookup"),
        ("let bought: Nat = call peer.ethToTokenTransferInput(minTokens, deadline, recipient)",
         "let bought: Nat = call peer.ethToTokenTransferInput(minTokens, deadline, msg.sender)",
         "unsupported settlement"),
        ("let target = findExchange(asset)",
         "let target = findExchange(asset)\n    require asset != zero", "inconsistent guards"),
        ("ethInput(1, block.timestamp, msg.sender)",
         "ethInput(2, block.timestamp, msg.sender)", "unsupported receive path"),
    ]

    base, other, *rejected = market.trade_plans(
        [source, changed] + [source.replace(old, new, 1) for old, new, _ in invalid])
    code, labels, _ = market.link_runtime(base)
    assert code.hex() == (ROOT / "backend/market.runtime.hex").read_text().strip()
    variant, at, _ = market.link_runtime(other)
    # Indexing changes topic and data placement, but not the signature.
    for name in ("EthPurchase", "TokenPurchase", "AddLiquidity"):
        assert other["events"][name]["tag"] == base["events"][name]["tag"]
    assert variant.startswith(bytes.fromhex("5b343390915f527f"), at["issued"])
    assert variant.startswith(bytes.fromhex("5b33905f527f"), at["ethPaid"])
    assert variant.startswith(bytes.fromhex("5b90335f526020526040527f"), at["tokenPaid"])
    assert variant.startswith(bytes.fromhex("60205fa3"), at["ethPaid"] + 38)
    assert variant.startswith(bytes.fromhex("60605fa1"), at["tokenPaid"] + 44)

    for direction, arg in (("ethToToken", 68), ("tokenToEth", 100)):
        for side in ("Input", "Output"):
            name = direction + "Transfer" + side + ".body"
            # The address upper bits must still be clean. Only the zero test disappears.
            clean = bytes([0x60, arg]) + bytes.fromhex("358060a01c603f57")
            assert code.startswith(clean + bytes.fromhex("801581301417603f57"), labels[name])
            assert variant.startswith(clean + bytes.fromhex("803014603f57"), at[name])
    assert variant.startswith(bytes.fromhex("5b426044351115"), at["tokenInput"])
    assert variant.startswith(bytes.fromhex("5b604435421160043515176024351517603f57"), at["tokenOutput"])
    assert variant.startswith(bytes.fromhex("5b5060643610603f57"), at["tokenToEthSwapOutput"])
    assert variant.startswith(bytes.fromhex("5b50346084361017603f57"), at["tokenToEthTransferOutput"])

    # The asset guard precedes the factory lookup, while target validation
    # remains after it. The direct-to-peer variant has no lookup.
    name = "tokenToTokenSwapInput"
    assert variant[at[name + ".body"]:at["acquire_" + name]] == bytes.fromhex(
        "3360843515603f576084358060a01c603f57")
    for prefix in ("tokenToToken", "tokenToExchange"):
        site = at["acquire_" + prefix + "SwapInput"]
        dest = b"\x61" + at["routeInput"].to_bytes(2, "big")
        if prefix == "tokenToToken":
            dest += b"\x90\x61" + at["find"].to_bytes(2, "big")
        assert variant.startswith(bytes.fromhex("60015f5d") + dest + b"\x56", site)
    assert variant.startswith(bytes.fromhex("6084358060a01c603f578015603f57"),
                              at["tokenToExchangeTransferOutput.body"])
    assert variant.startswith(bytes.fromhex("5b801560043515176044351517606435421117"), at["routeInput"])
    assert variant.startswith(bytes.fromhex("5b80156004351517604435151742606435111517"), at["routeOutput"])
    # Stricter input limit. Reordered output conditions read ETH first, then
    # sold using DUP2 while a previous comparison result is live.
    assert variant.startswith(bytes.fromhex("5b806044351015603f57"), at["riPrice"])
    assert variant.startswith(bytes.fromhex("5b81604435111581602435101781602435111517603f57"),
                              at["roPrice"])

    for plan, (_, _, reason) in zip(rejected, invalid, strict=True):
        try:
            market.link_runtime(plan)
        except ValueError as error:
            assert reason in str(error), str(error)
        else:
            raise AssertionError(f"expected rejection: {reason}")
    print("V1 guards, routed price limits, event layouts and incompatible settlement checks passed")


if __name__ == "__main__":
    main()
