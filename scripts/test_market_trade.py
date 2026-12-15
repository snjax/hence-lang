"""Regressions for the V1 compiler's guard lowering from Service.Program."""
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "backend"))
import market


def main():
    source = (ROOT / "examples/historical/ExchangeActions.fem").read_text()
    code, labels, _ = market.runtime(source)
    assert code.hex() == (ROOT / "backend/market.runtime.hex").read_text().strip()

    changed = source.replace("require recipient != self && recipient != zero",
                             "require recipient != self")
    changed = changed.replace("deadline >= block.timestamp && sold > 0 && minEth > 0",
                              "deadline > block.timestamp && sold > 0 && minEth > 0")
    changed = changed.replace("external tokenToEthSwapOutput", "external payable tokenToEthSwapOutput")
    changed = changed.replace("deadline >= block.timestamp && eth > 0",
                              "deadline >= block.timestamp && eth > 0 && maxTokens > 0")
    variant, at, _ = market.runtime(changed)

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

    # Refuse to silently keep a shared block when the DSL no longer matches it.
    for old, new, reason in [
        ("require call token.transfer(recipient, tokens)",
         "require call token.transfer(msg.sender, tokens)", "unsupported settlement"),
        ("return tokenInput(sold, minEth, deadline, recipient)",
         "require sold > 0\n    return tokenInput(sold, minEth, deadline, recipient)",
         "inconsistent guards"),
        ("deadline >= block.timestamp && eth > 0",
         "deadline >= block.timestamp && eth > 1", "unsupported trade condition"),
        ("ethInput(1, block.timestamp, msg.sender)",
         "ethInput(2, block.timestamp, msg.sender)", "unsupported receive path"),
    ]:
        try:
            market.runtime(source.replace(old, new, 1))
        except ValueError as error:
            assert reason in str(error), str(error)
        else:
            raise AssertionError(f"expected rejection: {reason}")
    print("V1 trade guard lowering, changed DSL and incompatible settlement checks passed")


if __name__ == "__main__":
    main()
