"""Compose price functions with the Exchange body and generate selector trees."""
from pathlib import Path
import json
import re
import textwrap

ROOT = Path(__file__).resolve().parent
GENERATED = ROOT.parent / "generated"


def prices():
    params = GENERATED / "uniswap.json"
    generated = GENERATED / "uniswap-prices.yul"
    fee = json.loads(params.read_text()) if params.exists() else {"net": 997, "base": 1000}
    if fee != {"net": 997, "base": 1000}:
        raise ValueError("The V1 reference benchmark requires the V1 fee ratio")
    expected = (ROOT / "Prices.yul.in").read_text()
    for key, value in fee.items():
        expected = expected.replace("{{" + key.upper() + "}}", str(value))
    if generated.exists():
        actual = generated.read_text()
        if actual.split() != expected.split():
            raise ValueError("Price functions differ from the reference benchmark template")
        return actual, "generated/uniswap-prices.yul"
    return expected, "Prices.yul.in"


def render(depth, selectors):
    """Depth 0 retains source order. Other depths split at the median selector."""
    body = (ROOT / "Exchange.yul.in").read_text()
    price_source, origin = prices()
    body = body.replace("        {{PRICES}}", textwrap.indent(price_source.strip(), "        "))
    head, rest = body.split("        switch shr(224, calldataload(0))\n")
    cases, last = rest.split("        default { pop(ethInput(1, timestamp(), caller())) }")
    entries = re.split(r"(?m)(?=^        case 0x)", cases)[1:]
    methods = {k: v for k, v in selectors.items() if k not in ("register", "TokenPurchase", "EthPurchase", "AddLiquidity", "RemoveLiquidity", "Approval", "Transfer")}
    assert len(entries) == len(methods) == 34
    assert {s.split()[1] for s in entries} == set(methods.values())
    if not depth:
        return body, origin

    def branches(group, remaining):
        if not remaining or len(group) <= 2:
            return "switch sig\n" + "".join(textwrap.dedent(case) for case in group) + "default { pop(ethInput(1, timestamp(), caller())) }\n"
        middle = len(group) // 2
        pivot = group[middle].split()[1]
        left = textwrap.indent(branches(group[:middle], remaining-1), "    ")
        right = branches(group[middle:], remaining-1)
        return f"if lt(sig, {pivot}) {{\n{left}    stop()\n}}\n{right}"

    dispatch = "let sig := shr(224, calldataload(0))\n" + branches(sorted(entries), depth)
    return head + textwrap.indent(dispatch.rstrip(), "        ") + last, origin
