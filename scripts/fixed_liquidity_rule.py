"""Generate checked proportional-deposit/withdrawal rules for Fixed token roles."""
import re

CALLER = "[msg.sender]"


def modules(rows):
    return tuple(dict.fromkeys("IR.Auto.Batch.Role" + ("Shares" if lp.endswith(CALLER) else "Liquidity")
                               for _, _, _, _, lp, _ in rows))


def field_name(name):
    return name != "_" and re.fullmatch(r"[a-zA-Z_][a-zA-Z_0-9]*", name)


def validate(rows, fields, token_only, products):
    if not token_only:
        raise ValueError("liquidity requires token roles only")
    seen = {row[0] for row in products}
    for side, method, x, y, lp, supply in rows:
        if side not in ("add", "remove"):
            raise ValueError("liquidity expects add or remove")
        if not field_name(method) or method in seen:
            raise ValueError("liquidity requires a valid, unique method name")
        seen.add(method)
        if lp.endswith(CALLER):
            if x == y or any(n == "_" or n not in fields for n in (x, y)):
                raise ValueError("liquidity requires two different asset tokens")
            book = lp.removesuffix(CALLER)
            if not field_name(book) or book in fields or book == supply:
                raise ValueError("liquidity requires a separate local balance field")
        elif len({x, y, lp}) != 3 or any(n == "_" or n not in fields for n in (x, y, lp)):
            raise ValueError("liquidity requires three different token fields")
        if not field_name(supply) or supply in fields:
            raise ValueError("liquidity requires a separate supply field")


def obligations(rows, abi, client, boot, code, *, base="Client"):
    methods = [row for row in abi if row["type"] == "function"]
    for i, (side, method, x, y, lp, supply) in enumerate(rows):
        matches = [j for j, row in enumerate(methods) if row["name"] == method]
        if len(matches) != 1:
            raise ValueError(f"liquidity requires one unambiguous client method named {method}")
        index, = matches
        header = methods[index]
        if (header.get("stateMutability") != "nonpayable" or header.get("outputs") != [] or
                [arg.get("type") for arg in header.get("inputs", [])] != ["uint256"] * 3):
            raise ValueError(f"liquidity expects external {method}(uint256,uint256,uint256) without returns")
        name = f"liquidity{i}"
        endpoint = f"{client}.methods[{index}]"
        rule = "shares" if lp.endswith(CALLER) else "liquidity"
        fields = (x, y, lp.removesuffix(CALLER), supply)
        params = f".{side} " + " ".join(f"{client}.State.{n}" for n in fields)
        claim = (f"Timed.{rule.title()}History {boot} {code} pc {client}.init targets images "
                 f'{client}.methods {endpoint} "{method}" {params}')
        lemma = f"""
theorem {name} : Timed.{rule.title()}Rule {endpoint} {params} := by
  first
  | verify_{rule} {client}.methods
  | fail "could not verify liquidity {side} {method} {x} {y} {lp} {supply}"
"""
        witness = (f"{base}.certified.{rule}History fixed routed providers catalog ordered "
                   f"(List.getElem_mem _) (by rfl) {name}")
        yield claim, witness, lemma
