"""Generate checked initial issue, deposit and withdrawal rules for Fixed token roles."""
from typing import NamedTuple
import re

CALLER = "[msg.sender]"


def rule_name(side, lp):
    if side == "seed":
        return "seed" if lp.endswith(CALLER) else "inventory"
    return "shares" if lp.endswith(CALLER) else "liquidity"


def modules(rows):
    return tuple(dict.fromkeys("IR.Auto.Batch.Role" + rule_name(side, lp).title()
                               for side, _, _, _, lp, _ in rows))


def field_name(name):
    return name != "_" and re.fullmatch(r"[a-zA-Z_][a-zA-Z_0-9]*", name)


def validate(rows, fields, token_only, products, *, external_inventory=False):
    if not token_only:
        raise ValueError("liquidity requires token roles only")
    seen = {row[0] for row in products}
    for side, method, x, y, lp, supply in rows:
        if side not in ("seed", "add", "remove"):
            raise ValueError("liquidity expects seed, add or remove")
        if side == "seed" and not external_inventory and not lp.endswith(CALLER):
            raise ValueError("liquidity seed requires local shares indexed by msg.sender")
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


class Observed(NamedTuple):
    claim: str
    proof: str
    endpoint: str
    header: str
    rule: str
    params: str
    inputs: tuple[str, ...]
    result: str
    index: int


def flow(rule, name, client, endpoint, method, params, base, inputs, result, index):
    types = ", ".join([".scalar .uint"] * (2 if rule in ("seed", "inventory", "exchange") else 3))
    header = f'⟨"{method}",[{types}],[],false⟩'
    prefix = f"{base}.slots {base}.pairBase"
    law = f"Timed.{rule.title()}Flow {params}"
    return Observed(f"Batch.PairHistory.Flow {client}.methods {prefix} {endpoint} {header} ({law})",
                    f"{{cert}}.flow (flow := {law}) ordered (List.getElem_mem _) (by rfl) {name}",
                    endpoint, header, rule, params, inputs, result, index)


def obligations(rows, abi, client, boot, code, *, base="Client", pair_inputs=None, observed=False):
    methods = [row for row in abi if row["type"] == "function"]
    for i, (side, method, x, y, lp, supply) in enumerate(rows):
        matches = [j for j, row in enumerate(methods) if row["name"] == method]
        if len(matches) != 1:
            raise ValueError(f"liquidity requires one unambiguous client method named {method}")
        index, = matches
        header = methods[index]
        inputs = ["uint256"] * (2 if side == "seed" else 3)
        if (header.get("stateMutability") != "nonpayable" or header.get("outputs") != [] or
                [arg.get("type") for arg in header.get("inputs", [])] != inputs):
            raise ValueError(f"liquidity expects external {method}({','.join(inputs)}) without returns")
        name = f"liquidity{i}"
        endpoint = f"{client}.methods[{index}]"
        rule = rule_name(side, lp)
        fields = (x, y, lp.removesuffix(CALLER), supply)
        params = " ".join(f"{client}.State.{n}" for n in fields)
        if side != "seed":
            params = f".{side} {params}"
        history = (f"Batch.PairHistory.{rule.title()}History {pair_inputs} targets images" if pair_inputs else
                   f"Timed.{rule.title()}History {boot} {code} pc {client}.init targets images {client}.methods")
        claim = f'{history} {endpoint} "{method}" {params}'
        lemma = f"""
theorem {name} : Timed.{rule.title()}Rule {endpoint} {params} := by
  first
  | verify_{rule} {client}.methods
  | fail "could not verify liquidity {side} {method} {x} {y} {lp} {supply}"
"""
        witness = (f"{base}.certified.{rule}History fixed routed providers catalog ordered "
                   f"(List.getElem_mem _) (by rfl) {name}")
        if observed:
            result = f"Asset.{rule.title()}Result {params}"
            local = lp.endswith(CALLER)
            if local:
                result = f"Asset.FromUser ({result})"
            yield flow(rule, name, client, endpoint, method, params, base,
                       (x, y) if local else (x, y, lp), result, index), lemma
            continue
        yield claim, witness, lemma
