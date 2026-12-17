"""Pin product rules to Fixed endpoints and to the client's own asset fields."""
import re

MODULES = ("IR.Auto.Batch.RoleProduct",)


def validate(products, fields, token_only):
    if not token_only or len(fields) < 2:
        raise ValueError("--product requires two distinct --token fields and no --peer or --account")
    seen = set()
    for method, src, dst, fee, scale in products:
        if not re.fullmatch(r"[a-zA-Z_][a-zA-Z_0-9]*", method) or method == "_" or method in seen:
            raise ValueError("--product requires a valid, unique method name")
        seen.add(method)
        if src == dst or "_" in (src, dst) or src not in fields or dst not in fields:
            raise ValueError("--product INPUT and OUTPUT must be distinct --token fields")
        if (not all(re.fullmatch(r"[0-9]+", str(n)) for n in (fee, scale))
                or int(fee) > int(scale) or int(scale) == 0):
            raise ValueError("--product expects decimal integers 0 <= FEE <= SCALE and SCALE > 0")


def obligations(products, abi, client, boot, code, *, base="Client", pair_inputs=None, observed=False):
    # Interface.json preserves DSL order for every function, including views.
    # The witness also checks the index against the actual name and inputs in Lean.
    methods = [row for row in abi if row["type"] == "function"]
    for i, (method, src, dst, fee, scale) in enumerate(products):
        matches = [j for j, row in enumerate(methods) if row["name"] == method]
        if len(matches) != 1:
            raise ValueError(f"--product requires one unambiguous client method named {method}")
        index, = matches
        header = methods[index]
        if (header.get("stateMutability") != "nonpayable" or header.get("outputs") != [] or
                [arg.get("type") for arg in header.get("inputs", [])] != ["uint256", "uint256"]):
            raise ValueError(f"--product expects external {method}(uint256,uint256) without returns")
        name = f"product{i}"
        endpoint = f"{client}.methods[{index}]"
        params = f"{client}.State.{src} {client}.State.{dst} {int(fee)} {int(scale)}"
        if observed:
            from fixed_liquidity_rule import flow
            rule = flow("exchange", name, client, endpoint, method, params, base, (src, dst),
                        f"Asset.Exchange {int(fee)} {int(scale)}", index)
            lemma = f"""
theorem {name} : Timed.ExchangeRule {endpoint} {params} := by
  first
  | verify_exchange {client}.methods
  | fail "could not verify observed product {method} {src} {dst} {int(fee)} {int(scale)}"
"""
            yield rule, lemma
            continue
        history = (f"Batch.PairHistory.ProductHistory {pair_inputs} targets images" if pair_inputs else
                   f"Timed.ProductHistory {boot} {code} pc {client}.init targets images {client}.methods")
        claim = f'{history} {endpoint} "{method}" {params}'
        # Avoid error recovery on a mismatched division deep inside the
        # dialogue. Report the requested endpoint and rate at the rule level.
        lemma = f"""
theorem {name} : Timed.ProductRule {base}.code {base}.router {client}.methods
    {base}.groups {base}.slots {base}.events targets images {endpoint} {params} := by
  first
  | verify_product {client}.methods with targets images
  | fail "could not verify --product {method} {src} {dst} {int(fee)} {int(scale)}"
"""
        witness = f"{base}.certified.productHistory fixed routed providers catalog ordered (by rfl) {name}"
        yield claim, witness, lemma


def quote_obligations(quotes, abi, client, cert, coverage):
    """Cover the bytecode's remote group, including the empty-group case."""
    methods = [row for row in abi if row["type"] == "function"]
    entries, terms, lemmas = [], [], []
    for i, (view, trade, x, y, fee, scale) in enumerate(quotes):
        hits = [j for j, m in enumerate(methods) if m["name"] == view]
        if len(hits) != 1 or not re.fullmatch(r"[a-zA-Z_][a-zA-Z_0-9]*", view):
            raise ValueError(f"expected one quote method named {view}")
        index, = hits
        h = methods[index]
        if (h.get("stateMutability") != "view" or [a["type"] for a in h["inputs"]] != ["uint256"] or
                [a["type"] for a in h["outputs"]] != ["uint256"]):
            raise ValueError(f"expected view {view}(uint256) returning uint256")
        swap, = (r for r in coverage if r.rule == "exchange" and methods[r.index]["name"] == trade)
        if swap.inputs != (x, y) or swap.params != f"{client}.State.{x} {client}.State.{y} {int(fee)} {int(scale)}":
            raise ValueError(f"quote for {view} differs from exchange rule")
        endpoint = f"{client}.methods[{index}]"
        entries.append(f'⟨"{view}", "{trade}", {client}.State.{x}, {client}.State.{y}, {int(fee)}, {int(scale)}⟩')
        terms.append(f"⟨{endpoint}, rfl, {cert}.quoted ordered (List.getElem_mem _) (by rfl) "
                     f"({swap.proof}) quote{i}⟩")
        lemmas.append(f"""
theorem quote{i} : Timed.QuoteRule {endpoint} {swap.params} := by
  first
  | verify_quote {client}.methods
  | fail "could not verify {view} against {trade} at {fee}/{scale}"
""")
    claim = (f"Batch.PairHistory.CompleteQuotes {client}.methods Client.slots Client.pairBase "
             f"gs0 [{', '.join(entries)}]")
    proof = "⟨" + ", ".join([*terms, "True.intro"]) + "⟩" if terms else "True.intro"
    return claim, proof, lemmas
