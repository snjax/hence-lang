"""Infer a complete candidate list from the local DSL. Never consult a package."""
from itertools import combinations

import fixed_infer_liquidity
import fixed_infer_product
import fixed_roles
import fixed_rules
import fixed_views as views


def layout_query(ns, address, pairs):
    """Append a diagnostic command to the same Lean process as send inference."""
    body = (f"""  let layout ← inspectAddressLayout type {str(pairs).lower()}
  let slots := layout.columns.toList.filterMap fun (field, _, ty) =>
    if ty.isConstOf ``Nat then some field.toString else none
  let names := slots ++ List.replicate layout.reserved ""
  let account := some layout.book.constName!.getString!""" if address else
            """  let names := (getStructureFields (← getEnv) type.constName!).toList.map Name.toString
  let account : Option String := none""")
    return f"""
section
open Lean Meta Elab FormalEVM.IR.Auto.Batch
run_cmd Command.liftTermElabM do
  let type := mkConst ``_root_.{ns}.State
{body}
  IO.println ("FEM_SLOTS " ++ (toJson (names, account)).compress)
end
"""


def _quote(row, slots, products):
    """Use the two reserve reads to propose a direction. Lean checks the actual return."""
    try:
        first, second = (row, *row["following"])
        for step in (first, second):
            if (type(step["target"]) is not int or step["target"] < 0 or
                    step["args"] != ["self"] or step["method"] != "balanceOf" or step["tag"] != 0x70A08231):
                raise ValueError
        if row["types"] != ["uint256"] or not fixed_infer_product.field_name(row["name"]):
            raise ValueError
        targets = slots[first["target"]], slots[second["target"]]
        match, = (p for p in products if p[1:3] == targets)
    except (IndexError, KeyError, TypeError, ValueError):
        raise ValueError(f"cannot infer a unique exchange for remote view {row.get('name')}") from None
    return row["name"], *match


def suggest(rows, slots, account, *, fields=None, distinct=(), remotes=()):
    products, liquidity, used = [], [], set()
    for row in rows:
        product = fixed_infer_product.infer(row, slots)
        rule = fixed_infer_liquidity.infer(row, slots, account)
        if product and not rule:
            products.append(product)
            used.update(product[1:3])
        elif rule and not product:
            liquidity.append(rule)
            used.update(rule[2:4])
            if not rule[4].endswith(fixed_infer_liquidity.CALLER):
                used.add(rule[4])
        else:
            raise ValueError(f"cannot infer a unique economic rule for {row['name']}")
    if not used:
        raise ValueError("no external payment methods for flow inference")
    tokens = tuple(n for n in slots if n in used) if fields is None else tuple(fields)
    if set(tokens) != used:
        raise ValueError("inferred token roles must match every --peer field")
    # Propose the stronger distinctness condition. The constructor proof
    # must discharge it. Never silently fall back to assuming distinctness.
    given = {frozenset(pair) for pair in distinct}
    apart = tuple(pair for pair in combinations(tokens, 2) if frozenset(pair) not in given)
    fixed_roles.validate(tokens, (*distinct, *apart), products=products, liquidity=liquidity,
                         token_only=True, external_inventory=True)
    quotes = tuple(_quote(row, slots, products) for row in remotes)
    return fixed_rules.Rules(None, None, (), (), tokens, apart, tuple(products),
                             liquidity=tuple(liquidity), complete_flows=True, quotes=quotes)


def prepare(path, *, fields=None, distinct=()):
    views.validate("explain", path, None, None)
    program = path.read_text()
    views.build_modules(*views.MIXED, *views.address_modules(program))
    source = views._prelude(path.stem, program)
    result, (slots, account) = views.propose(source, path.stem, flow_names=True)
    if len(slots) != result[0]["width"]:
        raise ValueError("inferred layout length differs from constructor")
    rules = suggest(result[-1], slots, account, fields=fields, distinct=distinct, remotes=result[5])
    return rules, views.Proposal(path.stem, source, result)


def from_source(path, *, fields=None, distinct=()):
    return prepare(path, fields=fields, distinct=distinct)[0]
