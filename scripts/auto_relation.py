"""Shared input IR for the indexed Auto method scheduler and certificate producer."""
from dataclasses import dataclass

from auto_ast import expr, fold_nat, rules, unconditional
from indexed_relation import MAX_CAPACITY


@dataclass(frozen=True)
class Access:
    left: tuple
    right: tuple
    value: tuple | None = None
    debit: bool = False
    skip_maximum: bool = False


def access(m, name):
    def simple(x, ty):
        if len(x) != 2:
            return False
        kind, n = x
        if kind == "arg":
            return m["inputs"][n] == ty
        if ty == "address":
            return kind == "sender" or kind == "addr" and 0 <= n < 2**160
        return kind == "lit" and 0 <= n < 2**256

    if (len(m["inputs"]) > 7 or any(ty not in ("uint", "bool", "address") for ty in m["inputs"])):
        raise ValueError("indexed Auto requires up to seven individual static arguments")
    debit = skip = False
    actions = []
    for rule, row in zip(m["body"], rules(unconditional(m["body"])), strict=True):
        if not rule["guards"] and row[0] == "check" and row[2][0] in ("sender", "arg", "addr", "lit"):
            continue
        actions.append((row, rule["guards"]))
    result = expr(m["result"])
    if (not actions and m["mutability"] == "view" and m["output"] == "uint"
            and result[0] == "scalar"):
        key, val = result[1], None
    elif (len(actions) == 1 and actions[0][0][0] in ("assign", "debit") and m["mutability"] == "nonpayable"
          and m["output"] == "bool" and result == ("boolean", True)):
        (effect, key, val), guards = actions[0]
        debit = effect == "debit"
        if not simple(val, "uint"):
            raise ValueError("indexed assignment or debit needs a uint256 input or literal")
        if guards:
            if not debit or [fold_nat(expr(g)) for g in guards] != [
                    ("ne", ("scalar", key), ("lit", 2**256 - 1))]:
                raise ValueError("indexed debit can skip only the maximum of its own entry")
            skip = True
    else:
        raise ValueError("indexed Auto requires relation reads or one assignment or debit returning true")
    if not (isinstance(key, tuple) and key[:2] == ("relation", name)
            and simple(key[2], "address") and simple(key[3], "address")):
        raise ValueError("indexed Auto expects two address keys")
    return Access(key[2], key[3], val, debit, skip)


def project(parsed):
    """Factor at most one table effect out of each ordinary schedule.

    The split guides bytecode search only. Each path must still realize the
    original method, including aliases, guarded debits, events and failures.
    """
    from auto_parameter import batch
    d = parsed["ast"]["contract"]
    if (not batch(parsed) or not d["fields"] or len(d["fields"]) > 255
            or any(d[k] for k in ("creation", "errors", "transient"))
            or any("sum" not in inv for inv in d["invariants"])):
        raise ValueError("indexed Auto needs a batch constructor, fields and only field-sum invariants")
    name, = d["relations"]
    accesses, tails = [], []
    for m in d["methods"]:
        ordinary, high = [], []
        for rule, (_, key, _) in zip(m["body"], rules(unconditional(m["body"])), strict=True):
            target = high if isinstance(key, tuple) and key[0] == "relation" else ordinary
            target.append(rule)
        result = expr(m["result"])
        view = result[0] == "scalar" and isinstance(result[1], tuple) and result[1][0] == "relation"
        a = access(dict(m, body=high), name) if high or view else None
        if view and ordinary:
            raise ValueError("indexed lookup must be a direct, unconditional view")
        if a and a.value and not a.debit:
            for clause, (op, _, value) in zip(ordinary, rules(unconditional(ordinary)), strict=True):
                if clause["guards"] or op not in ("emit", "check") or (
                        op == "check" and value[0] not in ("sender", "arg", "lit", "addr")):
                    raise ValueError("indexed grant can accompany only simple events")
        if a and a.debit and not any("write" in clause["clause"] for clause in ordinary):
            raise ValueError("an indexed batch debit needs a field or scalar write")
        tail = dict(m, body=ordinary)
        if view:
            # This method has no ordinary continuation. Keep its ABI for dispatch.
            tail["result"] = {"lit": {"n": 0}}
        tails.append(tail)
        accesses.append(a)
    return tuple(accesses), tails


def describe(parsed):
    d = parsed["ast"]["contract"]
    if len(d["relations"]) != 1 or not 1 <= len(d["methods"]) <= 8:
        raise ValueError("indexed Auto supports one relation with up to eight methods")
    if "constructor" in parsed:
        return project(parsed)[0]
    if len(d["fields"]) > 255 or any(
            d[k] for k in ("creation", "addresses", "scalars", "invariants", "events", "errors", "transient")):
        raise ValueError("indexed Auto supports one zero-initialized relation with up to eight methods")
    tags = parsed["selectors"]
    if len(d["methods"]) != len(tags) or len(set(tags)) != len(tags):
        raise ValueError("indexed Auto requires distinct method selectors")
    name, = d["relations"]
    return tuple(access(m, name) for m in d["methods"])


def options(args):
    for flag in ("auto_pack", "pack", "workload", "layout", "layout_from",
                 "peer", "peer_package", "at", "router", "smt", "optimize", "direct_entry"):
        if getattr(args, flag, None) not in (None, False):
            raise ValueError(f"indexed Auto does not support --{flag.replace('_', '-')}")
    if getattr(args, "trust", None) not in (None, "native"):
        raise ValueError("indexed Auto supports strict verification or --trust native")


def explanation():
    return (f"Indexed Auto  {MAX_CAPACITY} permanent counterparty IDs. "
            "Only a first positive write for a new second key can exhaust the table. "
            "Exhaustion reverts and preserves earlier rights.")


def request(raw, init, runtime, *, batch=False, abi=None, fees=None, creation_limit=None):
    """Bind capacity to the independently defined Lean constant, never plan.json."""
    if batch:
        parser = "DSL.Source.Factory.parse"
        ctor = "entry "
        args = "Generated.ctor, "
        entry = "entry"
        install = "Installed raw d entry"
        allocation = "bindings"
        history = "Factory"
        proof = "Generated.verified.proof.runtime"
        scope = "WorldSpecWith (IR.Auto.Relation.JointWrites l name IR.Auto.Relation.capacity)"
    else:
        parser = "DSL.Source.parse"
        ctor = args = ""
        entry = "d.initializer"
        install = "Verified raw d"
        allocation = "assignments"
        history = "Plain"
        proof = "Generated.verified.runtime"
        scope = "WorldSpec"
    from verify_auto import gas_request
    imports, creation, bound, table = gas_request(init, abi, fees, creation_limit, factory=batch, indexed=True)
    extra = ".Factory" if batch else ""
    evidence = f"IR.Auto.Relation.world {proof} Generated.transparent h ok"
    claim = ""
    if fees is not None:
        claim = (f"IR.Auto.GasSpec d j f {table} ∧\n      "
                 f"(∀ o, World.Execution.run j f = some o → "
                 f"IR.Auto.Relation.Fulfilled d l name IR.Auto.Relation.capacity j f o {table}) ∧\n      ")
        evidence = (f"let gas := IR.Auto.Relation.tariff Generated.metered h ok; "
                    f"let world := {evidence}; "
                    "⟨gas, fun _ exec => IR.Auto.Relation.fulfill Generated.UniqueState.determined gas world.1 exec, world⟩")
    expected = f"""{imports}import Hence.IR.Auto.Relation.Lifecycle{extra}
import Hence.DSL.Source.Json
import Hence.DSL.Determinism
import Hence.IR.Auto.Footprint
namespace Hence.Request
set_option maxRecDepth 32000
def raw : List Nat := {list(raw)}
def code : EVM.Bytes := {list(runtime)}
def Delivery : Prop :=
  ∃ d {ctor}l name xs,
    IR.Auto.Relation.{install} l name IR.Auto.Relation.capacity xs {list(init)} code ∧
    IR.Auto.StorageMap d l ∧ DSL.Contract.Determined d {entry} ∧
    IR.Auto.Relation.Lifecycle.{history} d {ctor}l name IR.Auto.Relation.capacity {list(init)} code ∧
    {creation}∀ j f, IR.Auto.WorldReady d l code j f →
      IR.Auto.Relation.Sound d l name IR.Auto.Relation.capacity (World.Execution.project j f.owner) →
      {claim}IR.Auto.Relation.{scope} d l name IR.Auto.Relation.capacity j f ∧
      IR.Auto.Extension.SameReceipt d j f
def exportABI : IO Unit := match {parser} raw with
  | .error _ => throw (IO.userError "invalid DSL")
  | .ok p => IO.println ("ABI " ++ p.abiJson.compress)
#eval exportABI
end Hence.Request
"""
    binding = f"""import Expected
import Certificate
namespace Hence.Request
set_option maxRecDepth 32000
set_option maxHeartbeats 8000000
theorem delivered : Delivery :=
  ⟨Generated.spec, {args}Generated.layout, Generated.relationName, Generated.{allocation},
    Generated.verified, Generated.storageMap, Generated.UniqueState.determined,
    IR.Auto.Relation.Lifecycle.{history.lower()} Generated.verified Generated.storageMap Generated.transparent,
    {bound}fun _ _ h ok => {evidence}⟩
#print axioms delivered
end Hence.Request
"""
    return expected, binding
