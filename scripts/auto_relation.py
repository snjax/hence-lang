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


def describe(parsed):
    d = parsed["ast"]["contract"]
    if (len(d["relations"]) != 1 or "constructor" in parsed or len(d["fields"]) > 255
            or any(d[k] for k in ("creation", "addresses", "scalars", "invariants", "events", "errors", "transient"))
            or not 1 <= len(d["methods"]) <= 8):
        raise ValueError("indexed Auto supports one zero-initialized relation with up to eight methods")
    tags = parsed["selectors"]
    if len(d["methods"]) != len(tags) or len(set(tags)) != len(tags):
        raise ValueError("indexed Auto requires distinct method selectors")
    name, = d["relations"]
    return tuple(access(m, name) for m in d["methods"])


def options(args):
    for flag in ("qualify", "gas", "cover", "auto_pack", "pack", "workload", "layout", "layout_from",
                 "peer", "peer_package", "at", "router", "smt", "optimize", "direct_entry"):
        if getattr(args, flag, None) not in (None, False):
            raise ValueError(f"indexed Auto does not support --{flag.replace('_', '-')}")
    if getattr(args, "trust", None) not in (None, "native"):
        raise ValueError("indexed Auto supports strict verification or --trust native")


def explanation():
    return (f"Indexed Auto  {MAX_CAPACITY} permanent counterparty IDs. "
            "Only a first positive write for a new second key can exhaust the table. "
            "Exhaustion reverts and preserves earlier rights.")


def request(raw, init, runtime):
    """Bind capacity to the independently defined Lean constant, never plan.json."""
    expected = f"""import Hence.IR.Auto.Relation.World
import Hence.DSL.Source.Json
import Hence.DSL.Determinism
import Hence.IR.Auto.Footprint
namespace Hence.Request
set_option maxRecDepth 32000
def raw : List Nat := {list(raw)}
def code : EVM.Bytes := {list(runtime)}
def Delivery : Prop :=
  ∃ d l name xs,
    IR.Auto.Relation.Verified raw d l name IR.Auto.Relation.capacity xs {list(init)} code ∧
    IR.Auto.StorageMap d l ∧ DSL.Contract.Determined d d.initializer ∧
    ∀ j f, IR.Auto.WorldReady d l code j f →
      IR.Auto.Relation.Sound d l name IR.Auto.Relation.capacity (World.Execution.project j f.owner) →
      IR.Auto.Relation.WorldSpec d l name IR.Auto.Relation.capacity j f ∧
      IR.Auto.Extension.SameReceipt d j f
def exportABI : IO Unit := match DSL.Source.parse raw with
  | .error _ => throw (IO.userError "invalid DSL")
  | .ok p => IO.println ("ABI " ++ p.abiJson.compress)
#eval exportABI
end Hence.Request
"""
    binding = """import Expected
import Certificate
namespace Hence.Request
set_option maxRecDepth 32000
set_option maxHeartbeats 8000000
theorem delivered : Delivery :=
  ⟨Generated.spec, Generated.layout, Generated.relationName, Generated.assignments,
    Generated.verified, Generated.storageMap, Generated.UniqueState.determined,
    fun _ _ h ok => IR.Auto.Relation.world Generated.verified.runtime Generated.transparent h ok⟩
#print axioms delivered
end Hence.Request
"""
    return expected, binding
