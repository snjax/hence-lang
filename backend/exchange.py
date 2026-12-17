"""Link the V1 ledger, setup, metadata and four live quote methods."""
import argparse
import json
import subprocess

import bucket
import fixed
from scripts import lake_build
import lp
import price
from generate import Image, lean_module

ROOT = lp.ROOT


def surface(source=None):
    """Elaborate the source and derive ABI and quote roles in one request."""
    if source is None:
        source = (ROOT / "examples/historical/Exchange.fem").read_text()
    lake_build.build("FormalEVM.DSL.Exchange.Actions", "FormalEVM.IR.Auto.MarketSurface",
                     stdout=subprocess.DEVNULL)
    proc = lake_build.run(ROOT, "env", "lean", "--run", "scripts/MarketSurface.lean", "exchange",
                          input=source, text=True, capture_output=True)
    if proc.returncode:
        raise ValueError((proc.stdout + proc.stderr).strip())
    return json.loads(proc.stdout)


def entries(plan):
    rows = plan["abi"]
    methods, _ = fixed.catalogue({"methods": [
        (r["name"], r["tag"], r["size"], False) for r in rows], "events": []})
    if any(r["index"] != i for i, r in enumerate(rows)):
        raise ValueError("inconsistent ABI order")
    return {name: (tag, size) for name, (tag, size, _) in methods.items()}


def base(emit, coverage, plan, *, indirect=False):
    """Link the common methods, with an optional shared price continuation."""
    emit("reply: DEST 0 STORE 32 0 halt: RETURN")

    def method(name):
        n = coverage.take(name)[1]
        emit(f"{name}: DEST POP VALUE")
        if n > 4:
            emit(f"{n} SIZE LT OR")
        emit(f"@reject JUMPI {name}.body:")

    lp.ledger(emit, method)
    # Slot 0 is free. Factory sits above every direct balance and below all limits.
    factory = "3 159 SHL"
    method("setup")
    emit("4 LOAD DUP1 160 SHR @reject JUMPI cleanAsset:")
    if indirect:
        emit("0 oldToken: SLOAD readToken: DUP2 ISZERO OR @reject JUMPI vacant:")
        emit(f"{factory} oldFactory: SLOAD readFactory: @reject JUMPI")
    else:
        emit(f"0 oldToken: SLOAD readToken: {factory} oldFactory: SLOAD readFactory:")
        emit("OR DUP2 ISZERO OR @reject JUMPI")
    emit("setAsset: 0 assetWrite: SSTORE")
    emit(f"setCreator: CALLER {factory} creatorWrite: SSTORE installed: STOP")
    method("factoryAddress")
    emit(f"{factory} factorySlot: SLOAD factoryRead: @reply JUMP endFactory:")
    method("tokenAddress")
    emit("0 tokenSlot: SLOAD tokenRead: @reply JUMP endToken:")
    for name, value in [("name", "0x556e6973776170205631 176 SHL"),
                        ("symbol", "0x554e492d5631 208 SHL"), ("decimals", "18")]:
        method(name)
        emit(f"0 {name}Slot: SLOAD {name}Read: ISZERO ISZERO {value} MUL @reply JUMP {name}End:")
    for quote in plan["quotes"]:
        name = quote["name"]
        method(name)
        if indirect:
            emit("@reply")
        emit(f"@{name}.price @reserve JUMP {name}.price: DEST")
        emit({"ethToToken": "0 MLOAD SELFBALANCE",
              "tokenToEth": "SELFBALANCE 0 MLOAD"}[quote["direction"]])
        emit({"input": "@priceInput JUMP", "output": "@priceOutput JUMP"}[quote["exact"]])
    emit("reserve: DEST 4 LOAD DUP1 ISZERO @reject JUMPI")
    emit("query: DEST" if indirect else "query:")
    emit(f"{plan['balanceOf']} 224 SHL 0 STORE identity: ADDRESS account: 4 STORE")
    emit("32 0 36 0 0 reserveToken: SLOAD getGas: GAS queryCall: STATICCALL")
    emit("answered: ISZERO 32 RETURNDATASIZE LT OR @reject JUMPI priced: SWAP1 JUMP")


def runtime(plan=None):
    if plan is None:
        plan = surface()
    rows = entries(plan)
    tags = [tag for tag, _ in rows.values()]
    mode = bucket.choose(tags, False)
    size = len(bucket.prefix(dict.fromkeys(tags, 0), None, mode))
    image = Image()
    emit = image.emit
    emit("0 " * 48 + "reject: " + "0 " * (size - 48))
    coverage = fixed.EntryCoverage(rows)
    base(emit, coverage, plan)
    coverage.finish()
    price.emit(image)
    payload = image.link()
    labels = image.labels
    router = bucket.prefix({tag: labels[name] for name, (tag, _) in rows.items()}, None, mode)
    if len(router) != size:
        raise ValueError("unstable relocation")
    return router + payload[size:], labels, mode


def sections(labels):
    def path(name, start, end, stack=""):
        return name, labels[start], labels[end], stack, ()

    early = "vacant" in labels
    result = lp.ledger_paths(labels) + ([
        path("unused", "readToken", "vacant", "t a")
    ] if early else []) + [
        path("asset", "setup.body", "cleanAsset"),
        path("getAsset", "cleanAsset", "oldToken", "a"),
        path("getCreator", "vacant" if early else "readToken", "oldFactory", "a" if early else "t a"),
        path("fresh", "readFactory", "setAsset", "f a" if early else "f t a"),
        path("assetUpdate", "setAsset", "assetWrite", "a"),
        path("creatorUpdate", "setCreator", "creatorWrite"),
    ]
    for name, key in [("factoryAddress", "factory"), ("tokenAddress", "token"),
                      ("name", "name"), ("symbol", "symbol"), ("decimals", "decimals")]:
        cap = key.capitalize()
        end = "end" + cap if name.endswith("Address") else name + "End"
        result.extend([path("get" + cap, name + ".body", key + "Slot"),
                       path("send" + cap, key + "Read", end, "v")])
    return result


def wire_table(labels, mode, plan):
    tags = entries(plan)
    pick = "." + mode if isinstance(mode, str) else f".divisor {mode}"
    rows = ", ".join("." + name for name in tags)
    listing = "\n".join(f"  | {name}" for name in tags)
    indices = "\n".join(f"  | .{name} => {j}" for j, name in enumerate(tags))
    entries_lean = "\n".join(f"  | .{name} => ⟨0x{tags[name][0]:08x},{labels[name]}⟩" for name in tags)
    wire = "\n".join(
        f'  | .{r["name"]} => ({json.dumps(r["canonical"])}, {r["size"]})' for r in plan["abi"])
    return f"""import FormalEVM.Exchange.Code
import FormalEVM.IR.StaticABI

namespace FormalEVM.Exchange
open EVM IR
set_option maxRecDepth 48000
set_option maxHeartbeats 12000000

inductive Method where
{listing}
  deriving DecidableEq, Repr

def rows : List Method := [{rows}]

def index : Method → Nat
{indices}

def entry : Method → Bucket.Method
{entries_lean}

def plan : Bucket.Plan := ⟨{pick},rows.map entry,none,.indexed⟩

-- Check the router once per ABI and byte image, independently of method bodies.
def wireRow : Method → String × Nat
{wire}

theorem checked : Bucket.check code plan = true := by decide +kernel

def routerFor (method : Method → DSL.Method)
    (linked : ∀ m, ((method m).toSignature.canonical, StaticABI.size (method m)) = wireRow m) :
    StaticABI.Table Method code where
  rows := rows
  entry := entry
  method := method
  plan := plan
  complete := by intro m; cases m <;> decide
  contents := rfl
  injective := by intro m n; cases m <;> cases n <;> decide
  selectors := by
    intro m
    rw [show (method m).toSignature.canonical = (wireRow m).1 from congrArg Prod.fst (linked m)]
    cases m <;> decide +kernel
  checked := checked
  bounded := by decide +kernel
  closed := rfl
  reject := by decide +kernel
  gates := by
    intro m
    rw [show StaticABI.size (method m) = (wireRow m).2 from congrArg Prod.snd (linked m)]
    cases m <;> decide +kernel

end FormalEVM.Exchange
"""


def table():
    return """import FormalEVM.Exchange.WireTable
import FormalEVM.DSL.Exchange.Source

namespace FormalEVM.Exchange
open EVM IR
set_option maxRecDepth 48000
set_option maxHeartbeats 12000000

def method (m : Method) :=
  DSL.Exchange.program.contract.methods[index m]'(by cases m <;> decide +kernel)

theorem complete : rows.map method = DSL.Exchange.program.contract.methods := by rfl

def router : StaticABI.Table Method code :=
  routerFor method (by intro m; cases m <;> rfl)

theorem selectors (m : Method) :
    methodID (method m).toSignature.canonical = (entry m).tag := router.selectors m

end FormalEVM.Exchange
"""


def artifacts():
    plan = surface()
    rt, labels, mode = runtime(plan)
    init = lp.creation({"slots": [], "initial": []}, {}, rt)
    yield "backend/exchange.runtime.hex", rt.hex() + "\n"
    yield "backend/exchange.creation.hex", init.hex() + "\n"
    yield "backend/exchange.json", json.dumps(labels, indent=2) + "\n"
    yield "FormalEVM/Exchange/Code.lean", lean_module("Exchange", rt, init, labels["reject"])
    yield "FormalEVM/Exchange/Prices.lean", price.binding("FormalEVM.Exchange", labels)
    yield "FormalEVM/Exchange/WireTable.lean", wire_table(labels, mode, plan)
    yield "FormalEVM/Exchange/Table.lean", table()
    yield "FormalEVM/Exchange/Binding.lean", lp.binding("FormalEVM.Exchange", labels)
    queries = [(name, labels[name + ".body"], labels[name + ".price"], "", ())
               for name in (row["name"] for row in plan["quotes"])]
    queries.extend([("amount", labels["reserve"], labels["query"], "r", ()),
                    ("selector", labels["query"], labels["identity"], "n r", ())])
    yield "FormalEVM/Exchange/QueryPaths.lean", lp.render(
        "FormalEVM.Exchange.QueryPaths", queries, code=rt,
        imports=["FormalEVM.Exchange.Code", "FormalEVM.Proof.Blocks"])
    yield "FormalEVM/Exchange/Segments.lean", lp.render(
        "FormalEVM.Exchange.Paths", sections(labels), code=rt,
        imports=["FormalEVM.Exchange.Code", "FormalEVM.Proof.Blocks"])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    for name, data in artifacts():
        target = ROOT / name
        if args.check:
            if target.read_text() != data:
                raise SystemExit("Stale file " + name)
        else:
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_text(data)
