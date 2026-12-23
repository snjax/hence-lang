"""Untrusted candidate for DSL.ThreePool, targeting Cancun."""
from contextvars import ContextVar
from dataclasses import replace
from functools import lru_cache
import json

if __package__:
    from . import bucket, checked, constructor, fixed, fixed_calls, fixed_choice_queries, fixed_deposit, fixed_exchange, fixed_imbalance, fixed_indexed_pair, fixed_indexed_payout, fixed_kernel, fixed_liquidity, fixed_payout, fixed_product, fixed_mixed_queries, fixed_queries, fixed_series, fixed_updates, generate, regions, three_math, lift, lift_kernel, lift_remote, lift_chain, lift_graph
else:
    import bucket, checked, constructor, fixed, fixed_calls, fixed_choice_queries, fixed_deposit, fixed_exchange, fixed_imbalance, fixed_indexed_pair, fixed_indexed_payout, fixed_kernel, fixed_liquidity, fixed_payout, fixed_product, fixed_mixed_queries, fixed_queries, fixed_series, fixed_updates, generate, regions, three_math, lift, lift_kernel, lift_remote, lift_chain, lift_graph


_plans = fixed.Batch()


@_plans.plan
def _interface():
    return fixed.load("Hence.DSL.ThreePool.Contract", "Hence.DSL.ThreePool.abi")


@_plans.plan
def _declarations():
    """Method names and canonical signatures in source order, independent of router order."""
    return dict(fixed.query("Hence.DSL.ThreePool.Contract",
                            "IO.println (Lean.toJson (Hence.DSL.ThreePool.abi.methods.map "
                            "fun h => (h.name, h.canonical))).compress",
                            drivers=(fixed.DRIVER,)))


def catalogue():
    methods, events = _interface()
    return methods.copy(), events.copy()


@_plans.plan
def getters():
    return fixed.load_getters("Hence.ThreePool.Storage", "Hence.ThreePool.fields")


@_plans.plan
def updates():
    return fixed_updates.load_local("Hence.ThreePool.Storage", "Hence.ThreePool.localRows")


@_plans.plan
def series():
    return fixed_series.load_plans("Hence.ThreePool.Storage", "Hence.ThreePool.seriesPlans")


@_plans.plan
def external():
    group = fixed_calls.load("Hence.ThreePool.Storage", "Hence.ThreePool.externalCalls",
                             reader="supply", writes=("issue", "redeem"))
    group.check_series(series())
    return group


@_plans.plan
def amplification():
    return fixed_kernel.load("Hence.ThreePool.Storage", "Hence.ThreePool.ampPlan")


@_plans.plan
def exchanges():
    return fixed_exchange.load_plans("Hence.ThreePool.Storage", "Hence.ThreePool.tradePlans",
                                     external(), amplification())


def shared_quote(plans):
    """All price() uses share both the quote units and the rounding rule."""
    if len({(p.denominator, p.bias, p.precision, p.scale) for p in plans}) != 1:
        raise ValueError("inconsistent quote units across exchange methods")
    return plans[0]


def exchange():
    return shared_quote(exchanges())


@_plans.plan
def removal():
    return fixed_payout.load_plan("Hence.ThreePool.Storage", "Hence.ThreePool.payoutPlan",
                                external())


def invariant_kernels():
    ns = "Hence.DSL.ThreePool.Math."
    return {(ns + "ramp", None): ("ramp", 5), (ns + "getD", None): ("getD", 4)}


@_plans.plan
def virtual_price():
    return fixed_mixed_queries.load_plans("Hence.ThreePool.Storage", "Hence.ThreePool.virtualPlans",
                                          invariant_kernels())


@_plans.plan
def estimate():
    return fixed_choice_queries.load_plans("Hence.ThreePool.Storage", "Hence.ThreePool.estimatePlans",
                                           invariant_kernels())


@_plans.plan
def single():
    kernels = invariant_kernels() | {("Hence.DSL.ThreePool.Math.solveY", None): ("solveY", 4)}
    return fixed_indexed_payout.load_plan("Hence.ThreePool.Storage", "Hence.ThreePool.singlePlan",
                                          kernels, external())


@_plans.plan
def deposit():
    return fixed_deposit.load_plan("Hence.ThreePool.Storage", "Hence.ThreePool.depositPlan",
                                external(), amplification())


@_plans.plan
def imbalance():
    return fixed_imbalance.load_plan("Hence.ThreePool.Storage", "Hence.ThreePool.unbalancedPlan",
                                     external(), amplification())


@_plans.plan
def liquidity():
    ns = "Hence.DSL.ThreePool.Math."
    return fixed_liquidity.load("Hence.DSL.ThreePool.Liquidity", normalize=ns+"getD_mem",
                                price=ns+"getD", settle=ns+"settle", mint=ns+"mint", burn=ns+"burn")


@_plans.plan
def settlement():
    name = "Hence.DSL.ThreePool.Math."
    return fixed_product.load("Hence.DSL.ThreePool.Liquidity", name + "settle",
                              {(name + "getD", None): ("getD", 4)})


@_plans.plan
def quotes():
    ns = "Hence.DSL.ThreePool.Math."
    kernels = {(ns + "ramp", None): ("ramp", 5),
               (ns + "getDy", False): ("getDy", 8),
               (ns + "getDy", True): ("getDyUnderlying", 8)}
    return fixed_queries.load_plans("Hence.ThreePool.Storage", "Hence.ThreePool.quotePlan", kernels)


def __getattr__(name):
    # Keep the old public mapping available without running Lake at import time.
    if name == "SCALARS":
        return getters().scalars
    raise AttributeError(name)


BAD = "@reject JUMPI"
EXIT = "@reply JUMP"
END = "@done JUMP"
I = "4 LOAD"


def call(name, site, *args):
    """Arguments are listed from the top of the stack down."""
    return f"@{site} {' '.join(reversed(args))} @{name} JUMP {site}: DEST"


@_plans.plan
def creation_plan():
    """Obtain hints from the source constructor and storage projection."""
    _, plan = fixed.infer_constructor("Hence.ThreePool.Storage", "Hence.DSL.ThreePool.init",
                                      "Hence.ThreePool.storage")
    return plan


@_plans.compile
def creation(code):
    return constructor.creation(code, **creation_plan())


def _replay_order(items, classify, roles):
    """Each named trace in this profile needs exactly one lowered body."""
    by_role = {classify(item): item for item in items}
    if len(items) != len(roles) or by_role.keys() != set(roles):
        raise ValueError(f"expected one replay plan for each of {roles}")
    return tuple(by_role[role] for role in roles)


def _series_arms():
    def role(row):
        if row.owner is None:
            return "view"
        return "payout" if row.pays else "commit"

    plan = series()
    return replace(plan, rows=_replay_order(plan.rows, role, ("view", "commit", "payout")))


def _amp_arms():
    plan = amplification()
    uses = _replay_order(plan["uses"], lambda use: "branching" if use[1] else "straight",
                         ("branching", "straight"))
    return dict(plan, uses=uses)


@_plans.compile
def generate_body(image, methods, events, *, entries=None):
    coverage = fixed.EntryCoverage(methods)

    def emit(text):
        image.emit(three_math.checked(text, "reject"))

    def arm(name, checks=""):
        tag, count, view = coverage.take(name)
        emit(bucket.fixed_gate(name if entries is None else entries[name], tag, count))
        if checks:
            emit(checks)
        if not view:
            emit("1 0 TSTORE")

    def error(name, reason):
        b = reason.encode()
        emit(f"{name}: DEST 0x08c379a0 0 STORE 32 32 STORE {len(b)} 64 STORE")
        for off in range(0, len(b), 32):
            emit(f"0x{b[off:off+32].ljust(32,bytes(1)).hex()} {96+off} STORE")
        emit(f"{68+(len(b)+31)//32*32} 28 REVERT")

    emit("reply: DEST 0 STORE 32 0 RETURN done: DEST 0 0 TSTORE STOP")
    getters().emit(arm, emit, arg=I, reject=BAD, reply=EXIT)

    fixed_kernel.emit_group(_amp_arms(), arm, emit, target="ramp", entry="amp",
                            sites=("current", "stopAmp"), join="saveRamp",
                            reject=BAD, done=END, reply="reply")

    # Select a schedule from the inferred transition. The order of arms
    # preserves the existing router and all certified entry points.
    for name in updates().names:
        updates().emit(name, arm, emit, reject=BAD, done=END, stage=True, defer_inputs=True)

    external().emit(emit, reject=BAD, call=call, query="funds", pay="pay", pull="pull",
                    collect="collect", shared="lp")
    _series_arms().emit(arm, emit, reader="funds", payer="pay", sites=("surplus", "donation", "admin"),
                        skip="skip", sent="sent", arg=I, reject=BAD, reply=EXIT, done=END)

    # Persistent scratch across internal calls. All offsets are in bytes.
    AMP, SUPPLY, RATE, D0, D1, SHARES = range(128, 320, 32)
    X, U, FEES, TX = 320, 416, 512, 608

    def mem(p):
        return f"{p} MLOAD"

    virtual_price().emit(virtual_price().rows[0].name, arm, emit, lookup=external().lookup,
                         helper=("amp", "ramp", amplification()), sites=("virtualA", "virtual", "priceSupply"))
    estimate().emit(estimate().rows[0].name, arm, emit, lookup=external().lookup,
                    helper=("amp", "ramp", amplification()),
                    sites=("estimateA", "estimate0", "estimate1", "estimateSupply"),
                    branches=("plus", "estimate", "lpDifference"),
                    scratch=fixed_choice_queries.Scratch((AMP, D0, D1, SUPPLY), X, U))

    single().emit(arm, image.emit, lookup=external().lookup, call=call, pay="pay",
                  send_sites=("burnOne", "sendOne"), done=END, failure="few",
                  helper=("amp", "ramp", amplification()),
                  sites=("oneAmp", "oneSupply", "oneD", "firstY", "secondY"),
                  branches=("selected", "delta"), entry="single", returns=("oneView", "oneWrite"),
                  scratch=fixed_indexed_pair.Scratch((AMP, RATE, SUPPLY, D0, D1, U, TX+32), X, (TX, TX+32)))

    plan = quotes()
    for row in plan.rows:
        _, count, view = methods[row.name]
        if not view or count != len(row.inputs):
            raise ValueError(f"query does not match ABI of {row.name}")
        plan.emit(row.name, arm, emit, helper=("amp", "ramp", amplification()), site=row.target.label + "Amp")
    # Each call has its own return PC. Share the error payload only when
    # the complete DSL reason agrees across methods.
    errors = {}
    for i, trade in enumerate(exchanges()):
        suffix = f".{i}" if i else ""
        sites = tuple(k + suffix for k in ("swapAmp", "received", "traded", "paid"))
        slip = errors.setdefault(trade.reason, "swapSlip" + suffix)
        trade.emit(arm, emit, call=call, amp=AMP, gross=D0, fees=FEES, offset=TX,
                   reject=BAD, done=END, sites=(*sites, slip))
    removal().emit(arm, emit, call=call, pay="pay", supply=SUPPLY, offset=TX, done=END, site="pro")

    scratch = fixed_deposit.Scratch(AMP, SUPPLY, RATE, D0, D1, SHARES, X, U, FEES, TX)
    change = deposit()
    n = len(change.amounts)
    slots = range(change.base, change.base+n)
    layout = (change.base, change.admin)

    def mint():
        emit(liquidity().mint(scratch=scratch, reserves=slots, admin=change.admin))

    change.emit(arm, emit, call=call, scratch=scratch, settlement=layout, reject=BAD,
                invariant=lambda site, xs: liquidity().invariant(site, xs, mem(AMP)), mint=mint)
    if imbalance().reason != change.reason:
        raise ValueError("incompatible slippage error in shared settlement")
    imbalance().emit(arm, emit, call=call, scratch=scratch, settlement=layout, reject=BAD,
                     burn=liquidity().burn)
    change.emit_log(emit, scratch=scratch, done=END)

    emit("settle: DEST")
    fixed_product.settle(settlement(), emit, before=X, updated=U, output=slots, fees=FEES,
                         amp=mem(AMP), rate=mem(RATE), admin=f"{change.admin} SLOAD", initial=mem(D0), final=mem(D1))
    error("slip", change.reason)
    for reason, name in errors.items():
        error(name, reason)
    error("few", single().reason)
    error("proSlip", removal().reason)
    coverage.finish()


SOLVERS = fixed.ROOT / "examples/checked/solvers"
_sources = ContextVar("solver_sources", default=None)


def _solver(name, invariant):
    selected = _sources.get()
    raw = (SOLVERS / name).read_bytes() if selected is None else selected[name]
    if len(raw) > 4096:
        raise ValueError(f"{name} exceeds 4096 bytes")
    plan = fixed.query("Hence.IR.Checked.Contract", f'describeBytes {list(raw)} ["solver"]',
                       "Hence.DSL.Checked.Solver", drivers=(fixed.ROOT / "scripts/CheckedSource.lean",))
    return _schedule(raw, json.dumps(plan), invariant)


@lru_cache(maxsize=2)
def _schedule(raw, plan, invariant):
    # Scheduling is pure. Both the input and the fresh Lean AST are in the key.
    return three_math.Update.compile(raw, json.loads(plan), invariant=invariant)


@_plans.plan
def output_block():
    expr = fixed.query("Hence.DSL.ThreePool.Math",
                       "IO.println (ast Hence.DSL.ThreePool.Math.outputRule).compress",
                       drivers=(fixed.ROOT / "scripts/CheckedSource.lean",))
    return checked.compile_ast(1, expr)


@_plans.plan
def _invariant():
    return _solver("Invariant.hence", True)


@_plans.plan
def _reserve():
    return _solver("Reserve.hence", False)


@_plans.compile
def recurrence_plans():
    return _invariant(), _reserve()


def _entries(methods):
    """Use distinct selectors as assembler symbols, independent of user names."""
    return {name: f"abi.{tag:08x}" for name, (tag, _, _) in methods.items()}


@_plans.compile
def runtime(*, updates=None, compact_tail=True):
    generate.OPS.setdefault("LOG1", 0xa1)
    methods, events = catalogue()
    image = generate.Image()
    entries = _entries(methods)
    generate_body(image, methods, events, entries=entries)
    three_math.emit_ramp(image)
    trade = exchange()
    three_math.emit_quote(image, output=output_block(), fee_denominator=trade.denominator, fee_bias=trade.bias,
                          precision=trade.precision, unit=trade.scale)
    inv, out = recurrence_plans() if updates is None else updates
    three_math.emit_d(image, update=inv)
    three_math.emit_y(image, update=out)
    code, labels, mode = bucket.fixed_link(image, {entries[n]: row for n, row in methods.items()},
                                           compact_tail=compact_tail)
    # Retain unambiguous names for diagnostics and legacy consumers only.
    for name, entry in entries.items():
        for suffix in ("", ".landing", ".body"):
            labels.setdefault(name + suffix, labels[entry + suffix])
    return code, labels, mode


@_plans.compile
def artifacts(*, compact_tail=True):
    plans = recurrence_plans()
    return _artifacts(runtime(updates=plans, compact_tail=compact_tail), plans)


def _artifacts(build, plans):
    runtime_code, labels, mode = build
    init = creation(runtime_code)
    methods, _ = catalogue()
    entries = _entries(methods)
    pcs = [labels[entry] for entry in entries.values()]
    bodies = {n: labels[entry + ".body"] for n, entry in entries.items()}
    rows = ",\n    ".join(f"⟨0x{tag:08x}, {pc}⟩"
                          for (tag, _, _), pc in zip(methods.values(), pcs, strict=True))
    group = bucket.groups([x[0] for x in methods.values()], mode, sized_arms=True)
    bound = max(map(len,group))
    key = f".divisor {mode}" if type(mode) is int else "."+mode
    code = generate.lean_module("ThreePool",runtime_code,init,labels["reject"])
    code = code.replace("threepool.py","three_pool.py").replace("12000 in","64000 in").replace(
        "3000000 in","16000000 in")
    first, last = code.index("def code"), code.index("def init")
    anchor = min(labels[k] for k in ("getD", "solveY", "ramp"))
    code = code[:first] + regions.image(runtime_code, anchor) + code[last:]
    ns = "Hence.ThreePool"
    ramp, live, up, reject = lift_kernel.amplification(runtime_code)
    solvers = (f"import {ns}.Math.Ramp\n" +
               three_math.binding(ns, labels, window=True, updates=plans))
    solvers = solvers.replace(f"end {ns}",f"""theorem checkTime :
    checkRamp code {ramp} {live} {up} reject = true := by
  verify_regions destinations from regionStart using
    checkRamp, Ramp.liveCheck, IR.Checked.label, IR.Checked.fork, IR.Checked.finish

end {ns}""")
    bindings = bucket.fixed_entry(methods, pcs, "ThreePool", route="plan", router="checked", prove_route=False)
    entry = f"""-- Generated by backend/three_pool.py.
import Hence.ThreePool.Table
import Hence.IR.Checked.Gates

namespace Hence.ThreePool
open EVM IR DSL.Fixed
set_option maxRecDepth 64000
set_option maxHeartbeats 16000000

{bindings}

end Hence.ThreePool
"""
    # The order is the DSL interface order. The independent binding to each
    # storage field and the required coverage live in ThreePool/Reads.lean.
    hints = lift.module(ns, runtime_code, [bodies[n] for n in getters().names])
    local = updates().replay("write")
    writes = lift.effects_module(ns, runtime_code, [bodies[n] for n in local])
    scheduled = updates().replay("guarded")
    changes = updates().replay("event")
    events = lift.effects_module(ns, runtime_code, [bodies[n] for n in changes], name="changes")
    proposals = lift.guarded_module(ns, runtime_code, [bodies[n] for n in scheduled],
                                    name="proposals", arithmetic=True)
    amp = lift_kernel.Kernel("amplifier", ramp, reject, 5, 25,
                             "DSL.ThreePool.Math.ramp", "Math.runRamp", "checkTime",
                             price=("Math.limitRamp", (live, up, reject)))
    amp_plan = _amp_arms()
    (change, _), (freeze, _) = amp_plan["uses"]
    surplus, donate, withdraw = _series_arms().rows
    calls = lift_kernel.module(ns, runtime_code, [amp, *lift_kernel.solvers(runtime_code, updates=True)],
                               imports=[f"{ns}.Solvers"],
                               queries={"ampReads": [bodies[amp_plan["name"]]]},
                               actions={"ampStops": [bodies[freeze["name"]]],
                                        "ampChanges": [bodies[change["name"]]]})
    remote = lift_remote.module(ns, runtime_code, {
        "surplusBody": (bodies[surplus.name], False),
        "donationBody": (bodies[donate.name], True)})
    sequence = lift_remote.module(ns, runtime_code, {
        "withdrawBody": (bodies[withdraw.name], True)}, mixed=True)
    remove = lift_remote.module(ns, runtime_code, {
        "removeBody": (bodies[removal().name], True)}, mixed=True, arithmetic=True)
    targets = {k.pc: (k.name,k.arity) for k in lift_kernel.solvers(runtime_code, updates=True)}
    def remote_trace(methods, name, *, effects=False, extra=None):
        entries = {**targets, ramp: ("amplifier",5)}
        if extra:
            entries.update(extra)
        imported = "TradeKernel" if extra else "KernelHints"
        profile = 'Remote.Sequence' if effects else 'Remote'

        def lift_one(method):
            return lift_graph.lift(runtime_code, bodies[method],
                                   kernels=entries, effects=effects).lean(profile)
        if isinstance(methods, str):
            type_, body = f"{profile}.Trace", lift_one(methods)
        else:
            type_ = f"List {profile}.Trace"
            body = "[\n  " + ",\n  ".join(map(lift_one, methods)) + "\n]"
        return f"""-- Generated by backend/lift_graph.py from the final bytes.
import Hence.IR.Auto.{profile}.Trace
import {ns}.{imported}

namespace {ns}
open IR.Auto.FrameProof

def {name} : {type_} :=
  {body}

end {ns}
"""

    remote_hints = {"VirtualHints": remote_trace(virtual_price().rows[0].name, "virtualBody"),
                  "EstimateHints": remote_trace(estimate().rows[0].name, "estimateBody"),
                  "SingleHints": remote_trace(single().shared.query, "singleBody"),
                  "SingleWriteHints": remote_trace(single().shared.action, "singleWriteBody", effects=True)}
    remote_hints["TradeHints"] = remote_trace(
        [t.name for t in exchanges()], "tradeBodies", effects=True,
        extra={labels["gross"]: ("tradeKernel",7)})
    for module, method, body in (("DepositHints", deposit().name, "depositBody"),
                                 ("ImbalanceHints", imbalance().name, "imbalanceBody")):
        remote_hints[module] = remote_trace(method, body, effects=True)
    chains = f"""-- Generated from the final bytes by backend/lift_chain.py.
import Hence.IR.Auto.Chain
import {ns}.KernelHints

namespace {ns}
open IR.Auto.FrameProof

"""
    for name,entry_label,arity in (("dy","getDy",8),("underlying","getDyUnderlying",8),
                                   ("beforeFee","gross",7)):
        pc = labels[entry_label]
        body = lift_chain.lift(runtime_code,pc,arity,reject,targets)
        chains += f"def {name} : Chain := {body.lean()}\n\ndef {name}PC : Nat := {pc}\n\n"
    chains += f"end {ns}\n"
    query_targets = {ramp: ("amplifier",5), labels["getDy"]: ("dyKernel",8),
                     labels["getDyUnderlying"]: ("underlyingKernel",8)}
    queries = ",\n".join(lift.trace(runtime_code, bodies[row.name], query=True, kernels=query_targets)
                           for row in quotes().rows)
    quote_hints = f"""-- Generated by backend/three_pool.py from the final bytes.
import {ns}.Quotes

namespace {ns}
open IR.Auto.FrameProof

def quoteReads : List Query.Trace := [
{queries}]

end {ns}
"""
    signatures = _declarations()
    if signatures.keys() != methods.keys():
        raise ValueError("source order differs from the ABI catalogue")
    # Only the canonical strings and tags belong in the expensive Keccak proof.
    # Recheck the source's actual headers cheaply on every change to the DSL.
    hashes = f"""-- Generated from the Fixed ABI, in declaration order.
import Hence.EVM.Keccak

namespace {ns}
set_option maxRecDepth 64000
set_option maxHeartbeats 80000000

def signatures : List String := {json.dumps(list(signatures.values()), ensure_ascii=False)}

def tags : List Nat := {[methods[name][0] for name in signatures]}

theorem signatureTags : signatures.map EVM.methodID = tags := by decide +kernel

end {ns}
"""
    selectors = f"""-- Generated by backend/three_pool.py.
import Hence.DSL.ThreePool.Contract
import Hence.IR.FixedEntry
import {ns}.SignatureTags

namespace {ns}
open IR DSL.ThreePool
set_option maxRecDepth 64000
set_option maxHeartbeats 3600000

theorem selectors : abi.methods.map FixedEntry.tag = tags := by
  have canonical : abi.methods.map DSL.Fixed.Header.canonical = signatures := by decide +kernel
  change abi.methods.map (EVM.methodID ∘ DSL.Fixed.Header.canonical) = tags
  rw [← List.map_map, canonical, signatureTags]

theorem allTags : methods.map (fun d => FixedEntry.tag d.header) = tags := by
  rw [← selectors]
  exact (List.map_map ..).symm

end {ns}
"""
    return {"SignatureTags": hashes, "Selectors": selectors, "CreationPlan": constructor.lean_plan(ns, **creation_plan()), **remote_hints,"RemoveHints":remove,"SequenceHints":sequence,"QuoteHints":quote_hints,"ChainHints":chains,"RemoteHints":remote,"KernelHints":calls,"ProposalHints":proposals,"EventHints":events,"FlowHints":writes,"ReadHints":hints,"Code":code,"Solvers":solvers,"Entry":entry,"Table":f"""-- Generated by backend/three_pool.py.
import Hence.ThreePool.Code
import Hence.IR.Checked.Dispatch
import Hence.DSL.ThreePool.Contract
import Hence.ThreePool.Selectors

namespace Hence.ThreePool
open EVM IR DSL.Fixed
set_option maxRecDepth 64000
set_option maxHeartbeats 80000000

def plan : Bucket.Plan := {{
  mode := {key}
  methods := [
    {rows}]
  fallback := none }}

{bucket.fixed_router(methods, "plan", "checked")}

theorem wired : (DSL.ThreePool.abi.methods.map (fun h => methodID h.canonical)).Perm
    (plan.methods.map Bucket.Method.tag) := by
  change (DSL.ThreePool.abi.methods.map FixedEntry.tag).Perm _
  rw [selectors]
  decide +kernel

theorem installed : World.Execution.Gate.Installed code reject :=
  GatedBucket.installed checked

theorem bounded : Bucket.bounded plan {bound} = true := by decide +kernel

end Hence.ThreePool
"""}


def main():
    import argparse
    parser = argparse.ArgumentParser()
    flags = parser.add_mutually_exclusive_group()
    flags.add_argument("--write",action="store_true")
    flags.add_argument("--check",action="store_true")
    parser.add_argument("--legacy-tail", action="store_true",
                        help="reproduce the original selector group order for comparison")
    opts = parser.parse_args()
    _run(opts)


def sync(generated, *, write):
    folder = bucket.ROOT / "Hence/ThreePool"
    for name, text in generated.items():
        path = folder / f"{name}.lean"
        if path.is_symlink():
            raise ValueError(f"symlink in generated modules: {path}")
        if path.is_file() and path.read_bytes() == text.encode():
            continue
        if not write:
            raise ValueError(f"stale artifact {path}")
        path.write_bytes(text.encode())


@_plans.compile
def candidate(*, write=False, check=False, compact_tail=True):
    """Bind the exported bytes and every proof hint to the same resolved layout."""
    plans = recurrence_plans()
    build = runtime(updates=plans, compact_tail=compact_tail)
    code, _, mode = build
    init = creation(code)
    if write or check:
        sync(_artifacts(build, plans), write=write)
    return init, code, mode


def from_sources(invariant, reserve):
    """Freeze both formulas for discovery and replay of the Lean query batch."""
    token = _sources.set({"Invariant.hence": invariant, "Reserve.hence": reserve})
    try:
        return candidate()
    finally:
        _sources.reset(token)


def _run(opts):
    try:
        init, code, mode = candidate(write=opts.write, check=opts.check, compact_tail=not opts.legacy_tail)
    except ValueError as exc:
        raise SystemExit(str(exc)) from exc
    print(f"runtime {len(code)}, creation {len(init)}, mode {mode}")


if __name__ == "__main__":
    main()
