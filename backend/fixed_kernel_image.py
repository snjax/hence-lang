"""Link a shared pure function and all its Fixed users behind one checked ABI.

Plans guide code layout and replay. Lean re-reads the final image and the
original endpoints including the query, every action and the selector table.
"""
from . import checked, constructor, fixed, fixed_arithmetic, fixed_kernel, fixed_updates, generate, lift, lift_kernel
from . import fixed_update_image as image

IMPORTS = ("FormalEVM.IR.Auto.Collect", "FormalEVM.IR.Auto.Batch.Local", "FormalEVM.IR.Auto.Calculations",
           "FormalEVM.IR.Auto.ProjectionWidths", "FormalEVM.IR.Checked.Dispatch",
           "FormalEVM.IR.Auto.Batch.Replay")


def _catalogue(group, getters, updates, methods, order):
    rows = [(group["name"], group["selector"], 0, True)]
    for row, _ in group["uses"]:
        if row.get("ack") or set(row["types"]) - {"uint256"}:
            raise ValueError("expected uint256 shared actions with empty returns")
        rows.append((row["name"], row["selector"], len(row["types"]), False))
    for field in getters.rows:
        if methods is None or field.name not in methods:
            raise ValueError(f"expected a getter selector for {field.name}")
        rows.append((field.name, methods[field.name][0], getters.arity(field), True))
    for name, row in updates.rows.items():
        rows.append((name, row["selector"], len(row["types"]), False))

    # Check label and selector uniqueness across all four families before
    # assigning any jump destinations. Catalogue order is not DSL order.
    planned, _ = fixed.catalogue({"methods": rows, "events": []})
    if methods is not None and methods != planned:
        raise ValueError("endpoint plans disagree with the Fixed catalogue")
    if order is None:
        return planned
    order = tuple(order)
    if len(order) != len(planned) or set(order) != planned.keys():
        raise ValueError("order must list each endpoint exactly once")
    return {name: planned[name] for name in order}


def compile_runtime(group, emit_library, *, expected_calls=None, match_code=None, call_weights=None,
                    creation_plan=None, order=None, getters=None, updates=None, methods=None):
    """Link the shared query and actions, then optional getters and local actions.

    Pass fixed.catalogue(...)[0] as methods for getters. The arm table follows
    order (DSL names), independent of the placement of bodies and router tests.
    The original standalone API reports shared actions in action_indices.
    Mixed layouts reserve those indices for the ordinary local update replay.
    """
    standalone = order is None and getters is None and updates is None and methods is None
    getters = getters or fixed.Getters(())
    updates = updates or fixed_updates.Updates(())
    methods = _catalogue(group, getters, updates, methods, order)
    indices = (tuple(range(1, len(methods))) if standalone else
               tuple(i for i, name in enumerate(methods) if name in updates.rows))

    from . import fixed_dispatch, three_math

    users = [group["name"], *(row["name"] for row, _ in group["uses"])]
    linked, best = None, {}
    forecast = expected_calls is not None or call_weights is not None
    archive = match_code is not None
    for layout, gains in _layouts(group, getters, forecast or archive, archive=archive):
        if layout.removeprefix("local-").startswith("ramp-"):
            if emit_library is not three_math.emit_ramp:
                continue
            # A profile targeting only unrelated getters/updates should
            # keep the existing layout. Replay always tries every variant.
            if call_weights and match_code is None and not any(map(call_weights.get, users)):
                continue
        body, names = _body(group, emit_library, methods, getters, updates, layout)
        try:
            choice = image._link(body, methods, names, expected_calls, match_code, creation_plan, call_weights)
        except fixed_dispatch.RuntimeTooLarge:
            continue
        if choice is None:
            continue
        if match_code is not None:
            if choice[0] == match_code:
                linked = choice
                break
            continue
        # Compare complete images: moving a label can change PUSH widths
        # and the best dispatch encoding for the same traffic forecast.
        savings = {name: gains.get(name, 0) - best.get(name, 0) for name in gains.keys() | best.keys()}
        if linked is None or fixed_dispatch.prefer_direct(
                linked, choice, methods, creation_plan, expected_calls, call_weights, savings):
            linked, best = choice, gains
    if linked is None:
        if match_code is None:
            raise fixed_dispatch.RuntimeTooLarge("invalid runtime size")
        raise ValueError("unrecognized runtime image")
    code, mode, arms, encoding, tags = linked
    return image.Runtime(code, mode, arms, indices, bounded=True, encoding=encoding, dispatch_tags=tags)


def _layouts(group, getters, compare_inline, *, archive=False):
    # Shared kernels and local effects have no external calls (checked by
    # FrameProof). Keep both earlier local and acquire/release images
    # for replay when checking archived bytecode.
    reorder = [row for row, _ in group["uses"] if fixed_kernel.guard_order(row)[1]]
    # One fewer branch and comparison saves at least 16 gas on success.
    # Charge the deploy cost from the actual linked image, as usual.
    compact = {row["name"] for row in reorder if fixed_kernel.bounded_input(row)}
    for layout, gains in _exits(group, getters, compare_inline):
        if layout.startswith("ramp-packed-"):
            # On live paths omit the kernel test (23) and charge writers
            # their new local test (21). As in _exits assume one expired
            # query in ten. Ignore further savings on expired writes.
            active = {row["name"]: 2 for row, _ in group["uses"]}
            active[group["name"]] = 23 * 9 // 10
            savings = {k: gain + active.get(k, 0) + (16 if k in compact else 0)
                       for k, gain in gains.items()}
            suffix = ("-inputs" if reorder else "") + ("-range" if compact else "")
            yield "local-" + layout + suffix + "-active", savings
        if reorder:
            if compact and layout.startswith("ramp-"):
                savings = {name: gains.get(name, 0) + 16 for name in compact}
                yield "local-" + layout + "-inputs-range", gains | savings
            yield "local-" + layout + "-inputs", gains
        if not reorder or archive:
            yield "local-" + layout, gains
        if archive:
            yield layout, gains


def _exits(group, getters, compare_inline):
    yield "legacy", {}
    exits = []
    if getters.rows:
        # MSIZE saves 1 on all views. The first getter also loses PUSH +
        # JUMP (11), while inlining the others removes DEST as well (12).
        gains = dict.fromkeys((group["name"], *getters.names), 1)
        gains[getters.names[0]] = 12
        exits.append(("shared", gains))
        if compare_inline and len(getters.rows) > 1:
            exits.append(("inline", gains | dict.fromkeys(getters.names[1:], 13)))
        yield from exits
    if compare_inline and fixed_kernel.ramp_slots(group):
        # Fallthrough saves PUSH + JUMP less one DEST for actions. The
        # view pays 22 for the extra test on its live path, saving 11 on
        # entry. Model one expired query in ten at warm SLOAD prices.
        for layout, gains in exits or [("fallthrough", {group["name"]: 1})]:
            savings = {row["name"]: 10 for row, _ in group["uses"]}
            savings[group["name"]] = gains[group["name"]] + 2 * 100 // 10 - 11
            yield "ramp-" + layout, gains | savings
            if group["uses"]:
                # PUSH + JUMP eliminated on the last call. Conservatively
                # omit further savings from replacing guard LOADs with DUP.
                last = group["uses"][-1][0]["name"]
                yield "ramp-packed-" + layout, gains | savings | {last: savings[last] + 11}


def _body(group, emit_library, methods, getters, updates, layout):
    generate.OPS.setdefault("LOG1", 0xa1)
    body = generate.Image()
    names = {name: f"arm{i}" for i, name in enumerate(methods)}

    active = layout.endswith("-active")
    layout = layout.removesuffix("-active")
    compact = layout.endswith("-range")
    layout = layout.removesuffix("-range")
    inputs_first = layout.endswith("-inputs")
    layout = layout.removesuffix("-inputs")
    local = layout.startswith("local-")
    layout = layout.removeprefix("local-")

    def arm(name, checks=""):
        image.arm_gate(body, names, methods, name, checks, local=local)

    def emit(text):
        body.emit(checked.checked(text, "reject"))

    split = layout.startswith("ramp-")
    layout = layout.removeprefix("ramp-")
    continuations = [] if layout.startswith("packed-") else None
    layout = layout.removeprefix("packed-")
    if layout == "legacy":
        emit("reply: DEST 0 STORE 32 0 RETURN")
    elif getters.rows:
        # One getter falls through into the kernel's ABI exit. Both paths
        # preserve empty memory until the result word is stored at zero.
        fixed.Getters(getters.rows[:1]).emit(arm, body.emit, arg="4 LOAD", reject="@reject JUMPI", reply="")
        getters = fixed.Getters(getters.rows[1:])
        emit("reply: DEST 0 STORE MSIZE 0 RETURN")
    release = "" if local else "0 0 TSTORE "
    done = release + "STOP"
    if not local and len(group["uses"]) + sum(not r.get("ack") for r in updates.rows.values()) > 5:
        emit(f"done: DEST {done}")
        done = "@done JUMP"
    before_kernel = fixed_kernel.emit_group(
        group, arm, emit, target="pure", entry="callPure", ramp_exit=layout if split else None,
        sites=[f"resume{i}" for i in range(len(group["uses"]))],
        join="ratio", reject="@reject JUMPI", done=done, reply="reply", continuations=continuations,
        inputs_first=inputs_first, compact=compact, active=active)

    def kernel():
        if before_kernel:
            emit(before_kernel)
        if active:
            emit_library(body, label="pure", reject="reject", live_only=True)
        else:
            emit_library(body, label="pure", reject="reject")

    if continuations is not None:
        kernel()
        for part in continuations:
            emit(part)
    reply = "0 STORE MSIZE 0 RETURN" if layout == "inline" else "@reply JUMP"
    getters.emit(arm, body.emit, arg="4 LOAD", reject="@reject JUMPI", reply=reply)
    for name in updates.names:
        exit_code = release + "1 0 STORE 32 0 RETURN" if updates.rows[name].get("ack") else done
        updates.emit(name, arm, body.emit, reject="@reject JUMPI", done=exit_code)
    if continuations is None:
        kernel()
    return body, names


def ramp(code, *, priced=False):
    """Adapter for a previously proved library function, independent of user contracts."""
    pc, live, up, bad = lift_kernel.amplification(code, allow_active=True)
    name = "pricedFn" if priced else "sharedFn"
    if live == pc:
        price = ("ThreePool.Math.limitRampActive", (up, bad)) if priced else None
        kernel = lift_kernel.Kernel(name, pc, bad, 5, 25, "DSL.ThreePool.Math.ramp",
                                    "ThreePool.Math.Ramp.runActive", "validFn", "ThreePool.Math.Ramp.active",
                                    price=price)
        return kernel, f"""theorem validFn :
    ThreePool.Math.Ramp.liveCheck code {live} {up} {bad} = true ∧
      {bad} ∈ EVM.jumpdests code := by decide +kernel"""
    price = ("ThreePool.Math.limitRamp", (live, up, bad)) if priced else None
    kernel = lift_kernel.Kernel(name, pc, bad, 5, 25, "DSL.ThreePool.Math.ramp",
                                "ThreePool.Math.runRamp", "validFn", price=price)
    return kernel, f"""theorem validFn :
    ThreePool.Math.checkRamp code {pc} {live} {up} {bad} = true := by decide +kernel"""


def partitions(runtime, group):
    """Associate each shared caller with its ABI tag, independently of placement."""
    if isinstance(group, fixed_arithmetic.Views):
        uses = {}
        shared = {r.selector for r in group.calculations}
        expected = len(group.calculations)
    else:
        uses = {row["selector"]: (row, branch) for row, branch in group["uses"]}
        shared = set(uses) | {group["selector"]}
        expected = 1 + len(group["uses"])
    tags = [arm[0] for arm in runtime.arms]
    if len(shared) != expected or len(set(tags)) != len(tags) or not shared.issubset(tags):
        raise ValueError("shared kernel shape mismatch")
    # Standalone callers historically include kernel users in action_indices.
    writes = [i for i in runtime.action_indices if tags[i] not in shared]
    reads = [i for i, tag in enumerate(tags) if tag not in shared and i not in writes]
    return uses, reads, writes


def replay_rules(storage, kernel, rules=()):
    return [storage, "FrameProof.Words", "List.forall_mem_cons", "List.not_mem_nil", "false_implies",
            kernel.name, *rules]


def query_replay(code, pc, group, kernel, storage):
    """Use the same lifted path and conditional slot reads with or without prices."""
    if len(group["operands"]) != kernel.arity:
        raise ValueError("shared kernel shape mismatch")
    slots = [n for kind, n in reversed(group["operands"]) if kind == "slot"]
    if any(type(n) is not int or n < 0 for n in slots):
        raise ValueError("invalid slot")
    trace = lift.trace(code, pc, query=True, kernels={kernel.pc: (kernel.name, kernel.arity)})
    read_plan = f"(fun _ _ => {slots})"
    extra = []
    if ".branch " in trace and kernel.model == "DSL.ThreePool.Math.ramp":
        if not fixed_kernel.ramp_slots(group):
            raise ValueError("unexpected ramp inputs")
        deadline, _, future, _ = slots
        read_plan = (f"(fun a ctx => if (({storage} a)[{deadline}]?).getD 0 ≤ ctx.time "
                     f"then {[deadline, future]} else {slots})")
        extra = ["ThreePool.Math.expired"]
    if kernel.accepts:
        extra.append(kernel.accepts)
    return trace, read_plan, extra


def action_replay(code, pc, use, kernel, base):
    """Lift the complete action and select the same replay rules for either kernel price."""
    trace = lift.trace(code, pc, effects=True, arithmetic=True,
                       kernels={kernel.pc: (kernel.name, kernel.arity)})
    row, branch = use
    arithmetic = branch or row["types"] or any(
        t[0] in fixed_updates.ARITHMETIC for t in row.get("before", ()))
    tactic = "replay_calculations" if arithmetic else "replay_events"
    extra = ["Kernel.eval"] + ([] if arithmetic else ["modulus"])
    if kernel.accepts:
        extra.append(kernel.accepts)
        if kernel.model == "DSL.ThreePool.Math.ramp":
            extra.append("ThreePool.Math.expired")
    return trace, f"{tactic} [{','.join(base + extra)}]"


def certificate(runtime, group, library, *, methods, storage, events, rules=(), namespace="Installed",
                deployment=None):
    """Generate one proof for the full runtime. Supply only the library adapter and DSL definitions."""
    fixed.validate_names(methods, storage, events, namespace, *rules)
    if isinstance(group, fixed_arithmetic.Views):
        queries = {r.selector: r for r in group.calculations}
        declarations = ""
    else:
        queries = {group["selector"]: None}
        kernel, checked_fn = library(runtime.code)
        declarations = checked_fn + "\n" + kernel.declaration()
        base = replay_rules(storage, kernel, rules)
    uses, reads, writes = partitions(runtime, group)
    inv = f"(FrameProof.Words {storage})"
    pre = f"(Eventful.Ready {inv} {storage})"
    text = [f"""
namespace {namespace}
open FormalEVM IR IR.Auto IR.Auto.FrameProof EVM
set_option maxRecDepth 32000
set_option maxHeartbeats 24000000

{runtime.entry_certificate(methods)}

{declarations}
"""]
    if deployment is not None:
        ctor, plan, boot = deployment
        fixed.validate_names(ctor)
        text.append(f"""
{constructor.plan_decl(**plan)}
def initCode : Bytes := {list(boot)}
def fitsWords := FrameProof.Words {storage}
theorem deployed : Batch.Timed.Verified initCode code creationPlan {ctor} {storage} fitsWords := by
  verify_constructor with [FrameProof.Words,{storage},modulus]
""")
    results = []
    for i, pc in enumerate(runtime.body_pc):
        tag = runtime.arms[i][0]
        if tag not in queries and tag not in uses:
            continue
        if tag in queries:
            kind = "Query.Trace"
            validate, link = "certifyWith Query.check", "Query.link"
            if row := queries[tag]:
                trace = lift.trace(runtime.code, pc, query=True, arithmetic=True)
                read_plan = f"(fun _ _ => {list(row.reads)})"
                replay = fixed_arithmetic.replay(storage, row)
            else:
                trace, read_plan, extra = query_replay(runtime.code, pc, group, kernel, storage)
                replay = f"replay_queries [{','.join(base + extra)}]"
            claim = f"Query.Implements {pre} {read_plan}"
            linked = f"Query.Linked code table {pre} {read_plan}"
        else:
            trace, replay = action_replay(runtime.code, pc, uses[tag], kernel, base)
            kind = "FrameProof.Flow"
            validate, link = "FrameProof.certify", "Eventful.link"
            claim = f"Eventful.Implements {events} {inv} {storage}"
            linked = f"Eventful.Linked {events} {inv} code table {storage}"
        text.append(f"""
def path{i} : {kind} := {trace}""")
        evidence = f"(by unfold path{i}; {replay})"
        if tag in queries and queries[tag] is not None:
            # A priced replay reuses the verified semantics of this exact
            # path. The routing/ABI and byte image are checked separately.
            text.append(f"""theorem queryProof{i} : obligations ({claim})
    (pick {methods} [{i}]) [path{i}] := {evidence}""")
            evidence = f"queryProof{i}"
        text.append(f"""theorem method{i} : (pick {methods} [{i}]).length = 1 ∧
    ∀ d ∈ pick {methods} [{i}], {linked} d :=
  {validate} (indices := [{i}]) (ts := [path{i}]) (P := {claim})
    (Q := {linked}) entry destinations wiring rfl (by decide +kernel)
    {evidence}
    (fun h m s id ok imp => {link} h m s id ok imp)
""")
        results.append(f"method{i}.2")
    if reads:
        traces = ", ".join(lift.trace(runtime.code, runtime.body_pc[i]) for i in reads)
        text.append(f"""
def readIds : List Nat := {reads}
def fields := infer_reads (pick {methods} readIds) using {storage}
def readPaths : List WP.Trace := [{traces}]
theorem getters : Surface.Views code table fields (pick {methods} readIds) :=
  Batch.Local.readSet (ts := readPaths) entry destinations
    (by verify_read_paths) (by replay_reads) wiring rfl
""")
        results.append("getters")
    if writes:
        changes = ", ".join(lift.guarded(runtime.code, runtime.body_pc[i], arithmetic=True) for i in writes)
        text.append(f"""
def writeIds : List Nat := {writes}
def changes : List WidthGuard.Trace := [{changes}]
theorem updates : (pick {methods} writeIds).length = writeIds.length ∧
    ∀ d ∈ pick {methods} writeIds, WidthGuard.Linked code table {pre}
      (Eventful.Agrees {events} {storage}) d :=
  Update.certifySelected (pre := {pre}) writeIds changes entry destinations wiring
    rfl (by verify_guard_paths) (by replay_updates {storage} with {events})
""")
        results.append("updates.2")
    args = f"code table {storage} {events} {methods} groups"
    text.append(f"""
def groups := groups_for [{', '.join(results)}]
theorem certified : Coverage.Complete {args} :=
  Coverage.verify entry (by decide +kernel) ⟨{', '.join(results)}, True.intro⟩
theorem classified : Coverage.Dispatch {args} := certified.dispatch
end {namespace}
""")
    return "\n".join(text)
