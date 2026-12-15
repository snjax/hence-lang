"""Lower a shared, independently certified partial function and local users."""
if __package__:
    from . import fixed, fixed_updates as updates
else:
    import fixed
    import fixed_updates as updates

DRIVER = fixed.ROOT / "scripts/FixedKernel.lean"
EXPORT = "FormalEVM.IR.Auto.Shared.exportGroup"
TEMP = ["temp", 0]


def driver():
    return updates.DRIVER.read_text() + "\n" + DRIVER.read_text()


def load(module, declaration):
    fixed.validate_names(module, declaration)
    return fixed.query(module, f"{EXPORT} {declaration}", "FormalEVM.IR.Auto.InferKernel",
                       "FormalEVM.EVM.Keccak", drivers=(updates.DRIVER, DRIVER))


def _before(tests, reject):
    """Consume single-use arithmetic bounds directly in the following guard."""
    i = depth = 0
    while i < len(tests):
        op, a, b = tests[i]
        if op in updates.ARITHMETIC:
            if (i + 1 == len(tests) or tests[i+1][:2] != ["le", ["temp", depth]]
                    or tests[i+1][2][0] == "temp"):
                raise ValueError("expected an immediate upper-bound check")
            src = updates.source_word
            yield f"{src(b)} {src(a)} {op.upper()}! {src(tests[i+1][2])} LT {reject}"
            depth += 1
            i += 2
        else:
            yield from updates.requirements([tests[i]], reject)
            i += 1


def guard_order(row):
    """Save cold SLOADs on early failure of immutable input checks.

    Shared.write accepts only Checked arithmetic and Fixed.require with
    the same empty revert. Never cross a dependent test, another storage
    access or a kernel call. Keep arithmetic binds with their consumers.
    """
    before, checks = row.get("before", ()), row["tests"]
    n = 0
    for op, x, y in before:
        if op not in ("eq", "le", "lt") or "slot" not in (x[0], y[0]) or "temp" in (x[0], y[0]):
            break
        n += 1
    if not n or (n == len(before) and not checks):
        return before, ()
    if (any("slot" in (x[0], y[0]) for _, x, y in before[n:])
            or any(z[0] in ("slot", "temp") for _, x, y in checks for z in (x, y))):
        return before, ()
    return before[n:], before[:n]


def bounded_input(row):
    """Match unsigned strict bounds on the same immutable ABI word."""
    checks = row["tests"]
    if len(checks) == 2:
        (lo, start, arg), (hi, other, end) = checks
        if (lo == hi == "lt" and arg == other and arg[0] == "arg"
                and start == ["lit", 0] and end[0] == "lit"
                and 2 <= end[1] < (1 << 256)):
            return arg, end[1]


def _ratio(branch, label, reject):
    """Fold the two directions of max(x,y) <= min(x,y)*k into one check."""
    cond, yes, no = branch
    op, x, y = cond
    if op != "le" or x != TEMP or len(yes) != 2 or yes[0][0] != "mul":
        raise ValueError("expected a symmetric ratio bound")
    factor = yes[0][2]

    def limit(lo, hi):
        return [["mul", lo, factor], ["le", hi, ["temp", 1]]]

    if factor[0] != "lit" or yes != limit(x, y) or no != limit(y, x):
        raise ValueError("different ratios or guards on the two paths")
    yield f"DUP1 {updates.source_word(y)} DUP2 DUP2 LT @{label} JUMPI SWAP1 {label}: DEST"
    yield f"{factor[1]} MUL! SWAP1 GT {reject}"


def ramp_slots(group):
    """Specialize only the four-storage-word, block-time ramp profile."""
    return [kind for kind, _ in group["operands"]] == ["slot"] * 4 + ["time"]


def _stages(row, retain):
    """Keep guarded ABI words under the kernel frame until the event consumes them."""
    checks = row["tests"]
    args = {x[1] for _, a, b in checks for x in (a, b) if x[0] == "arg"}
    carried = []

    def consume(field):
        kind, k = field
        # Reserve a slot for the other comparison operand (DUP16).
        if kind != "arg" or k not in args or len(carried) >= 15:
            return False
        args.remove(k)
        carried.append(k)
        return True

    def resolve(x, depth):
        if x[0] == "arg" and x[1] in carried:
            return f"DUP{carried.index(x[1]) + 1 + depth}"
        return updates.source_word(x, depth)

    post = list(updates._effects(row["writes"], row["logs"], 1, stream_top=True,
                                 consume_field=consume if retain else None))
    loads = [updates.source_word(("arg", k)) for k in reversed(carried)]
    return loads, resolve, post


def emit_group(group, arm, emit, *, target, entry, sites, join, reject, done, reply,
               ramp_exit=None, continuations=None, inputs_first=False, compact=False, active=False):
    """Emit the users and return a possible fallthrough prefix for the kernel."""
    args = [updates.source_word(x) for x in reversed(group["operands"])]
    arm(group["name"])
    before_kernel = ""
    if ramp_exit is not None:
        # Re-reading TIMESTAMP is cheaper than DUP2. LT tests now < deadline.
        # On expiry only the target is needed, and the saved ABI exit is
        # still a constant return address. No storage read is repeated.
        now, deadline, started, future, initial = args
        emit(f"@{reply} {now} {deadline} DUP1 {now} LT @{entry}.active JUMPI")
        if ramp_exit == "fallthrough":
            emit(f"POP POP POP {future} {reply}: DEST 0 STORE MSIZE 0 RETURN")
        else:
            emit(f"POP POP {future} SWAP1 JUMP")
        # A live query joins with [deadline, time, return]. A live-only
        # kernel requires every writer to pass an equivalent deadline test
        # before joining, with the same saved continuation on both paths.
        test = f"DUP1 {now} LT @{entry}.active JUMPI POP POP {future} SWAP1 JUMP " if active else ""
        before_kernel = (f"{entry}: DEST {now} {deadline} {test}"
                         f"{entry}.active: DEST {started} {future} {initial}")
    else:
        inputs = " ".join(args)
        emit(f"@{reply} {inputs} @{target} JUMP")
        emit(f"{entry}: DEST {inputs} @{target} JUMP")
    for i, ((row, branch), site) in enumerate(zip(group["uses"], sites, strict=True)):
        arm(row["name"])
        # Checks on immutable inputs commute with a pure partial function.
        # Both failures go to the same empty revert and neither emits effects.
        checks = row["tests"]
        if updates.results(checks):
            raise ValueError("unused arithmetic after shared function")
        late = any(x[0] == "temp" for _, a, b in checks for x in (a, b))
        before, deferred = guard_order(row) if inputs_first else (row.get("before", ()), ())
        loads, resolve, post = _stages(row, retain=continuations is not None and not branch and not late)
        interval = bounded_input(row) if compact and deferred else None
        if interval:
            # (x - 1) mod 2^256 > bound - 2 rejects zero and every x >= bound.
            arg, bound = interval
            for part in loads:
                emit(part)
            emit(f"{bound - 2} 1 {resolve(arg, 2)} SUB GT {reject}")
        for part in _before(before, reject):
            emit(part)
        if not late and not interval:
            for part in loads:
                emit(part)
            for part in updates.requirements(checks, reject, resolve=resolve):
                emit(part)
        for part in _before(deferred, reject):
            emit(part)
        # In a packed layout each arm saves a return PC and the last one
        # reaches the shared prologue by fallthrough. No prefix may run
        # another user's guards. Emit all terminal blocks after the kernel.
        fallthrough = continuations is not None and i + 1 == len(sites)
        emit(f"@{site}" if fallthrough else f"@{site} @{entry} JUMP")
        resume = emit if continuations is None else continuations.append
        resume(f"{site}: DEST")
        if late:
            for part in updates.requirements(checks, reject, 1):
                resume(part)
        if branch:
            for part in _ratio(branch, f"{join}{i}" if i else join, reject):
                resume(part)
        for part in post:
            resume(part)
        resume(done)
    return before_kernel
