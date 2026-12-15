"""Lower a shared, independently certified partial function and local users."""
import json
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
    fixed._lake("build", module, "FormalEVM.IR.Auto.InferKernel", "FormalEVM.EVM.Keccak")
    source = f"import {module}\n{driver()}\n#eval {EXPORT} {declaration}\n"
    return json.loads(fixed._lake("env", "lean", "--stdin", source=source))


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


def emit_group(group, arm, emit, *, target, entry, sites, join, reject, done, reply):
    """The view tail-calls the same code with the ABI exit as its return PC."""
    args = " ".join(updates.source_word(x) for x in reversed(group["operands"]))
    arm(group["name"])
    emit(f"@{reply} {args} @{target} JUMP")
    emit(f"{entry}: DEST {args} @{target} JUMP")
    for i, ((row, branch), site) in enumerate(zip(group["uses"], sites, strict=True)):
        arm(row["name"])
        for part in _before(row.get("before", ()), reject):
            emit(part)
        # Checks on immutable inputs commute with a pure partial function.
        # Both failures go to the same empty revert and neither emits effects.
        checks = row["tests"]
        if updates.results(checks):
            raise ValueError("unused arithmetic after shared function")
        late = any(x[0] == "temp" for _, a, b in checks for x in (a, b))
        if not late:
            for part in updates.requirements(checks, reject):
                emit(part)
        emit(f"@{site} @{entry} JUMP {site}: DEST")
        if late:
            for part in updates.requirements(checks, reject, 1):
                emit(part)
        if branch:
            for part in _ratio(branch, f"{join}{i}" if i else join, reject):
                emit(part)
        for part in updates._effects(row["writes"], row["logs"], 1, stream_top=True):
            emit(part)
        emit(done)
